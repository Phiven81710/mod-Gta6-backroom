local layout={list={},id=0,previous=0,used={}}
local MAP,VISUALS,VISUAL_MODELS
local bins,lightSets
local travel={plates={},cool=0}
local required_models={}
local prewarm_next,prewarm_wait=1,2
if vise and vise.time and vise.time.now then
    local ok,t=pcall(vise.time.now)
    if ok and type(t)=="number" and math.randomseed then pcall(math.randomseed,t) end
end
MAP={n=24,cell=6.0,width=144.0,height=3.25,thickness=.26}
-- BACKROOMS 7.0.3 - vrai espace GTA VI, pas de moteur 2D.
-- Original native 3D visuals, validated floor/roof, swept player-wall collision.
-- Stock game archives, player camera, saves and global audio settings are untouched.
if type(vise) ~= "table" or type(vise.on_tick) ~= "function" then return end
local TAG = "[Backrooms Native 7.0.3] "
vise.log(TAG.."BOOTSTRAP | callbacks before map loading")
local OX, OY, Z = -4580.0, -2350.0, 92.0
local C = { max_jobs=128, inflight=5, spawn_timeout=24, build_timeout=180,
    floor_models={"prop_am_container_bilgeco_01a","prop_am_container_01a","prop_am_container_navitrak_01a",
                  "prop_am_container_jetsam_01a","prop_am_container_landocorp_01a","prop_am_container_boxtrax_01a",
                  "prop_am_container_01c"},
    wall_models={"prop_am_wall_plaster_clean_tall_mid_01b","prop_am_wall_plaster_clean_med_mid_01a","prop_am_wall_plaster_clean_med_mid_01b","prop_am_wall_brick_01a_right"},
}
local phase, status, status_left = "idle", "", 0
local p, origin, moved, frozen, focused, scene = nil,nil,false,false,false,false
local count, elapsed, hold, latched, page_hold, page_current, page_latched = 0,0,0,false,0,nil,false
local jobs,pending,owned,pages,rays={},{},{},{},{}
local chunks,spawn_sector,far_wait={},nil,0
local visual_jobs,visual_handles={},{}
local health_wait,health_cursor=0,0
local entry_sectors={}
local camera_failed_read=false
local render_trace_wait=0
local camera_handle,camera_mode,camera_clear,camera_warn,minimap_hidden=nil,nil,0,false,false
local humNext,humTail=0,nil
local audio_retry={}
local clock=0
local index, rayindex, raytries, timewait=1,1,0,0
local floor_model,wall_model,return_retry,last_safe,last_guard=nil,nil,0,nil,0
local wall_offsets={}
local monster=nil
local monparts={}
local monster_fail,mon_wait=false,0
local audio_ids,hum,roar,lament={},nil,nil,nil
local ambient_wait,sprint_speed=0,0
local caught_t, flash, reset_fail = 0,0,false
local moving_id,last_sid,settled_sid,move_seen=nil,nil,nil,false
local return_reason, last_error="",nil

local function log(s) vise.log(TAG..tostring(s)) end
local function notice(s,t) status=s;status_left=t or 6;log(s) end
local function call(name,sig,...)
    local ok,a,b,c=pcall(vise.native.call,name,sig,...)
    if not ok then
        local err=name.." "..tostring(a)
        if err~=last_error then log("NATIVE_ERROR "..err);last_error=err end
        return false,nil,nil,nil
    end
    return true,a,b,c
end
local function get(name,sig,...)
    local ok,a,b,c=call(name,sig,...);if ok then return a,b,c end
end
local function valid(h) return h~=nil and vise.native.handle_valid(h) end
local function exists(h) return valid(h) and get("ENTITY::DOES_ENTITY_EXIST","h->b",h)==true end
local function good(a) return type(a)=="number" and a==a and math.abs(a)<100000 end
local function pos(h)
    local x,y,z=get("ENTITY::GET_ENTITY_COORDS","h,b->v3",h,true)
    if good(x) and good(y) and good(z) then return {x=x,y=y,z=z} end
end
local function heading(h) return get("ENTITY::GET_ENTITY_HEADING","h->f32",h) end
local function dist(a,b) return math.sqrt((a.x-b.x)^2+(a.y-b.y)^2+(a.z-b.z)^2) end
local function dxy(a,b) return math.sqrt((a.x-b.x)^2+(a.y-b.y)^2) end
local function clamp(v,a,b) return math.min(b,math.max(a,v)) end
local function player() local v=get("PLAYER::PLAYER_PED_ID","->h");if valid(v) then return v end end
local function free()
    return get("VISE::_IS_MISSION_ACTIVE","->b")==false and get("STREAMING::IS_PLAYER_SWITCH_IN_PROGRESS","->b")==false
end
local function model(name)
    local h=vise.mm3_64(name)
    if get("STREAMING::IS_MODEL_VALID","u64->b",h)==true then return h end
end
local function world(x,y,z) return {x=OX+x,y=OY+y,z=Z+(z or 0)} end
local function cellof(q)
    local x=math.floor((q.x-OX)/MAP.cell)
    local y=math.floor((q.y-OY)/MAP.cell)
    if x>=0 and x<MAP.n and y>=0 and y<MAP.n then return y*MAP.n+x+1 end
end
local function point(k) return world(((k-1)%MAP.n+.5)*MAP.cell,(math.floor((k-1)/MAP.n)+.5)*MAP.cell,0) end
local function adjacent(a,b)
    if a==b then return true end
    if not a or not b then return false end
    for _,v in ipairs(MAP.graph[a]) do if v==b then return true end end
    return false
end
-- Traverse grid boundaries exactly, instead of sampling every .19m. A
-- monster spawn may check dozens of sightlines in one callback; DDA limits
-- each traversal to at most 2*n+2 cell crossings.
local function los(a,b)
    local k,target=cellof(a),cellof(b)
    if not k or not target then return false end
    if k==target then return true end
    local x,y=(k-1)%MAP.n,math.floor((k-1)/MAP.n)
    local dx,dy=b.x-a.x,b.y-a.y
    local sx,sy=dx>0 and 1 or -1,dy>0 and 1 or -1
    local tx,ty,stepx,stepy=math.huge,math.huge,math.huge,math.huge
    if math.abs(dx)>1e-10 then
        local boundary=OX+(x+(sx>0 and 1 or 0))*MAP.cell
        tx=(boundary-a.x)/dx;stepx=MAP.cell/math.abs(dx)
    end
    if math.abs(dy)>1e-10 then
        local boundary=OY+(y+(sy>0 and 1 or 0))*MAP.cell
        ty=(boundary-a.y)/dy;stepy=MAP.cell/math.abs(dy)
    end
    for _=1,2*MAP.n+2 do
        if k==target then return true end
        local xx,yy=x,y
        local crossed_x,crossed_y
        if math.abs(tx-ty)<1e-9 then crossed_x,crossed_y=true,true
        elseif tx<ty then crossed_x,crossed_y=true,false
        else crossed_x,crossed_y=false,true end
        if crossed_x then xx=x+sx;tx=tx+stepx end
        if crossed_y then yy=y+sy;ty=ty+stepy end
        if xx<0 or yy<0 or xx>=MAP.n or yy>=MAP.n then return false end
        local nextk=yy*MAP.n+xx+1
        if crossed_x and crossed_y then
            local a1=y*MAP.n+xx+1;local b1=yy*MAP.n+x+1
            if not ((adjacent(k,a1) and adjacent(a1,nextk)) or (adjacent(k,b1) and adjacent(b1,nextk))) then return false end
        elseif not adjacent(k,nextk) then return false end
        x,y,k=xx,yy,nextk
    end
    return false
end
-- Every rendered wall has a matching 2D swept body collider. These boxes
-- extend vertically through the entire playable room, including jumps.
-- Expanded boxes approximate the player's capsule and baseboards.
local BODY_RADIUS=.32
local SIDE_PAD=MAP.thickness*.5+BODY_RADIUS+.025
local wall_boxes={}
local function loadWalls()
wall_boxes={}
for _,w in ipairs(MAP.walls) do
    local x,y=OX+w[1],OY+w[2]
    local hx,hy
    if w[3]==1 then hx,hy=SIDE_PAD,MAP.cell*.5+BODY_RADIUS
    else hx,hy=MAP.cell*.5+BODY_RADIUS,SIDE_PAD end
    wall_boxes[#wall_boxes+1]={l=x-hx,r=x+hx,b=y-hy,t=y+hy}
end
for _,o in ipairs(MAP.obstacles) do
    local x,y=OX+o[1],OY+o[2];local hx,hy=o[3]*.5+BODY_RADIUS+.025,o[4]*.5+BODY_RADIUS+.025
    wall_boxes[#wall_boxes+1]={l=x-hx,r=x+hx,b=y-hy,t=y+hy}
end
end
local function bucket(v,offset)
    return clamp(math.floor((v-offset)/12),0,11)
end
local function nearby(list,lx,ly,rx,ry)
    local x1,x2=bucket(lx,OX),bucket(rx,OX)
    local y1,y2=bucket(ly,OY),bucket(ry,OY)
    local result={}
    if (1+x2-x1)*(1+y2-y1)>12 then return list end
    for iy=y1,y2 do for ix=x1,x2 do
        for _,id in ipairs(bins[iy*12+ix+1]) do
            result[#result+1]=list[id]
        end
    end end
    return result
end
local function wall_clear(x,y)
    for _,id in ipairs(bins[bucket(y,OY)*12+bucket(x,OX)+1]) do
        local w=wall_boxes[id]
        if x>w.l+.0001 and x<w.r-.0001 and y>w.b+.0001 and y<w.t-.0001 then return false end
    end
    return true
end
-- First intersection with an expanded wall rectangle; identify the outward
-- normal. A tangential path or motion away from a wall must not snag.
local function sweep_box(x,y,dx,dy,w)
    local enter,leave=-math.huge,math.huge
    local nx,ny=0,0
    if math.abs(dx)<1e-8 then
        if x<=w.l+.00001 or x>=w.r-.00001 then return nil end
    else
        local a,b=(w.l-x)/dx,(w.r-x)/dx
        local n=-1
        if a>b then a,b=b,a;n=1 end
        if a>enter then enter=a;nx,ny=n,0 end
        leave=math.min(leave,b)
    end
    if math.abs(dy)<1e-8 then
        if y<=w.b+.00001 or y>=w.t-.00001 then return nil end
    else
        local a,b=(w.b-y)/dy,(w.t-y)/dy
        local n=-1
        if a>b then a,b=b,a;n=1 end
        if a>enter then enter=a;nx,ny=0,n end
        leave=math.min(leave,b)
    end
    if enter<-.00001 or enter>1 or leave<=math.max(enter,0)+.000001 then return nil end
    if dx*nx+dy*ny>=0 then return nil end
    return math.max(0,enter),nx,ny
end
-- Continuous intersection, then discard the component into the wall and
-- preserve the tangential motion to slide around corners. The last confirmed
-- pose remains available even on a low-frame-rate or long movement step.
local function sweep_walls(a,b)
    local x,y=a.x,a.y
    local dx,dy=b.x-x,b.y-y
    local blocked_x,blocked_y=false,false
    if not wall_clear(x,y) then return a.x,a.y,true,true end
    for _=1,4 do
        if math.abs(dx)+math.abs(dy)<.00001 then break end
        local first,nx,ny=nil,0,0
        local lx,rx=math.min(x,x+dx),math.max(x,x+dx)
        local ly,ry=math.min(y,y+dy),math.max(y,y+dy)
        for _,w in ipairs(nearby(wall_boxes,lx,ly,rx,ry)) do
            if w.r>=lx and w.l<=rx and w.t>=ly and w.b<=ry then
                local t,wx,wy=sweep_box(x,y,dx,dy,w)
                if t and (not first or t<first) then first,nx,ny=t,wx,wy end
            end
        end
        if not first then x,y=x+dx,y+dy;break end
        local normal=math.abs(dx*nx+dy*ny)
        local before=math.max(0,first-.018/math.max(normal,.0001))
        x,y=x+dx*before,y+dy*before
        -- Preserve the entire remaining tangential displacement.
        dx,dy=dx*(1-before),dy*(1-before)
        if nx~=0 then dx=0;blocked_x=true end
        if ny~=0 then dy=0;blocked_y=true end
    end
    if not wall_clear(x,y) then return a.x,a.y,true,true end
    return x,y,blocked_x,blocked_y
end
local function wall_self_test()
    local checks=0
    for _,w in ipairs(MAP.walls) do
        local x,y=OX+w[1],OY+w[2]
        local dx,dy=w[3]==1 and 1 or 0,w[3]==0 and 1 or 0
        for _,side in ipairs({-1,1}) do
            local a={x=x+2*side*dx,y=y+2*side*dy}
            local b={x=x-2*side*dx,y=y-2*side*dy}
            local xx,yy,bx,by=sweep_walls(a,b)
            if not (bx or by) or not wall_clear(xx,yy) or ((xx-x)*dx+(yy-y)*dy)*side<SIDE_PAD-.001 then
                log("WALL_LOGIC_FAIL "..w[1]..","..w[2]);return false
            end
            checks=checks+1
        end
    end
    for k=1,#MAP.graph do
        for _,v in ipairs(MAP.graph[k]) do
            if v>k then
                local a,b=point(k),point(v)
                local x,y,bx,by=sweep_walls(a,b)
                if bx or by or math.abs(x-b.x)>.001 or math.abs(y-b.y)>.001 then
                    log("PASSAGE_LOGIC_FAIL "..k.."->"..v);return false
                end
                checks=checks+1
            end
        end
    end
    log("WALL_GUARD_OK segments="..#wall_boxes.." checks="..checks)
    return true
end
-- VISE's real Luau tick has a 120,000-instruction budget. Running
-- wall_self_test() (543 sweeps) inside F6 stops the tick handler.
-- The static full layout is tested offline; here check only the spawn cell.
local function spawn_wall_test()
    local a=world(MAP.spawn[1],MAP.spawn[2],.80)
    if cellof(a)~=MAP.spawn_cell or not wall_clear(a.x,a.y) then return false end
    local neighbors=MAP.graph[MAP.spawn_cell]
    if not neighbors or #neighbors<1 or #neighbors>4 then return false end
    for _,k in ipairs(neighbors) do
        local b=point(k)
        local x,y,bx,by=sweep_walls(a,b)
        if bx or by or math.abs(x-b.x)>.001 or math.abs(y-b.y)>.001 then return false end
    end
    log("SPAWN_WALL_OK neighbors="..#neighbors.." | full static test verified offline")
    return true
end
local function bfs(start,limit,goal)
    local ds,pr,q={[start]=0},{},{start}
    local i=1
    while i<=#q do local a=q[i];i=i+1
        if a==goal or (limit and ds[a]>=limit) then break end
        for _,b in ipairs(MAP.graph[a]) do
            if ds[b]==nil then ds[b]=ds[a]+1;pr[b]=a;q[#q+1]=b end
        end
    end
    return ds,pr
end
local function next_cell(a,b)
    if not a or not b then return nil end
    if a==b then return a end
    local ds,pr=bfs(a,nil,b);if not ds[b] then return nil end
    while pr[b]~=a do b=pr[b];if not b then return nil end end
    return b
end
local function warp(h,q,hdg)
    if not call("ENTITY::SET_ENTITY_COORDS_NO_OFFSET","h,v3,b,b,b,f32->",h,q.x,q.y,q.z,false,false,false,0.0) then return false end
    if good(hdg) then call("ENTITY::SET_ENTITY_HEADING","h,f32->",h,hdg) end
    return true
end
local function freeze(v)
    if exists(p) and call("ENTITY::FREEZE_ENTITY_POSITION","h,b->",p,v) then frozen=v;return true end
    return false
end
local function stop_scene()
    if scene then call("STREAMING::LOAD_SCENE_STOP","->");scene=false end
    if focused then call("STREAMING::CLEAR_FOCUS","->");focused=false end
end
local function focus(q,r)
    stop_scene()
    if get("STREAMING::IS_LOAD_SCENE_ACTIVE","->b")==true then return false end
    if not call("STREAMING::SET_FOCUS_POS_AND_VEL","v3,v3->",q.x,q.y,q.z,0,0,0) then return false end
    focused=true
    scene=get("STREAMING::LOAD_SCENE_START_SPHERE","v3,f32,i32->b",q.x,q.y,q.z,r,0)==true
    call("STREAMING::REQUEST_COLLISION_AT_COORD","v3->",q.x,q.y,q.z)
    return true
end
local function stop_sound(id)
    if id then pcall(vise.audio.stop,id);audio_ids[id]=nil end
end
local function silence()
    for id in pairs(audio_ids) do pcall(vise.audio.stop,id) end
    audio_ids={};hum,roar,lament=nil,nil,nil;humNext,humTail=0,nil
end
local function sound(name,q,vol,near,far)
    if not (vise.audio and vise.audio.play_at) then return nil end
    if clock<(audio_retry[name] or 0) then return nil end
    local ok,id=pcall(vise.audio.play_at,"backrooms067/"..name..".wav",q.x,q.y,q.z,{volume=vol,near=near,far=far})
    if ok and type(id)=="number" and id>0 then audio_ids[id]=true;return id end
    audio_retry[name]=clock+1.5;log("AUDIO_FAILED "..name)
    if name=="scream" and vise.audio.play then pcall(vise.audio.play,"backrooms067/scream.wav") end
end
local function variant(m,key)
    local n=key=="step" and 4 or 12
    local bag=m[key.."Bag"]
    if not bag or #bag==0 then
        bag={}
        for i=1,n do
            local j=math.random(1,i)
            bag[i]=bag[j];bag[j]=i
        end
        if bag[n]==m[key] then bag[n],bag[1]=bag[1],bag[n] end
        m[key.."Bag"]=bag
    end
    local idx=table.remove(bag)
    if key=="step" then m[key]=idx;return "step"..idx end
    m[key]=idx
    return (key=="cry" and "alarm" or key)..(idx>1 and tostring(idx) or "")
end
local function clean_finished_audio()
    if not vise.audio then return end
    for id in pairs(audio_ids) do
        local ok,b=pcall(vise.audio.playing,id)
        if not ok or not b then audio_ids[id]=nil end
    end
end
-- Explicit tracked requests; no "closest object" guessing, never delete an unrelated object.
local function release(r) call("VISE::_CREATE_RELEASE","u32->",r) end
local function remove(h)
    if not valid(h) then owned[h]=nil;return true end
    local ok,ex=call("ENTITY::DOES_ENTITY_EXIST","h->b",h)
    if not ok then return false end
    if ex==false then owned[h]=nil;return true end
    call("ENTITY::SET_ENTITY_AS_MISSION_ENTITY","h,b,b->",h,true,true)
    local b=buffer.create(16);buffer.writestring(b,0,h,16)
    if call("ENTITY::DELETE_ENTITY","buf->",b) and get("ENTITY::DOES_ENTITY_EXIST","h->b",h)==false then
        owned[h]=nil;return true
    end
    return false
end
local function mark_remove(h) if h and owned[h] then owned[h].remove=true end end
local function sweep_removals(all)
    local n=0
    for h,entry in pairs(owned) do
        if all or entry.remove then
            remove(h);n=n+1;if n>=6 then break end
        end
    end
end
local function submit(j)
    local r=get("VISE::_CREATE_OBJECT_TRACKED","u64,v3,b->u32",j.hash,j.x,j.y,j.z,false)
    if type(r)~="number" or r<=0 then log("SPAWN_REFUSED "..j.kind.." "..tostring(j.name));return false end
    pending[#pending+1]={id=r,job=j,t=0}
    return true
end
local function configure(j,h)
    owned[h]={kind=j.kind,sector=j.sector}
    if not call("ENTITY::FREEZE_ENTITY_POSITION","h,b->",h,true) then return false end
    if not warp(h,j,j.yaw or 0) then return false end
    if not call("ENTITY::SET_ENTITY_COLLISION","h,b,b,b->",h,j.solid==true,j.solid==true,false) then return false end
    -- Every collision surface has its own modular visual mesh; stock
    -- physical containers are never rendered over the custom floor.
    local show=j.solid~=true and j.kind~="monster"
    if not call("ENTITY::SET_ENTITY_VISIBLE","h,b->",h,show) then return false end
    owned[h].shown=show
    if j.render_id and vise.native.resolve("ENTITY::SET_ENTITY_ALPHA") then
        call("ENTITY::SET_ENTITY_ALPHA","h,i32,b->",h,255,false)
    end
    if not call("ENTITY::SET_ENTITY_AS_MISSION_ENTITY","h,b,b->",h,true,true) then return false end
    if j.page then pages[j.page].handle=h end
    if j.part then monparts[j.part]=h end
    if j.render_id then visual_handles[j.render_id]=h;owned[h].render_id=j.render_id end
    if j.sector then
        local c=chunks[j.sector]
        c.done=c.done+1;j.object=h
    end
    return true
end
local function poll(d,discard)
    local fail=false
    for i=#pending,1,-1 do
        local r=pending[i];r.t=r.t+d
        local state,h=get("VISE::_CREATE_RESULT","u32->i32,h",r.id)
        if state==2 then
            release(r.id);table.remove(pending,i)
            if valid(h) then
                if discard or r.discard then owned[h]={kind=r.job.kind,remove=true}
                elseif not configure(r.job,h) then mark_remove(h);if r.job.kind~="wall_optional" then fail=true end;log("CONFIG_FAILED "..r.job.kind) end
            else if r.job.kind~="wall_optional" then fail=true end;log("BAD_HANDLE "..r.job.kind) end
        elseif state==3 or state==0 then
            release(r.id);table.remove(pending,i);if r.job.kind~="wall_optional" then fail=true end;log("SPAWN_FAILED "..r.job.kind.." state="..tostring(state))
        elseif r.t>C.spawn_timeout and not r.discard then
            r.discard=true;if r.job.kind~="wall_optional" then fail=true end;log("SPAWN_TIMEOUT "..r.job.kind)
        elseif r.t>65 then
            release(r.id);table.remove(pending,i);if r.job.kind~="wall_optional" then fail=true end;log("SPAWN_FINAL_TIMEOUT "..r.job.kind)
        end
    end
    return not fail
end
-- Calibrate from the actual physical model, not an unrelated camera model.
-- User logs 0.5.2/0.5.3/0.6 measured successful 12m containers:
-- 2.65 x 12.18..12.21 x 2.82 metres. These dimensions also identify
-- the ABI (packed or padded floats). Offsets are still read from the
-- active runtime, never assumed. Real floor/roof rays remain mandatory.
local calibration={i=1,cycle=0,wait=0,requests={},logged={}}
local function release_calibration()
    if vise.native.resolve("STREAMING::SET_MODEL_AS_NO_LONGER_NEEDED") then
        for h in pairs(calibration.requests) do
            call("STREAMING::SET_MODEL_AS_NO_LONGER_NEEDED","u64->",h)
        end
    end
    calibration.requests={}
end
local function read_floor_bounds(hash,name)
    local lo,hi=buffer.create(32),buffer.create(32)
    if not call("MISC::GET_MODEL_DIMENSIONS","u64,buf,buf->",hash,lo,hi) then return nil,"native failed" end
    for _,stride in ipairs({4,8}) do
        local a,b={},{}
        local ok=true
        for k=1,3 do
            a[k]=buffer.readf32(lo,(k-1)*stride);b[k]=buffer.readf32(hi,(k-1)*stride)
            if not (good(a[k]) and good(b[k]) and b[k]-a[k]>.005 and math.abs(a[k])<30 and math.abs(b[k])<30) then ok=false end
        end
        if ok then
            local d={b[1]-a[1],b[2]-a[2],b[3]-a[3]}
            if d[1]>=2.53 and d[2]>=12.13 and math.abs(d[1]-2.65)<.20 and math.abs(d[2]-12.20)<.35 and math.abs(d[3]-2.82)<.25 then
                local m={name=name,min=a,max=b,d=d,c={(a[1]+b[1])/2,(a[2]+b[2])/2,(a[3]+b[3])/2},hash=hash}
                log(string.format("BOUNDS_STRIDE %d | %s min=%.3f,%.3f,%.3f max=%.3f,%.3f,%.3f",stride,name,a[1],a[2],a[3],b[1],b[2],b[3]))
                return m
            end
        end
    end
    return nil,string.format("lo4=(%.3f,%.3f,%.3f) hi4=(%.3f,%.3f,%.3f) lo8=(%.3f,%.3f,%.3f) hi8=(%.3f,%.3f,%.3f)",
        buffer.readf32(lo,0),buffer.readf32(lo,4),buffer.readf32(lo,8),
        buffer.readf32(hi,0),buffer.readf32(hi,4),buffer.readf32(hi,8),
        buffer.readf32(lo,0),buffer.readf32(lo,8),buffer.readf32(lo,16),
        buffer.readf32(hi,0),buffer.readf32(hi,8),buffer.readf32(hi,16))
end
local function reset_calibration()
    release_calibration()
    floor_model,wall_model=nil,nil;wall_offsets={}
    calibration={i=1,cycle=0,wait=0,requests={},logged={}}
end
local function calibrate_step(d)
    calibration.wait=calibration.wait-d
    if calibration.wait>0 then return nil end
    calibration.wait=.12
    local name=C.floor_models[calibration.i]
    calibration.i=calibration.i+1
    if calibration.i>#C.floor_models then calibration.i=1;calibration.cycle=calibration.cycle+1 end
    local h=model(name)
    if h then
        -- A valid model can still return empty metadata before streaming.
        -- Submit each request once; retry the bounds in later game ticks.
        if not calibration.requests[h] and vise.native.resolve("STREAMING::REQUEST_MODEL") then
            if call("STREAMING::REQUEST_MODEL","u64->",h) then calibration.requests[h]=true end
        end
        local m,why=read_floor_bounds(h,name)
        if m then
            floor_model=m
            log(string.format("SOLIDS floor=%s %.2f %.2f %.2f",m.name,m.d[1],m.d[2],m.d[3]))
            return true
        end
        if not calibration.logged[name] or calibration.cycle==3 and calibration.logged[name]~=3 then
            calibration.logged[name]=calibration.cycle
            log("BOUNDS_PENDING "..name.." "..tostring(why))
        end
    elseif not calibration.logged[name] then
        calibration.logged[name]=calibration.cycle
        log("BOUNDS_PENDING "..name.." model not registered")
    end
    return nil
end
local function job(kind,h,name,x,y,z,yaw,solid,idx)
    local j={kind=kind,hash=h,name=name,x=OX+x,y=OY+y,z=Z+z,yaw=yaw or 0,solid=solid}
    if kind=="page" then j.page=idx elseif kind=="monster" then j.part=idx end
    return j
end
local function solid_job(kind,m,cx,cy,z,yaw)
    -- cx/cy: world-space target for the centre of model bounding footprint.
    local ca,sa=math.cos(yaw),math.sin(yaw)
    local x=cx-(ca*m.c[1]-sa*m.c[2])
    local y=cy-(sa*m.c[1]+ca*m.c[2])
    return job(kind,m.hash,m.name,x,y,z,yaw,true)
end
local function page_job(i)
    local a=MAP.pages[i]
    return job("page",model("br067_page"),"br067_page",a.x,a.y,a.z,a.yaw,false,i)
end
-- 12m sectors: visible meshes remain lightweight/loaded while the physical
-- floor and ceiling are created and verified only around the player.
local SECTOR=MAP.cell*2
local SN=MAP.n/2
local function sector_id(q)
    local x=math.floor((q.x-OX)/SECTOR)
    local y=math.floor((q.y-OY)/SECTOR)
    if x>=0 and y>=0 and x<SN and y<SN then return y*SN+x+1 end
end
local function sector_dist(a,b)
    return math.max(math.abs((a-1)%SN-(b-1)%SN),math.abs(math.floor((a-1)/SN)-math.floor((b-1)/SN)))
end
local function floor_jobs(id)
    local a=MAP.sectors[id]
    local c=chunks[id];local f=floor_model
    local nx=math.ceil(SECTOR/(f.d[1]-.12));local ny=math.ceil(SECTOR/(f.d[2]-.12))
    local dx,dy=SECTOR/nx,SECTOR/ny
    local list={}
    for ix=1,nx do for iy=1,ny do
        local x=a.x-SECTOR/2+(ix-.5)*dx
        local y=a.y-SECTOR/2+(iy-.5)*dy
        local fl=solid_job("floor",f,x,y,-.035-f.max[3],0)
        local ro=solid_job("roof",f,x,y,MAP.height+.045-f.min[3],0)
        fl.sector=id;ro.sector=id;list[#list+1]=fl;list[#list+1]=ro
    end end
    c.floor="building";c.done=0;c.expected=#list;c.list=list;c.next=1;c.verify=nil;c.wait=0;c.retries=0
    return list
end
local function floor_rays(id)
    local a=MAP.sectors[id];local rays={}
    for _,dx in ipairs({-3,3}) do for _,dy in ipairs({-3,3}) do
        local x,y=OX+a.x+dx,OY+a.y+dy
        rays[#rays+1]={kind="floor",a={x=x,y=y,z=Z+.75},b={x=x,y=y,z=Z-.75},z=Z}
        rays[#rays+1]={kind="roof",a={x=x,y=y,z=Z+MAP.height-.45},b={x=x,y=y,z=Z+MAP.height+.75},z=Z+MAP.height}
    end end
    return rays
end
local function is_ready(id)
    local c=id and chunks[id]
    return c and c.floor=="ready" and c.visual=="ready"
end
local function modular_plan()
    visual_jobs,visual_handles={},{}
    local hashes={}
    for _,name in ipairs(VISUAL_MODELS) do
        hashes[name]=model(name)
        if not hashes[name] then log("MODULAR_MODEL_MISSING "..name);return false end
    end
    for i,a in ipairs(VISUALS) do
        local j=job("architecture",hashes[a[1]],a[1],a[2],a[3],a[4],0,false)
        j.render_id=i;visual_jobs[i]=j
        jobs[#jobs+1]=j
    end
    -- Four permanent 72 m floor pieces. No collision or moving supports.
    local carpet=model("br703_carpet")
    if not carpet then log("CARPET_MODEL_MISSING");return false end
    for ix=0,1 do for iy=0,1 do
        local j=job("architecture",carpet,"br703_carpet",36+72*ix,36+72*iy,.016-.0225,0,false)
        j.render_id=#visual_jobs+1
        visual_jobs[j.render_id]=j
        jobs[#jobs+1]=j
    end end
    log("CARPET_703 | stock yellow | 4 panels")
    return true
end
local PARTS={"br067_body","br067_arm","br067_arm","br067_leg","br067_leg"}
local function make_jobs()
    jobs,pages,rays={},{},{}
    chunks={};entry_sectors={}
    moving_id,last_sid,settled_sid,move_seen=nil,nil,nil,false
    for i=1,#MAP.sectors do chunks[i]={visual="pending",floor="none"} end
    spawn_sector=sector_id(world(MAP.spawn[1],MAP.spawn[2],.80))
    health_wait,health_cursor,render_trace_wait=0,0,0
    if not modular_plan() then return false end
    -- Verify the entire starting 3-by-3 neighbourhood before releasing the
    -- player. This eliminates the initial invisible streaming boundary.
    for i=1,#MAP.sectors do
        if sector_dist(i,spawn_sector)<=1 then
            local js=floor_jobs(i);entry_sectors[#entry_sectors+1]=i
            for _,j in ipairs(js) do jobs[#jobs+1]=j end
            chunks[i].next=#js+1
            for _,r in ipairs(floor_rays(i)) do rays[#rays+1]=r end
        end
    end
    for i,a in ipairs(MAP.pages) do
        local b=world(a.x,a.y,a.z);b.cell=a.cell;b.nx=a.nx;b.ny=a.ny;b.taken=false
        pages[i]=b;jobs[#jobs+1]=page_job(i)
    end
    -- Invisible, non-colliding parts, only revealed after collecting page one.
    for i,name in ipairs(PARTS) do
        local h=model(name)
        if not h then return false end
        jobs[#jobs+1]=job("monster",h,name,MAP.spawn[1],MAP.spawn[2],-5-i*.5,0,false,i)
    end
    log("START_PLAN "..#jobs.." initial native entities, "..#rays.." essential rays | modular visuals="..#visual_jobs.." | spawn sectors="..#entry_sectors)
    index,rayindex,raytries=1,1,0
    return #jobs<=C.max_jobs
end
local function safe_stream_position(a,b)
    local dx,dy=b.x-a.x,b.y-a.y
    local n=math.max(1,math.ceil(math.sqrt(dx*dx+dy*dy)/.18))
    local x,y=a.x,a.y
    for j=1,n do
        local xx,yy=a.x+dx*j/n,a.y+dy*j/n
        if not is_ready(sector_id({x=xx,y=yy})) then return x,y,true end
        x,y=xx,yy
    end
    return x,y,false
end

local function ray_hit(r)
    local a,b=r.a,r.b
    local id=get("SHAPETEST::START_EXPENSIVE_SYNCHRONOUS_SHAPE_TEST_LOS_PROBE","v3,v3,i32,h,i32->i32",a.x,a.y,a.z,b.x,b.y,b.z,17,p,7)
    if type(id)~="number" or id==0 then return false,"no shape test handle" end
    local hit,e,n,ent=buffer.create(16),buffer.create(32),buffer.create(32),buffer.create(32)
    local s=get("SHAPETEST::GET_SHAPE_TEST_RESULT","i32,buf,buf,buf,buf,b->u32",id,hit,e,n,ent,false)
    if s~=2 or buffer.readu8(hit,0)==0 then return false,"state="..tostring(s).." hit="..buffer.readu8(hit,0) end
    local h=buffer.readstring(ent,0,16)
    local own=owned[h]
    if own and own.kind~=r.kind then return false,"unexpected hit kind="..own.kind end
    -- Some releases return zero entity handles for static shapes. Exact
    -- coordinate and shape type checks also protect against a bogus hit.
    for _,stride in ipairs({4,8}) do
        local x,y,z=buffer.readf32(e,0),buffer.readf32(e,stride),buffer.readf32(e,stride*2)
        if good(x) and good(y) and good(z) then
            if r.z then
                if math.abs(x-a.x)<.12 and math.abs(y-a.y)<.12 and math.abs(z-r.z)<.38 then return true end
            elseif math.abs(x-r.x)<.6 and math.abs(y-r.y)<.6 and math.abs(z-a.z)<.1 then return true end
        end
    end
    return false,string.format("hit kind=%s coords4=(%.3f,%.3f,%.3f) coords8=(%.3f,%.3f,%.3f)",
        own and own.kind or "unknown",buffer.readf32(e,0),buffer.readf32(e,4),buffer.readf32(e,8),
        buffer.readf32(e,0),buffer.readf32(e,8),buffer.readf32(e,16))
end
local function render_health(d,q)
    local sid=sector_id(q)
    if not sid then return false end
    health_wait=health_wait-d
    if health_wait>0 then return true end
    health_wait=.18
    if clock>=render_trace_wait then
        render_trace_wait=clock+5
        local cx,cy,cz
        if vise.native.resolve("CAMERA::GET_FINAL_RENDERED_CAM_COORD") then cx,cy,cz=get("CAMERA::GET_FINAL_RENDERED_CAM_COORD","->v3") end
        local room=math.floor((q.x-OX)/36)*4+math.floor((q.y-OY)/36)+2
        if vise.native.resolve("ENTITY::IS_ENTITY_ON_SCREEN") and exists(visual_handles[room]) and exists(visual_handles[1]) then
            log("VIEW_CHECK room="..room.." onScreen="..tostring(get("ENTITY::IS_ENTITY_ON_SCREEN","h->b",visual_handles[room])).." liner="..tostring(get("ENTITY::IS_ENTITY_ON_SCREEN","h->b",visual_handles[1])))
        end
        local n=0;for _,h in pairs(visual_handles) do if h then n=n+1 end end
        log(string.format("RENDER_TRACE sector=%d modular=%d/%d player=%.2f,%.2f,%.2f finalCam=%s,%s,%s",sid,n,#visual_jobs,q.x,q.y,q.z,tostring(cx),tostring(cy),tostring(cz)))
    end
    -- Round-robin audit of 2 objects plus periodic trace; do not make a
    -- native call for every piece on every frame.
    for _=1,2 do
        health_cursor=health_cursor%#visual_jobs+1
        local i=health_cursor;local j=visual_jobs[i];local h=visual_handles[i]
        if not h or not exists(h) then
            log("RENDER_MODULAR_LOST "..i.." "..j.name)
            if h then owned[h]=nil;visual_handles[i]=nil end
            return false
        end
        do
            if vise.native.resolve("ENTITY::IS_ENTITY_VISIBLE") and get("ENTITY::IS_ENTITY_VISIBLE","h->b",h)==false then
                log("RENDER_RECOVER_VISIBILITY "..i.." "..j.name)
                call("ENTITY::SET_ENTITY_VISIBLE","h,b->",h,true)
            end
            if vise.native.resolve("ENTITY::GET_ENTITY_ALPHA") and vise.native.resolve("ENTITY::SET_ENTITY_ALPHA") then
                local alpha=get("ENTITY::GET_ENTITY_ALPHA","h->i32",h)
                if type(alpha)=="number" and alpha>=0 and alpha<255 then
                    log("RENDER_RECOVER_ALPHA "..i.." "..j.name.." alpha="..alpha)
                    call("ENTITY::SET_ENTITY_ALPHA","h,i32,b->",h,255,false)
                end
            end
        end
    end
    return true
end
-- Only the nine sets of invisible supports move. Visible geometry stays fixed.
-- No entity creation, release or deletion is necessary in play or reset.
local function stream_update(d,q)
    local sid=sector_id(q)
    if not sid then return false end
    local reset=phase=="reset" or phase=="transfer"
    if not reset and settled_sid==sid then return true end
    local keep=sid
    if reset then
        local actual=pos(p)
        keep=actual and sector_id(actual)
        if not keep then return false end
    end
    if last_sid~=sid then
        log("SECTOR_ENTER "..sid.." phase="..phase)
        last_sid=sid;settled_sid=nil
    end
    -- Two synchronous rays per tick (three below 8 Hz), against moved pieces
    -- only. Do not copy the source sector's old readiness flag.
    local budget=d>=.125 and 3 or 2
    local waiting=false
    local first,score=nil,math.huge
    for i,c in ipairs(chunks) do
        if c.floor=="verifying" then
            c.wait=c.wait+d
            waiting=true
            if c.wait>=.3 then
                local a=MAP.sectors[i]
                local ds=(OX+a.x-q.x)^2+(OY+a.y-q.y)^2
                if ds<score then first,score=i,ds end
            end
        end
    end
    if first then
        local c=chunks[first]
        while budget>0 and c.vi<=#c.verify do
            local ok,why=ray_hit(c.verify[c.vi]);budget=budget-1
            if ok then c.vi=c.vi+1;c.retries=0
            else
                c.retries=c.retries+1
                if c.retries>=20 then
                    log("SECTOR_COLLISION_FAIL "..first.." ray="..c.vi.." "..tostring(why))
                    return false
                end
                break
            end
        end
        if c.vi>#c.verify then
            c.floor="ready";c.verify=nil;log("SECTOR_READY "..first)
        end
    end
    if not moving_id then
        local src,dst=nil,nil
        local far,near=-1,math.huge
        for i,c in ipairs(chunks) do
            local needed=(reset and i==sid) or (not reset and sector_dist(i,sid)<=1)
            local a=MAP.sectors[i]
            local dx,dy=OX+a.x-q.x,OY+a.y-q.y
            local ds=dx*dx+dy*dy
            if needed and c.floor=="none" and ds<near then dst=i;near=ds end
            if not needed and i~=keep and c.floor=="ready" and ds>far then src=i;far=ds end
        end
        if not dst then
            if not reset and not waiting then settled_sid=sid end
            return true
        end
        settled_sid=nil
        if not src then
            if not waiting then log("NO_FREE_SUPPORT target="..dst);return false end
            return true
        end
        local old=chunks[src]
        local js=floor_jobs(dst)
        if not old.list or #old.list~=#js then return false end
        for i,j in ipairs(js) do
            local h=old.list[i].object
            if not h or not owned[h] or owned[h].sector~=src or owned[h].kind~=j.kind then return false end
            j.object=h
        end
        -- Mark unavailable before the first move, even for an instant U-turn.
        old.list=nil;old.floor="none";old.done=0
        moving_id=dst
        log("SUPPORT_MOVE "..src.." -> "..dst.." keep="..keep)
    end
    local c=chunks[moving_id]
    for _=1,(d>=.125 and 5 or 3) do
        local j=c.list[c.next]
        local h=j.object
        if not exists(h) or not warp(h,j,nil) then log("SUPPORT_LOST "..moving_id);return false end
        owned[h].sector=moving_id
        c.next=c.next+1;c.done=c.done+1
        if c.next>#c.list then
            c.floor="verifying";c.verify=floor_rays(moving_id);c.vi=1;c.wait=0;c.retries=0
            moving_id=nil
            break
        end
    end
    return true
end

-- Use the real game camera normally. If it would leave the room or pass
-- through a wall, render a native scripted third-person camera at the
-- shortened boom position, mirroring the player's gameplay view.
local camera_boxes={}
local function loadCamera()
camera_boxes={}
for _,w in ipairs(MAP.walls) do
    local x,y=OX+w[1],OY+w[2]
    local hx,hy
    if w[3]==1 then hx,hy=MAP.thickness*.5+.20,MAP.cell*.5+.20
    else hx,hy=MAP.cell*.5+.20,MAP.thickness*.5+.20 end
    camera_boxes[#camera_boxes+1]={l=x-hx,r=x+hx,b=y-hy,t=y+hy}
end
for _,o in ipairs(MAP.obstacles) do
    local x,y=OX+o[1],OY+o[2];local hx,hy=o[3]*.5+.20,o[4]*.5+.20
    camera_boxes[#camera_boxes+1]={l=x-hx,r=x+hx,b=y-hy,t=y+hy}
end
end
local function clip_camera(a,b)
    local dx,dy,dz=b.x-a.x,b.y-a.y,b.z-a.z
    local first=1
    local lx,rx=math.min(a.x,b.x),math.max(a.x,b.x)
    local ly,ry=math.min(a.y,b.y),math.max(a.y,b.y)
    for _,w in ipairs(nearby(camera_boxes,lx,ly,rx,ry)) do
        if w.r>=lx and w.l<=rx and w.t>=ly and w.b<=ry then
            local t=sweep_box(a.x,a.y,dx,dy,w)
            if t and t<first then first=t end
        end
    end
    local lo,hi=Z+.32,Z+MAP.height-.34
    if dz<0 and b.z<lo then first=math.min(first,(lo-a.z)/dz) end
    if dz>0 and b.z>hi then first=math.min(first,(hi-a.z)/dz) end
    first=clamp(first,0,1)
    if first<1 then first=math.max(0,first-.035/math.max(.1,dist(a,b))) end
    return {x=a.x+dx*first,y=a.y+dy*first,z=clamp(a.z+dz*first,lo,hi)},first<.999
end
local function cam_off()
    if camera_handle then
        call("CAMERA::RENDER_SCRIPT_CAMS","b,b,i32,b,b,i32->",false,false,0,true,false,0)
        call("CAMERA::SET_CAM_ACTIVE","i32,b->",camera_handle,false)
        call("CAMERA::DESTROY_CAM","i32,b->",camera_handle,false)
    end
    camera_handle=nil;camera_mode=nil;camera_clear=0
end
local function cam_set(q,rx,ry,rz,fov,mode)
    if not camera_handle then
        if not vise.native.resolve("CAMERA::CREATE_CAMERA") then return false end
        local v=get("CAMERA::CREATE_CAMERA","u32,b->i32",0x397ED48C,true)
        if type(v)~="number" or v==0 then return false end
        camera_handle=v
        call("CAMERA::SET_CAM_ACTIVE","i32,b->",v,true)
        call("CAMERA::RENDER_SCRIPT_CAMS","b,b,i32,b,b,i32->",true,false,0,true,false,0)
    end
    if not call("CAMERA::SET_CAM_COORD","i32,v3,b->",camera_handle,q.x,q.y,q.z,true) then cam_off();return false end
    if not call("CAMERA::SET_CAM_ROT","i32,v3,i32,b->",camera_handle,rx,ry,rz,2,true) then cam_off();return false end
    call("CAMERA::SET_CAM_FOV","i32,f32->",camera_handle,fov)
    camera_mode=mode;return true
end
local function camera_update(d,q,h)
    local x,y,z=get("CAMERA::GET_GAMEPLAY_CAM_COORD","->v3")
    local rx,ry,rz=get("CAMERA::GET_GAMEPLAY_CAM_ROT","i32->v3",2)
    if not (good(x) and good(y) and good(z) and good(rx) and good(ry) and good(rz)) then
        if not camera_failed_read then camera_failed_read=true;log("CAMERA_COORD_UNAVAILABLE") end
        return
    end
    local fov=get("CAMERA::GET_GAMEPLAY_CAM_FOV","->f32")
    if not good(fov) or fov<20 or fov>100 then fov=55 end
    local pivot={x=q.x,y=q.y,z=clamp(q.z+.65,Z+.52,Z+MAP.height-.42)}
    local target={x=x,y=y,z=z}
    -- If the gameplay camera hasn't caught up with a teleport, derive a
    -- short third-person boom from the live gameplay heading instead.
    if dxy(pivot,target)>8 or math.abs(target.z-pivot.z)>6 then
        target={x=pivot.x+math.sin(rz)*2.65,y=pivot.y-math.cos(rz)*2.65,z=pivot.z+.35}
    end
    local fixed,blocked=clip_camera(pivot,target)
    if blocked then
        if not camera_mode then log("CAMERA_GUARD_ENTER") end
        camera_clear=0
        if not cam_set(fixed,rx,ry,rz,fov,"guard") and not camera_warn then camera_warn=true;log("CAMERA_GUARD_UNAVAILABLE") end
    elseif camera_mode=="guard" then
        camera_clear=camera_clear+d
        if camera_clear>=.24 then cam_off()
        else cam_set(fixed,rx,ry,rz,fov,"guard") end
    end
end
local function map_hide()
    if not minimap_hidden and vise.native.resolve("MAP::_SET_SHOW_MINIMAP_OVERRIDE") then
        minimap_hidden=call("MAP::_SET_SHOW_MINIMAP_OVERRIDE","b->",false)
    end
end
local function restore_view()
    cam_off()
    if minimap_hidden then call("MAP::_SET_SHOW_MINIMAP_OVERRIDE","b->",true);minimap_hidden=false end
end

-- Keep the world changes local to a Backrooms visit.
local sky={}
function sky.lock()
    if sky.active then return end
    sky.active=true
    sky.h=get("CLOCK::GET_CLOCK_HOURS","->i32")
    sky.m=get("CLOCK::GET_CLOCK_MINUTES","->i32")
    sky.s=get("CLOCK::GET_CLOCK_SECONDS","->i32")
    sky.paused=get("CLOCK::_IS_CLOCK_PAUSED","->b")
    sky.before=get("MISC::GET_PREV_WEATHER_TYPE_HASH_NAME","->u32")
    sky.sun=vise.joaat("sunny")
    sky.timeOK=good(sky.h) and good(sky.m) and good(sky.s) and sky.h>=0 and sky.h<24 and sky.m>=0 and sky.m<60 and sky.s>=0 and sky.s<60
    if sky.timeOK then
        sky.changed=call("CLOCK::SET_CLOCK_TIME","i32,i32,i32,b->",12,0,0,true)
        sky.froze=sky.changed and sky.paused==false and call("CLOCK::PAUSE_CLOCK","b->",true)
    end
    sky.weather=call("MISC::SET_CURR_WEATHER_STATE","u32,u32,f32,b->",sky.sun,sky.sun,0,true)
    sky.next=clock+.5
    log("SUNNY_NOON clock="..tostring(sky.changed).." weather="..tostring(sky.weather))
end
function sky.keep()
    if not sky.active or clock<sky.next then return end
    sky.next=clock+.5
    if sky.changed then
        if not sky.froze or get("CLOCK::GET_CLOCK_HOURS","->i32")~=12 or get("CLOCK::GET_CLOCK_MINUTES","->i32")~=0 then
            call("CLOCK::SET_CLOCK_TIME","i32,i32,i32,b->",12,0,0,true)
        end
    end
    if sky.weather then call("MISC::SET_CURR_WEATHER_STATE","u32,u32,f32,b->",sky.sun,sky.sun,0,true) end
end
function sky.restore()
    if not sky.active then return end
    sky.active=false
    if sky.changed then call("CLOCK::SET_CLOCK_TIME","i32,i32,i32,b->",sky.h,sky.m,sky.s,true) end
    if sky.froze then call("CLOCK::PAUSE_CLOCK","b->",false) end
    if sky.weather then
        if type(sky.before)=="number" and sky.before~=0 then
            call("MISC::SET_CURR_WEATHER_STATE","u32,u32,f32,b->",sky.before,sky.before,0,false)
        end
        call("MISC::_SET_WEATHER_TYPE_FROZEN","b->",false)
    end
    sky.changed=false;sky.froze=false;sky.weather=false
    log("WORLD_RELEASED")
end
local function return_to_world(reason)
    if phase=="idle" or phase=="return" or phase=="return_verify" or phase=="cleanup" then return end
    sky.restore()
    return_reason=reason;silence();restore_view();release_calibration()
    for _,r in ipairs(pending) do r.discard=true end
    if moved and origin and p==player() and exists(p) then
        freeze(true);focus(origin,40);phase="return";elapsed=0;return_retry=0
        notice(reason.." | Retour...",12)
    else
        if frozen then freeze(false) end
        stop_scene();phase="cleanup";elapsed=0;notice(reason,8)
    end
end
-- Startup and idle warm-up use the same list of shipped custom models.
function layout.select()
    local id=math.random(1,3)
    if id==layout.previous then id=id%3+1 end
    local plan=layout.list[id]
    if not plan then
        local name="backrooms7_map"..id
        log("MAP_LOAD_BEGIN "..name)
        local ok,result=pcall(require,name)
        if not ok or type(result)~="table" or type(result.map)~="table" then
            log("MAP_LOAD_ERROR "..name.." "..tostring(result))
            return false
        end
        plan=result
        layout.list[id]=plan
    end
    if not (plan.map.graph and #plan.map.graph==576 and plan.map.sets and #plan.map.sets==8 and plan.vis and #plan.vis==17 and plan.bins and plan.light and plan.plates) then
        log("MAP_DATA_INVALID "..id);return false
    end
    layout.id=id
    MAP,VISUALS,VISUAL_MODELS=plan.map,plan.vis,plan.models
    local set=math.random(1,8)
    if set==layout.used[id] then set=set%8+1 end
    layout.used[id]=set
    MAP.pages=MAP.sets[set]
    bins,lightSets=plan.bins,plan.light
    travel={plates=plan.plates,cool=0}
    loadWalls();loadCamera()
    required_models={"br067_page","br067_body","br067_arm","br067_leg","br703_carpet"}
    for _,name in ipairs(VISUAL_MODELS) do required_models[#required_models+1]=name end
    prewarm_next,prewarm_wait=1,1
    log("LAYOUT "..id.." pages="..set)
    return true
end
function layout.ensure()
    local ok,ready=pcall(layout.select)
    if not ok then log("MAP_INIT_ERROR "..tostring(ready)) end
    if not ok or ready~=true then
        layout.id=0
        layout.retry_at=clock+5
        notice("Plan Backrooms indisponible. Verifie scripts/lib et vise.log.",8)
        return false
    end
    return true
end
local function check_models()
    local missing={}
    for _,name in ipairs(required_models) do
        if not model(name) then missing[#missing+1]=name end
    end
    if #missing>0 then
        log("MISSING_MODELS "..#missing.."/"..#required_models.." "..table.concat(missing,", "))
        notice("Modeles indisponibles ("..#missing..") dont "..missing[1].." | Verifie mods/stream/addon et relance Vodka.",10)
        return false
    end
    log("MODELS_OK "..#required_models.."/"..#required_models)
    return true
end
local function start()
    if layout.id==0 and not layout.ensure() then return end
    if not vise.native.available() or not free() then notice("Mode libre requis, hors mission.");return end
    p=player()
    if not exists(p) or get("PED::IS_PED_ON_FOOT","h->b",p)~=true then notice("Place-toi a pied, hors mission.");return end
    if not (vise.ui and vise.ui.available()) then notice("HUD VISE indisponible.");return end
    for _,api in ipairs({"VISE::_CREATE_OBJECT_TRACKED","VISE::_CREATE_RESULT","VISE::_CREATE_RELEASE","MISC::GET_MODEL_DIMENSIONS",
        "SHAPETEST::START_EXPENSIVE_SYNCHRONOUS_SHAPE_TEST_LOS_PROBE","SHAPETEST::GET_SHAPE_TEST_RESULT","ENTITY::DELETE_ENTITY","ENTITY::FREEZE_ENTITY_POSITION","ENTITY::SET_ENTITY_ROTATION"}) do
        if vise.native.resolve(api)==nil then notice("SDK incomplet : "..api);return end
    end
    if not check_models() then return end
    -- No player movement or freeze until a real floor model is calibrated.
    origin=nil;moved=false
    reset_calibration()
    phase="calibrate";elapsed=0
    sky.lock()
    log("CALIBRATE")
end
local function begin_entry()
    -- The player may have moved during calibration; take a fresh origin.
    if not exists(p) or p~=player() or not free() or get("PED::IS_PED_ON_FOOT","h->b",p)~=true then
        return_to_world("Place-toi a pied, hors mission.");return
    end
    origin=pos(p)
    if not origin then return_to_world("Position du joueur indisponible.");return end
    origin.heading=heading(p)
    if not good(origin.heading) then return_to_world("Orientation indisponible.");return end
    Z=36.0
    if not spawn_wall_test() then return_to_world("Plan de murs invalide. Envoie vise.log.");return end
    if not make_jobs() then return_to_world("Budget de collisions depasse. Envoie vise.log.");return end
    pending,owned,monparts={},{},{}
    monster,monster_fail=nil,false
    count,ambient_wait,sprint_speed,caught_t,flash,reset_fail=0,0,0,0,0,false
    page_hold,page_current,page_latched=0,nil,false
    last_safe=nil;last_guard=0;return_retry=0;far_wait=0
    if not freeze(true) then return_to_world("Impossible de securiser le joueur.");return end
    local q=world(MAP.spawn[1],MAP.spawn[2],1.2)
    if not focus(q,118) then return_to_world("Streaming indisponible.");return end
    -- Real player is kept frozen until all native collisions have been verified.
    phase="prepare";elapsed=0;moved=false
    notice("",120)
end
-- Original entity: five moving native meshes, no zombie skin or off-map
-- navigation mesh required. Navigation uses the same graph as the geometry.
local function spawn_monster(q)
    if monster or monster_fail then return end
    local k=cellof(q);if not k then return end
    local ds=bfs(k,16);local best,score=nil,-100
    for i,d in pairs(ds) do
        local a=point(i)
        if d>=7 and d<=16 and dxy(q,a)>=36 and dxy(q,a)<=58 and not los(q,a) and chunks[sector_id(a)].visual=="ready" then
            local v=15-math.abs(d-10)+math.random()*4
            if v>score then best,score=i,v end
        end
    end
    if not best then
        for i=1,#MAP.graph do local a=point(i);if dxy(q,a)>=36 and not los(q,a) then best=i;break end end
    end
    if not best then return end
    local a=point(best)
    monster={x=a.x,y=a.y,z=Z,yaw=0,stride=0,mode="stalk",nextStep=clock+math.random(7,14),goal=nil,last=nil,lost=0,ready=false,age=0,move=0}
    mon_wait=0
    log("SPAWN_DISTANCE "..math.floor(dxy(q,a)))
    log("ENTITY_REQUEST page="..count.." cell="..best)
end
local function monster_loaded()
    for i=1,5 do if not exists(monparts[i]) then return false end end
    return true
end
local function hide_monster()
    for _,h in pairs(monparts) do
        if not exists(h) or not call("ENTITY::SET_ENTITY_VISIBLE","h,b->",h,false) then return false end
    end
    monster=nil
    stop_sound(roar);roar=nil;stop_sound(lament);lament=nil
    return true
end
local function pose(m,attack)
    local sin,cos=math.sin,math.cos
    local yaw=m.yaw;local sx,sy=cos(yaw),sin(yaw)
    local fx,fy=-sin(yaw),cos(yaw)
    local wobble=.035*math.abs(sin(m.stride))
    local strike=attack and clamp(elapsed/.24,0,1)*clamp((1.12-elapsed)/.53,0,1) or 0
    local base=Z+1.45+wobble-.16*strike
    local swing=math.sin(m.stride)*math.min(.64,m.move*.125)
    local lean=attack and (-.17-.48*strike) or -math.min(.19,m.move*.035)
    local function part(i,side,forward,height,pitch,roll)
        local h=monparts[i];if not h then return end
        local x=m.x+sx*side+fx*forward;local y=m.y+sy*side+fy*forward
        call("ENTITY::SET_ENTITY_COORDS_NO_OFFSET","h,v3,b,b,b,f32->",h,x,y,height,false,false,false,0.0)
        call("ENTITY::SET_ENTITY_ROTATION","h,v3,i32,b->",h,pitch,roll,yaw,2,true)
    end
    local lunge=m.mode=="chase" and math.max(0,sin(m.age*4.3))^8 or 0
    local tilt=.045*sin(m.age*2.7)+.126*math.max(0,sin(m.age*1.7))^12-.116*lunge
    if not attack then lean=lean-.087*lunge end
    local reach=attack and (.45+.84*strike) or (m.mode=="chase" and (.45+.29*lunge) or .08)
    part(1,0,0,base,lean,tilt)
    part(2,-.341,-.04-.74*lean,base+.76+.34*tilt,reach-swing,-.07)
    part(3,.341,-.04-.74*lean,base+.76-.34*tilt,reach+swing,.06)
    part(4,-.134,0,base+.015,swing,.02)
    part(5,.134,0,base+.015,-swing,-.02)
end
local function recover_pages()
    silence();cam_off()
    if not hide_monster() then return_to_world("Entite indisponible.");return end
    count,page_hold,page_current,page_latched=0,0,nil,false
    caught_t,ambient_wait,monster_fail=0,1,false
    settled_sid=nil
    for _,a in ipairs(pages) do
        if not exists(a.handle) or not call("ENTITY::SET_ENTITY_VISIBLE","h,b->",a.handle,true) then
            return_to_world("Page indisponible.");return
        end
        a.taken=false
    end
    phase="reset";elapsed=0;notice("...",12)
end
local function attack_player(q)
    if phase~="play" then return end
    phase="caught";elapsed=0
    freeze(true);silence()
    monster.yaw=math.atan2(-(q.x-monster.x),q.y-monster.y)
    monster.move=0
    pose(monster,true)
    sound("scream",{x=q.x,y=q.y,z=Z+1.55},.87,5,21)
    log("ATTACK page="..count)
end
local function hidden_at(q)
    local v=get("ENTITY::GET_ENTITY_SPEED","h->f32",p)
    if not good(v) or v>1.0 then return false end
    for _,a in ipairs(MAP.hides) do
        if dxy(q,world(a[1],a[2]))<1.6 then return true end
    end
    return false
end
local function visible_between(a,b)
    if not los(a,b) then return false end
    local dx,dy=b.x-a.x,b.y-a.y
    local lx,rx=math.min(a.x,b.x),math.max(a.x,b.x)
    local ly,ry=math.min(a.y,b.y),math.max(a.y,b.y)
    for _,w in ipairs(nearby(camera_boxes,lx,ly,rx,ry)) do
        if w.r>=lx and w.l<=rx and w.t>=ly and w.b<=ry then
            local t=sweep_box(a.x,a.y,dx,dy,w)
            if t and t<.99 then return false end
        end
    end
    return true
end
-- Closest approach of two moving capsules. Never reach through a partition.
local function contact(m,q,oldx,oldy)
    local a=m.prev or q
    local ux,uy=q.x-a.x,q.y-a.y
    local x,y=oldx-a.x,oldy-a.y
    local dx,dy=m.x-oldx-ux,m.y-oldy-uy
    local t=clamp(-(x*dx+y*dy)/math.max(.000001,dx*dx+dy*dy),0,1)
    if (x+t*dx)^2+(y+t*dy)^2>1.16^2 then return false end
    return visible_between({x=oldx+t*(m.x-oldx),y=oldy+t*(m.y-oldy)},{x=a.x+t*ux,y=a.y+t*uy})
end
-- Within a cell, skirt a screen or column using the clear strip around its corners.
function layout.route(m,goal,k)
    local function clear(a,b)
        local x,y=sweep_walls(a,b)
        return math.abs(x-b.x)+math.abs(y-b.y)<.005
    end
    if m.bend and dxy(m,m.bend)>.06 and m.bendCell==k then return m.bend end
    m.bend=nil
    if clear(m,goal) then return goal end
    local center=point(k)
    local best,cost=nil,math.huge
    for _,id in ipairs(bins[1+bucket(m.x,OX)+12*bucket(m.y,OY)]) do
        local w=wall_boxes[id]
        if id>#MAP.walls and MAP.obstacles[id-#MAP.walls][5]==k then
            for _,x in ipairs({w.l-.09,w.r+.09}) do
                for _,y in ipairs({w.b-.09,w.t+.09}) do
                    local a={x=x,y=y}
                    if cellof(a)==k and wall_clear(x,y) and clear(m,a) and dxy(m,a)>.08 then
                        local v=dxy(m,a)+dxy(a,goal)+(clear(a,goal) and 0 or 10)
                        if v<cost then best=a;cost=v end
                    end
                end
            end
        end
    end
    if best then m.bend=best;m.bendCell=k;return best end
    return center
end
local function update_monster(d,q)
    if count<1 then return end
    if not monster then spawn_monster(q);return end
    local m=monster
    m.age=m.age+d
    if not monster_loaded() then return_to_world("Entite indisponible.");return end
    if not m.ready then
        pose(m,false)
        for i=1,5 do
            if not call("ENTITY::SET_ENTITY_VISIBLE","h,b->",monparts[i],true) then
                return_to_world("Entite invisible.");return
            end
        end
        m.ready=true;log("ENTITY_READY")
    end
    local pk,mk=cellof(q),cellof(m)
    if not pk or not mk then return end
    local dx,dy=q.x-m.x,q.y-m.y
    local distance=math.sqrt(dx*dx+dy*dy)
    local oldx,oldy=m.x,m.y
    local cansee=distance<=42 and visible_between(m,q)
    local old=m.mode
    local target,speed,goal=nil,0,nil
    local run=(sprint_speed>0 and sprint_speed or 5.5)*(({.50,.50,.65,.75,.85,.90,.95})[count] or .98)
    target=pk
    if cansee then
        speed=run;m.mode="chase"
        if old~="chase" and clock>=(m.nextCry or 0) then
            stop_sound(m.alarm);stop_sound(roar);roar=nil
            m.alarm=sound(variant(m,"cry"),{x=m.x,y=m.y,z=Z+2},.97,12,65)
            m.nextCry=clock+5;m.nextGrowl=clock+math.random(6,11)
        end
    else
        speed=.94+.025*count;m.mode="stalk"
        if old=="chase" then m.waypoint=nil end
    end
    m.saw=cansee
    local sq={x=m.x,y=m.y,z=Z+2.1}
    if old~=m.mode then
        if m.mode=="chase" then
            stop_sound(lament);lament=nil
            log("CHASE page="..count)
        elseif old=="chase" then
            stop_sound(roar);roar=nil
            ambient_wait=math.random(23,42);log("LOST_SIGHT")
        end
    end
    if m.mode=="chase" and m.saw and clock>=(m.nextGrowl or 0) then
        roar=sound(variant(m,"roar"),sq,.72,8,43)
        m.nextGrowl=clock+math.random(10,18)
    end
    if vise.audio and vise.audio.move then
        if m.alarm then
            local ok,live=pcall(vise.audio.move,m.alarm,sq.x,sq.y,sq.z)
            if not ok or not live then m.alarm=nil end
        end
        if roar then
            local ok,live=pcall(vise.audio.move,roar,sq.x,sq.y,sq.z)
            if not ok or not live then roar=nil end
        end
    end
    if distance<=1.16 and cansee then attack_player(q);return end
    -- Navigate via cell centres. Rejoin a centre before changing route to
    -- avoid cutting a corner or hitting a cover pillar.
    if speed>0 then
        if (cansee or mk==pk) and target==pk then goal=q;m.waypoint=nil
        else
            if m.waypoint and dxy(m,point(m.waypoint))<.16 then m.waypoint=nil end
            if not m.waypoint then
                if dxy(m,point(mk))>.23 then m.waypoint=mk
                else m.waypoint=next_cell(mk,target) or mk end
            end
            goal=point(m.waypoint)
        end
    end
    if goal and cellof(goal)==mk and (not cansee or distance<6) then
        goal=layout.route(m,goal,mk)
    elseif cansee then m.bend=nil end
    m.move=0
    if goal then
        local x,y=goal.x-m.x,goal.y-m.y
        local n=math.sqrt(x*x+y*y)
        if n>.02 then
            local step=math.min(speed*d,n)
            local nx,ny=sweep_walls(m,{x=m.x+x/n*step,y=m.y+y/n*step})
            local moved=math.sqrt((nx-m.x)^2+(ny-m.y)^2)
            m.x,m.y=nx,ny;m.move=moved/math.max(d,.001)
            local yaw=math.atan2(-x,y)
            local delta=math.atan2(math.sin(yaw-m.yaw),math.cos(yaw-m.yaw))
            m.yaw=m.yaw+clamp(delta,-d*7,d*7)
            if moved<.001 then m.waypoint=mk end
            if not cansee and moved>.001 and distance<25 and clock>=(m.nextStep or math.huge) then
                sound(variant(m,"step"),{x=m.x,y=m.y,z=Z+.12},.50,3,28)
                m.nextStep=clock+math.random(12,26)
            end
        end
    end
    if contact(m,q,oldx,oldy) then attack_player(q);return end
    m.prev={x=q.x,y=q.y}
    m.stride=(m.stride+m.move*d*4.4)%(math.pi*2)
    mon_wait=mon_wait-d
    if mon_wait<=0 then mon_wait=.033;pose(m,false) end
end

local function update_pages(d,q)
    local nearest,dd=nil,1.70
    for i,a in ipairs(pages) do
        if not a.taken and a.handle then
            local dx,dy=q.x-a.x,q.y-a.y
            local v=math.sqrt(dx*dx+dy*dy)
            if v<dd and dx*a.nx+dy*a.ny>.03 and math.abs(q.z-a.z)<1.9 and exists(a.handle) then nearest=i;dd=v end
        end
    end
    if nearest~=page_current then page_hold=0;page_current=nearest end
    local pressing=vise.input.pad_is_down("TRIANGLE") or vise.input.is_down("E")
    if not pressing then page_latched=false end
    if nearest and pressing and not page_latched then
        page_hold=page_hold+d
        if page_hold>=.65 then
            local a=pages[nearest]
            if not call("ENTITY::SET_ENTITY_VISIBLE","h,b->",a.handle,false) then
                return_to_world("Page indisponible.");return
            end
            a.taken=true
            count=count+1;page_hold=0;page_current=nil;page_latched=true
            ambient_wait=math.random(24,43)
            sound("page"..count,{x=q.x,y=q.y,z=q.z+.5},.84,5,20)
            log("PAGE "..count.."/12")
            if count==#MAP.pages then phase="won";elapsed=0;freeze(true);notice("12 / 12 pages - Sortie trouvee",3) end
        end
    else page_hold=0 end
end
local function ambient(d,q,h)
    if vise.audio and vise.audio.listener then pcall(vise.audio.listener,q.x,q.y,q.z,h) end
    -- 48 s ballast recording with a half-second overlap.
    if vise.audio and vise.audio.move then
        if humTail and clock>=humNext-46.5 then stop_sound(humTail);humTail=nil end
        if humTail then pcall(vise.audio.move,humTail,q.x,q.y,q.z) end
        if hum then
            local ok,live=pcall(vise.audio.move,hum,q.x,q.y,q.z)
            if not ok or not live then audio_ids[hum]=nil;hum=nil end
        end
        if not hum or clock>=humNext then
            local id=sound("ballast",q,.116,3,7)
            if id then humTail=hum;hum=id;humNext=clock+47.5 end
        end
    end
    ambient_wait=ambient_wait-d
    if ambient_wait<=0 then
        clean_finished_audio()
        if monster and monster.ready and monster.mode~="chase" and dxy(monster,q)<15 then
            lament=sound("breath",{x=monster.x,y=monster.y,z=Z+1.85},.30,3,18)
        end
        ambient_wait=math.random(24,43)
    end
end
-- Project only visible fixture faces. Native lights still illuminate the room.
local fixtures={}
local function lights(q)
    fixtures={}
    local k=cellof(q)
    if not k then return end
    local cx,cy,cz=get("CAMERA::GET_FINAL_RENDERED_CAM_COORD","->v3")
    local rx,ry,rz=get("CAMERA::GET_GAMEPLAY_CAM_ROT","i32->v3",2)
    local fov=get("CAMERA::GET_GAMEPLAY_CAM_FOV","->f32")
    local native=vise.native.resolve("GRAPHICS::DRAW_LIGHT_WITH_RANGE")
    local validView=good(cx) and good(cy) and good(cz) and good(rx) and good(ry) and good(rz) and good(fov) and fov>15 and fov<108 and math.abs(rx)<1.65 and cz<Z+3.16 and cellof({x=cx,y=cy})
    local camera=validView and {x=cx,y=cy} or nil
    local function project(x,y)
        local dx,dy,dz=x-cx,y-cy,Z+3.184-cz
        local side=dx*math.cos(rz)+dy*math.sin(rz)
        local flat=-dx*math.sin(rz)+dy*math.cos(rz)
        local depth=flat*math.cos(rx)+dz*math.sin(rx)
        if depth<.28 then return nil end
        local up=dz*math.cos(rx)-flat*math.sin(rx)
        local scale=.5/(depth*math.tan(fov*math.pi/360))
        return {scale*(side*math.cos(ry)-up*math.sin(ry)),scale*(up*math.cos(ry)+side*math.sin(ry))}
    end
    for _,i in ipairs(lightSets[k]) do
        local a=MAP.lamps[i]
        local x,y=OX+a[1],OY+a[2]
        local d=(x-q.x)^2+(y-q.y)^2
        if native then
            local fade=clamp((d-94)/240,0,1)
            call("GRAPHICS::DRAW_LIGHT_WITH_RANGE","v3,i32,i32,i32,f32,f32->",x,y,Z+2.88,255,247,218,9.6-5.9*fade,5.25-2.65*fade)
            if d<95 then
                call("GRAPHICS::DRAW_LIGHT_WITH_RANGE","v3,i32,i32,i32,f32,f32->",x,y,Z+2.42,255,247,218,8.35,2.4*(1-d/95))
            end
        end
        if validView and d<676 and #fixtures<10 then
            local center=project(x,y)
            if center and math.abs(center[1])<1.26 and math.abs(center[2])<.74 and visible_between(camera,{x=x,y=y}) then
                local p1,p2,p3,p4=project(x-.77,y-.31),project(x+.77,y-.31),project(x+.77,y+.31),project(x-.77,y+.31)
                if p1 and p2 and p3 and p4 then fixtures[#fixtures+1]={p1,p2,p3,p4} end
            end
        end
    end
end
local function litPanels(u,w,h)
    if not u.draw_line then return end
    for _,p in ipairs(fixtures) do
        local a,b,c,e=p[1],p[2],p[3],p[4]
        local function len(v,z)return math.sqrt((v[1]-z[1])^2+(v[2]-z[2])^2)*h end
        if len(a,b)<len(a,e) then b,e=e,b end
        local width=math.max(len(a,e),len(b,c))
        local n=clamp(math.ceil(width/3),2,44)
        local function stripe(t,alpha,size)
            local x1,y1=w*.5+h*(a[1]+(e[1]-a[1])*t),h*(.5-a[2]-(e[2]-a[2])*t)
            local x2,y2=w*.5+h*(b[1]+(c[1]-b[1])*t),h*(.5-b[2]-(c[2]-b[2])*t)
            u.draw_line(x1,y1,x2,y2,1,.984,.825,alpha,size)
        end
        if width<6 then stripe(.5,.91,math.max(1,width*.72))
        else
            local lines=math.max(1,math.ceil(n*.23))
            for tube=0,2 do
                for j=1,lines do
                    stripe(.065+.317*tube+.236*(j-.5)/lines,.94,width*.236/lines+.38)
                end
            end
        end
    end
end
local warmed={}
local function warm(d)
    if not vise.native.available() or not vise.native.resolve("STREAMING::REQUEST_MODEL") then return end
    prewarm_wait=prewarm_wait-d
    if prewarm_wait>0 or prewarm_next>#required_models then return end
    local h=model(required_models[prewarm_next])
    prewarm_next=prewarm_next+1;prewarm_wait=.15
    if h and call("STREAMING::REQUEST_MODEL","u64->",h) then warmed[#warmed+1]=h end
end
local survey=0
local function survey_step()
    local x=OX+(survey%7)*24
    local y=OY+math.floor(survey/7)*24
    local id=get("SHAPETEST::START_EXPENSIVE_SYNCHRONOUS_SHAPE_TEST_LOS_PROBE","v3,v3,i32,h,i32->i32",x,y,Z+9,x,y,Z-6,17,p,7)
    if type(id)~="number" or id==0 then return false end
    local hit=buffer.create(16)
    local state=get("SHAPETEST::GET_SHAPE_TEST_RESULT","i32,buf,buf,buf,buf,b->u32",id,hit,buffer.create(32),buffer.create(32),buffer.create(32),false)
    return state==2 and buffer.readu8(hit,0)==0
end
local function transfer_input(q)
    travel.near=nil
    local down=vise.input.pad_is_down("SQUARE") or vise.input.is_down("G")
    local tap=down and not travel.pressed
    travel.pressed=down
    if clock<travel.cool then return false end
    for i,a in ipairs(travel.plates) do
        local dx,dy=q.x-OX-a[1],q.y-OY-a[2]
        if dx*dx+dy*dy<1.6^2 and dx*a[3]+dy*a[4]>.13 and cellof(q)==a[5] then
            local face=world(a[1]+a[3]*.49,a[2]+a[4]*.49)
            if visible_between(q,face) then travel.near=i;break end
        end
    end
    if not tap or not travel.near then return false end
    local choices={}
    for _,a in ipairs(travel.plates) do
        local b=point(a[5])
        if dxy(q,b)>55 and wall_clear(b.x,b.y) and (not monster or dxy(b,monster)>24) then
            choices[#choices+1]=a
        end
    end
    if #choices==0 or not freeze(true) then return false end
    local a=choices[math.random(1,#choices)]
    travel.to=point(a[5]);travel.to.z=Z+.80;travel.dest=a[5]
    travel.heading=math.atan2(a[3],-a[4])
    travel.src=q;travel.near=nil;page_hold=0;page_current=nil
    cam_off();settled_sid=nil;phase="transfer";elapsed=0
    log("SWITCH "..cellof(q).." -> "..travel.dest)
    return true
end
local function transfer_tick(d)
    local q=travel.to
    if phase=="transfer" then
        if elapsed>12 or not stream_update(d,q) then
            -- The original floor is kept during preparation.
            if is_ready(sector_id(travel.src)) then
                phase="play";elapsed=0;settled_sid=nil;travel.cool=clock+2;freeze(false)
                log("SWITCH_CANCEL");return
            end
            return_to_world("Sol non confirme");return
        end
        if elapsed>=.22 and is_ready(sector_id(q)) and wall_clear(q.x,q.y) then
            if not warp(p,q,travel.heading) then
                phase="play";elapsed=0;settled_sid=nil;freeze(false);return
            end
            phase="transfer_arrive";elapsed=0
        end
        return
    end
    local a=pos(p)
    if a and cellof(a)==travel.dest and dist(a,q)<.75 and elapsed>=.22 then
        call("ENTITY::SET_ENTITY_VELOCITY","h,v3->",p,0,0,0)
        if monster then monster.prev=nil;monster.saw=false end
        last_safe=a;last_sid=nil;settled_sid=nil;travel.cool=clock+2
        phase="play";elapsed=0;freeze(false);log("SWITCH_OK "..travel.dest)
    elseif elapsed>3 then
        if warp(p,travel.src,0) then
            last_safe=travel.src;phase="play";elapsed=0;settled_sid=nil;freeze(false)
        else return_to_world("Transfert interrompu") end
    end
end
local function tick(dt)
    local d=clamp(tonumber(dt) or 0,0,.25)
    clock=clock+d
    sky.keep()
    status_left=math.max(0,status_left-d);flash=math.max(0,flash-d)
    local both=vise.input.pad_is_down("L3") and vise.input.pad_is_down("R3")
    local fire=vise.input.just_pressed("F6")
    if both then hold=hold+d;if hold>=1.2 and not latched then latched=true;fire=true end
    else hold,latched=0,false end
    if fire then
        log("TOGGLE phase="..phase)
        if phase=="idle" then start()
        elseif phase=="return_failed" then phase="return";elapsed=0;return_retry=0
        else return_to_world("Desactive") end
    end
    if phase=="idle" then
        if layout.id==0 and clock>=(layout.retry_at or 0) then layout.ensure() end
        if layout.id~=0 then warm(d) end
        return
    end
    elapsed=elapsed+d
    if phase=="cleanup" then
        poll(d,true);sweep_removals(true)
        if #pending==0 and next(owned)==nil then
            phase="idle";p,origin,monster=nil,nil,nil;moved=false
            if layout.previous==layout.id then
                if vise.native.resolve("STREAMING::SET_MODEL_AS_NO_LONGER_NEEDED") then
                    for _,h in ipairs(warmed) do call("STREAMING::SET_MODEL_AS_NO_LONGER_NEEDED","u64->",h) end
                end
                warmed={};layout.id=0;layout.ensure()
            end
            stop_scene();log("CLEANUP_OK");notice(return_reason,5)
        end
        return
    end
    if phase=="return" or phase=="return_verify" or phase=="return_failed" then
        poll(d,true)
        if not (exists(p) and p==player() and origin) then
            if frozen then freeze(false) end;stop_scene();phase="cleanup";return
        end
        if phase=="return_failed" then return end
        call("STREAMING::REQUEST_COLLISION_AT_COORD","v3->",origin.x,origin.y,origin.z)
        if phase=="return" then
            if elapsed>1.3 then
                return_retry=return_retry+1
                if warp(p,origin,origin.heading) then phase="return_verify";elapsed=0
                elseif return_retry>=4 then phase="return_failed";notice("Retour non confirme. F6 pour reessayer. Ne sauvegarde pas.",60)
                else elapsed=0 end
            end
        else
            local a=pos(p)
            if elapsed>=1.1 and a and dist(a,origin)<2.5 then
                stop_scene()
                freeze(false);moved=false;phase="cleanup";elapsed=0;log("RETURN_OK")
            elseif elapsed>5 then
                if return_retry<4 then phase="return";elapsed=0 else phase="return_failed";notice("Retour non confirme. F6 pour reessayer. Ne sauvegarde pas.",60) end
            end
        end
        return
    end
    if not (exists(p) and p==player() and free()) then return_to_world("Mode libre interrompu");return end
    if phase=="calibrate" then
        if elapsed>12 then
            log("COLLIDER_CALIBRATION_TIMEOUT cycles="..calibration.cycle)
            return_to_world("Collisions non confirmees apres tentatives. Envoie vise.log.")
        elseif calibrate_step(d) then
            begin_entry()
        end
        return
    end
    if phase=="prepare" then
        local q=world(MAP.spawn[1],MAP.spawn[2],1.2)
        if elapsed>=.5 then
            moved=true
            if not warp(p,q,0) then return_to_world("Teleportation refusee");return end
            phase="arrive";elapsed=0
        end
        return
    end
    if phase=="arrive" then
        local a=pos(p);local q=world(MAP.spawn[1],MAP.spawn[2],1.2)
        if a and dist(a,q)<1.5 and elapsed>.45 then phase="survey";survey=0;elapsed=0
        elseif elapsed>6 then return_to_world("Position hors carte refusee. Envoie vise.log.") end
        return
    end
    if phase=="survey" then
        for i=1,2 do
            if not survey_step() then
                log("SITE_BLOCKED sample="..survey.." z="..Z)
                if Z>=220 then return_to_world("Emplacement non confirme.");return end
                Z=Z==36 and 92 or Z+64
                if not make_jobs() or not focus(world(MAP.spawn[1],MAP.spawn[2],1.2),118) then
                    return_to_world("Emplacement inaccessible.");return
                end
                phase="prepare";elapsed=0;return
            end
            survey=survey+1
            if survey>=49 then log("SITE_CHECK_OK z="..Z);phase="build";elapsed=0;return end
        end
        return
    end
    if phase=="build" then
        local a=pos(p);if not a or math.abs(a.z-Z)>4 or not cellof(a) then return_to_world("Position de construction instable");return end
        if elapsed>C.build_timeout or not poll(d,false) then return_to_world("Construction incomplete. Envoie vise.log.");return end
        while #pending<C.inflight and index<=#jobs do
            local j=jobs[index]
            if not submit(j) and j.kind~="wall_optional" then return_to_world("Creation native refusee. Envoie vise.log.");return end
            index=index+1
        end
        sweep_removals(false)
        if index>#jobs and #pending==0 then
            for i=1,#visual_jobs do
                if not exists(visual_handles[i]) then return_to_world("Architecture incomplete. Envoie vise.log.");return end
            end
            for _,c in ipairs(chunks) do c.visual="ready" end
            phase="verify";elapsed=0;rayindex=1;raytries=0
        end
        return
    end
    if phase=="verify" then
        local a=pos(p);if not a or math.abs(a.z-Z)>4 or not cellof(a) then return_to_world("Position de verification instable");return end
        if elapsed<.45 then return end
        for _=1,2 do
            local r=rays[rayindex]
            if not r then
                local q=world(MAP.spawn[1],MAP.spawn[2],.80)
                if not warp(p,q,0) then return_to_world("Entree refusee");return end
                for _,id in ipairs(entry_sectors) do chunks[id].floor="ready" end
                phase="settle";elapsed=0;log("COLLISION_CHECK_OK "..#rays);return
            end
            local hit,detail=ray_hit(r)
            if hit then
                rayindex=rayindex+1;raytries=0
                if rayindex==MAP.n*MAP.n*2+1 then log("FLOOR_ROOF_OK "..(rayindex-1)) end
            else
                raytries=raytries+1
                if raytries==1 then log("COLLISION_RETRY "..r.kind.." ray="..rayindex.." "..tostring(detail)) end
                if raytries>=30 then
                    log("COLLISION_FAILED "..r.kind.." ray="..rayindex.." at="..r.a.x..","..r.a.y..","..r.a.z.." "..tostring(detail))
                    return_to_world("Collision non confirmee. Envoie vise.log.")
                end
                break
            end
        end
        return
    end
    if phase=="settle" then
        local a=pos(p)
        if elapsed>=.4 and a and cellof(a)==MAP.spawn_cell and math.abs(a.z-Z)<2 then
            layout.previous=layout.id;stop_scene();last_safe=a;freeze(false);phase="play";elapsed=0;map_hide()
            notice("Trouve les douze pages.",5);log("ENTER | modular="..#visual_jobs.." | initial floors="..#entry_sectors)
        elseif elapsed>5 then return_to_world("Entree non confirmee") end
        return
    end
    if phase=="won" then if elapsed>=1.9 then return_to_world("12 / 12 pages - Sortie trouvee") end;return end
    if phase=="transfer" or phase=="transfer_arrive" then transfer_tick(d);return end
    if phase=="caught" then
        if monster and monster.ready then pose(monster,true) end
        if elapsed>=1.35 then recover_pages() end
        return
    end
    if phase=="reset" then
        if elapsed>45 then return_to_world("Redemarrage incomplet");return end
        local q=world(MAP.spawn[1],MAP.spawn[2],.80)
        if not stream_update(d,q) then return_to_world("Secteur de depart non confirme");return end
        if is_ready(spawn_sector) then
            if not warp(p,q,0) then return_to_world("Redemarrage refuse");return end
            last_safe=q;phase="settle";elapsed=0;settled_sid=nil
            log("RESET_OK")
        end
        return
    end
    if phase=="play" then
        local q=pos(p);local h=heading(p)
        if not q or not good(h) then return end
        if not move_seen and dxy(q,world(MAP.spawn[1],MAP.spawn[2],.80))>.25 then
            move_seen=true
            log(string.format("FIRST_MOVE %.2f,%.2f,%.2f sector=%s",q.x,q.y,q.z,tostring(sector_id(q))))
        end
        last_guard=math.max(0,last_guard-d)
        local safe=last_safe or world(MAP.spawn[1],MAP.spawn[2],.80)
        -- Vertical safety is independent of the virtual walls. Floor/roof
        -- still had to pass all native rays before play was released.
        if q.z<Z-.42 or q.z>Z+MAP.height-.04 or dxy(safe,q)>12 then
            warp(p,safe,h);call("ENTITY::SET_ENTITY_VELOCITY","h,v3->",p,0,0,0)
            if last_guard==0 then log("GUARD_RESTORE vertical_or_external");last_guard=2 end
            return
        end
        local x,y,bx,by=sweep_walls(safe,q)
        local xx,yy,stream_block=safe_stream_position(safe,{x=x,y=y})
        if stream_block then x,y,bx,by=xx,yy,true,true end
        if not cellof({x=x,y=y}) then x,y=safe.x,safe.y;bx,by=true,true end
        if bx or by or math.abs(x-q.x)>.001 or math.abs(y-q.y)>.001 then
            -- Correct only the component through the wall, keep native
            -- animation, heading, vertical motion and tangent movement.
            local vx,vy,vz=get("ENTITY::GET_ENTITY_VELOCITY","h,i32->v3",p,-1)
            if not call("ENTITY::SET_ENTITY_COORDS_NO_OFFSET","h,v3,b,b,b,f32->",p,x,y,q.z,true,true,false,0.0) then
                return_to_world("Correction de collision refusee.");return
            end
            if good(vx) and good(vy) and good(vz) then
                call("ENTITY::SET_ENTITY_VELOCITY","h,v3->",p,bx and 0 or vx,by and 0 or vy,vz)
            end
            q.x,q.y=x,y
            if last_guard==0 then log(string.format("%s sector=%s player=%.2f,%.2f",stream_block and "STREAM_GUARD_CONTACT" or "WALL_GUARD_CONTACT",tostring(sector_id(q)),q.x,q.y));last_guard=2 end
        end
        if wall_clear(q.x,q.y) and cellof(q) then
            last_safe={x=q.x,y=q.y,z=(q.z>Z-.2 and q.z<Z+2) and q.z or safe.z}
        end
        local v=get("ENTITY::GET_ENTITY_SPEED","h->f32",p)
        if good(v) and v>4.2 and v<7.3 then
            sprint_speed=math.max(sprint_speed,v)
        end
        if not render_health(d,q) then return_to_world("Enveloppe visuelle interrompue. Envoie vise.log.");return end
        camera_update(d,q,h);lights(q);ambient(d,q,h)
        update_pages(d,q)
        if phase~="play" then return end
        update_monster(d,q)
        if phase=="play" and transfer_input(q) then return end
        if phase=="play" and not stream_update(d,q) then return_to_world("Secteur non confirme. Envoie vise.log.");return end
    end
end
vise.on_tick(function(dt)
    local ok,err=pcall(tick,dt)
    if not ok then
        log("SCRIPT_ERROR "..tostring(err))
        if phase=="idle" then
            notice("Erreur Backrooms. Envoie vise.log.",8)
        else
            if phase=="return" or phase=="return_verify" or phase=="return_failed" then
                phase="return_failed";notice("Erreur retour : F6 pour reessayer.",60)
            else pcall(return_to_world,"Erreur du script. Envoie vise.log.") end
        end
    end
end)
if vise.ui and vise.ui.available() then
    vise.ui.on_hud(function()
        local u=vise.ui;local w,h=u.viewport_size();if w<=0 or h<=0 then return end
        if phase=="play" then
            local ok,err=pcall(litPanels,u,w,h)
            if not ok and not layout.light_error then layout.light_error=true;log("LAMP_HUD_ERROR "..tostring(err)) end
            u.draw_text(w*.047,h*.096,tostring(count).." / 12 pages",1,.94,.78,.95)
            if travel.near then u.draw_text(w*.383,h*.79,"CARRE / G   |   Voyage dans les Backrooms",1,.94,.75,1) end
            if page_current then
                u.draw_text(w*.40,h*.84,"Maintiens TRIANGLE / E pour prendre la page",1,.97,.84,1)
                if page_hold>0 then
                    u.draw_rect(w*.40,h*.875,w*.20,h*.007,0,0,0,.70,2)
                    u.draw_rect(w*.40,h*.875,w*.20*clamp(page_hold/.65,0,1),h*.007,1,.91,.68,1,2)
                end
            end
        elseif phase=="transfer" or phase=="transfer_arrive" then u.draw_rect(0,0,w,h,.014,.012,.008,1,0)
        elseif phase=="caught" then
            if elapsed>.42 then u.draw_rect(0,0,w,h,0,0,0,clamp((elapsed-.42)/.55,0,1),0) end
        elseif phase=="calibrate" or phase=="prepare" or phase=="arrive" or phase=="survey" or phase=="build" or phase=="verify" or phase=="settle" or phase=="reset" then
            u.draw_rect(0,0,w,h,.018,.018,.014,1,0)
            local progress=.035
            if phase=="prepare" then progress=.08
            elseif phase=="arrive" then progress=.12
            elseif phase=="survey" then progress=.16+.12*survey/49
            elseif phase=="build" then progress=.28+.52*(index-1)/math.max(1,#jobs)
            elseif phase=="verify" then progress=.8+.17*(rayindex-1)/math.max(1,#rays)
            elseif phase=="settle" then progress=1
            elseif phase=="reset" then progress=.75 end
            local x,y=w*.82,h*.9
            u.draw_text(x,y,"Chargement"..string.rep(".",1+math.floor(clock*3)%3),.92,.88,.68,.94)
            u.draw_rect(x,y+h*.03,w*.125,2,.21,.19,.14,1,0)
            u.draw_rect(x,y+h*.03,w*.125*clamp(progress,0,1),2,.95,.85,.58,1,0)
        elseif phase~="idle" and phase~="cleanup" then
            u.draw_rect(0,0,w,h,.022,.021,.015,1,0)
            u.draw_text(w*.34,h*.49,phase=="return_failed" and "Retour non confirme. F6 pour reessayer." or status,1,.94,.77,1)
        elseif status_left>0 then u.draw_text(w*.045,h*.06,status,1,.95,.8,1) end
    end)
end
vise.on_unload(function(reason)
    sky.restore()
    silence();restore_view()
    if reason~="shutdown" then
        release_calibration()
        if vise.native.resolve("STREAMING::SET_MODEL_AS_NO_LONGER_NEEDED") then
            for _,h in ipairs(warmed) do call("STREAMING::SET_MODEL_AS_NO_LONGER_NEEDED","u64->",h) end
        end
    end
    if reason~="shutdown" then
        if moved and origin and p==player() and exists(p) then
            call("STREAMING::REQUEST_COLLISION_AT_COORD","v3->",origin.x,origin.y,origin.z)
            warp(p,origin,origin.heading)
        end
        if frozen then freeze(false) end
        stop_scene()
        for _,r in ipairs(pending) do
            local s,h=get("VISE::_CREATE_RESULT","u32->i32,h",r.id)
            if s==2 and valid(h) then owned[h]={kind=r.job.kind} end
            release(r.id)
        end
        for h in pairs(owned) do pcall(remove,h) end
    end
    log("UNLOAD "..tostring(reason))
end)
log("LOADED | 7.0.3 | Native labyrinth / swept walls | F6 / L3+R3")

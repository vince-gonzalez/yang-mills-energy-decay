"""Build the joined proof. Run it inside a Lake project that has Mathlib v4.33.1:

    lake env python joint/build.py OUTPUT_DIR [JOBS]

It copies the package and joint/src to OUTPUT_DIR/src and compiles every module that the joined theorems need."""
import subprocess,re,os,sys,time,shutil,concurrent.futures as cf
H=os.path.dirname(os.path.abspath(__file__)); O=os.path.abspath(sys.argv[1]).replace('\\','/'); J=int(sys.argv[2]) if len(sys.argv)>2 else 3
R=O+'/src'; B=O+'/lib'; goal=['YMGap.Join','YMGap.Often','YMGap.Step','YMGap.Clay','YMGap.Small','YMGap.Blocks','YMGap.Level','YMGap.Patches','YMGap.Strong','YMGap.Slab','YMGap.Weight','YMGap.Rate','YMGap.Half','YMGap.HalfClay','YMGap.HalfIff','YMGap.Bridge','YMGap.Rows','YMGap.Maze','YMGap.Wall','YMGap.Exchange','YMGap.Twist','YMGap.Ladder','YMGap.Stairs','YMGap.Surface','YMGap.FullWidth','YMGap.Lasso','YMGap.Horizon','YMGap.Climb','YMGap.TrueScale','YMGap.SpeedLock','YMGap.Handoff','YMGap.ErosionClay','YMGap.Relay','YMGap.Tally','YMGap.Template','YMGap.Mould','YMGap.Counterweight','YMGap.Settling','YMGap.SquareUp','YMGap.TwoCubes','YMGap.Ledger','YMGap.Seam','YMGap.Ratchet','YMGap.Idle','YMGap.Weak','YMGap.OneGear','YMGap.Drift']; os.makedirs(B,exist_ok=True)
for a,b in ((H+'/../YMGap',R+'/YMGap'),(H+'/src',R)): shutil.copytree(a,b,dirs_exist_ok=True)
L='lean'; env=dict(os.environ,LEAN_PATH=os.environ['LEAN_PATH']+os.pathsep+B)
sp=lambda m:f"{R}/{m.replace('.','/')}.lean"; op=lambda m:f"{B}/{m.replace('.','/')}.olean"
dep={};st=list(goal)
while st:
    m=st.pop()
    if m in dep: continue
    dep[m]={x for x in re.findall(r'^(?:public )?import\s+(\S+)',open(sp(m),encoding='utf-8').read(),re.M) if os.path.exists(sp(x))}
    st+=dep[m]
def run(m):
    t=time.time(); os.makedirs(os.path.dirname(op(m)),exist_ok=True)
    o=[] if m.startswith(('YM.','YangMills.','YMGap.')) or '.' not in m else ['-DautoImplicit=false']
    r=subprocess.run([L,'-R',R,*o,'-o',op(m),sp(m)],env=env,stdout=open(f'{B}/{m}.txt','w',encoding='utf-8'),stderr=subprocess.STDOUT)
    if r.returncode and os.path.exists(op(m)): os.remove(op(m))
    return m,r.returncode,int(time.time()-t)
order=[]
def vis(m):
    if m in order: return
    for x in sorted(dep[m]): vis(x)
    order.append(m)
sys.setrecursionlimit(5000)
for m in goal: vis(m)
done=set()
for m in order:
    if os.path.exists(op(m)) and os.path.getmtime(op(m))>os.path.getmtime(sp(m)) and dep[m]<=done and all(os.path.getmtime(op(x))<=os.path.getmtime(op(m)) for x in dep[m]): done.add(m)
bad=set();fut={};print('total',len(dep),'have',len(done),flush=True)
with cf.ThreadPoolExecutor(J) as ex:
    while True:
        for m in order:
            if len(fut)>=J: break
            if m not in done|bad and m not in fut.values() and dep[m]<=done: fut[ex.submit(run,m)]=m
        if not fut: break
        for f in cf.wait(fut,timeout=20,return_when=cf.FIRST_COMPLETED)[0]:
            m,c,t=f.result();del fut[f];(bad if c else done).add(m);print(m,'exit',c,f'{t}s',len(done),flush=True)
print('built',len(done),'of',len(dep),'failed',sorted(bad),flush=True)
if not bad: [print(l,end='') for m in goal for l in open(f'{B}/{m}.txt',encoding='utf-8') if 'axioms' in l]
sys.exit(bool(bad))

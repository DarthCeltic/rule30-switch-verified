#!/usr/bin/env python3
"""Independent reproduction of every numerical claim in GENERALIZATION.json/MD (m4, d7)."""
import json, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bitplane_lib import run_sweep

def find_repo_root(start: Path) -> Path:
    for p in (start, *start.parents):
        if (p / "attachments/audit-and-formally-verify-ugn7/GENERALIZATION.json").exists():
            return p
    raise FileNotFoundError("project root containing attachments")

ROOT = find_repo_root(Path(__file__).resolve().parent)
J = ROOT/'attachments/audit-and-formally-verify-ugn7/GENERALIZATION.json'
D = json.load(open(J))

def bits_list(x):
    out=[]
    while x:
        lsb=x&-x; out.append(lsb.bit_length()-1); x^=lsb
    return out

def check(cond, msg):
    if not cond: raise AssertionError(msg)

def reproduce_word_results():
    for wr in D['word_results']:
        word=wr['word']; P=wr['period']; Q=wr['west_state_width']
        # one-block projection states / east extensions, radius P, trace of length P+1
        trace=wr['one_block_center_trace']
        check(len(trace)==P+1, ('trace len',word))
        west_ext={}
        for wm in range(1<<P):
            for em in range(1<<P):
                # simulate cone radius P for P steps, center index P
                row=[0]*(2*P+1)
                for k in range(1,P+1):
                    row[-k+P]=(wm>>(k-1))&1
                    row[k+P]=(em>>(k-1))&1
                ok=True
                for t in range(P+1):
                    if row[P]!=int(trace[t]): ok=False; break
                    if t<P:
                        row=[0]*(2*P+1)
                        # recompute from previous? need keep old
                # redo properly
        # efficient direct state saved
        west_ext={}
        for wm in range(1<<P):
            for em in range(1<<P):
                arr=[0]*(2*P+1)
                for k in range(1,P+1):
                    arr[-k+P]=(wm>>(k-1))&1
                    arr[k+P]=(em>>(k-1))&1
                ok=True
                for t in range(P+1):
                    if arr[P]!=int(trace[t]): ok=False; break
                    if t<P:
                        b=[0]*(2*P+1)
                        for i in range(1,2*P):
                            b[i]=arr[i-1] ^ (arr[i] | arr[i+1])
                        arr=b
                if ok:
                    s=''.join(str((wm>>(k-1))&1) for k in range(1,P+1))
                    e=''.join(str((em>>(k-1))&1) for k in range(1,P+1))
                    west_ext.setdefault(s,set()).add(e)
        check(set(west_ext)==set(wr['projection_states']), ('projection states',word))
        check({k:sorted(v) for k,v in west_ext.items()}=={k:sorted(v) for k,v in wr['east_extensions'].items()}, ('east ext',word))
        # black-phase states via forced-west evolution for P steps from each Q-bit west state
        c=[int(ch) for ch in word]
        black=[]
        for m in range(1<<Q):
            W=[(m>>(k-1))&1 for k in range(1,Q+1)]
            ok=True
            for t in range(P):
                ct=c[t]
                if ct==1 and W[0] != (1 ^ c[(t+1)%P]): ok=False; break
                n=len(W); new=[0]*(n+1)
                for i in range(1,n+2):
                    Wip1=W[i] if i<n else 0; Wi=W[i-1] if i-1<n else 0
                    Wim1=ct if i==1 else (W[i-2] if i-2<n else 0)
                    new[i-1]=Wip1^(Wi|Wim1)
                W=new
            if ok: black.append(''.join(str((m>>(k-1))&1) for k in range(1,Q+1)))
        check(set(black)==set(wr['black_phase_states']), ('black phase set',word,black,wr['black_phase_states']))
        check(wr['projection_equals_black_phase']==(set(black)==set(wr['projection_states'])), ('eq flag',word))
        # width sweeps R=1..24
        S=wr['projection_states']
        maxp=maxb=0
        for rec in wr['width_sweep']:
            R=rec['width']
            res=run_sweep(R,P,word,S,'projection',cap_blocks=48)
            resb=run_sweep(R,P,word,S,'black',cap_blocks=48)
            check(res['first_failure_block']==rec['projection']['block'], ('proj block',word,R))
            check(res['survivors_before']==rec['projection']['survivors_before'], ('proj count',word,R))
            check(res['witness']==rec['projection']['witness'], ('proj witness',word,R))
            check(resb['first_failure_block']==rec['black_only']['block'], ('black block',word,R))
            check(resb['failure_phase']==rec['black_only']['phase'], ('black phase',word,R))
            check(resb['survivors_before']==rec['black_survivors_before_failure'], ('black count',word,R))
            check(resb['survivor_mask']==res['survivor_mask'], ('survivor set equality',word,R))
            check(rec['same_survivor_set_before_failure'] is True, ('flag',word,R))
            check(rec['black_failure_phase']==rec['black_only']['phase'], ('fail phase',word,R))
            maxp=max(maxp,res['first_failure_block']); maxb=max(maxb,resb['first_failure_block'])
        check(maxp==wr['max_projection_failure_block_R1_to_R24'], ('max proj',word))
        check(maxb==wr['max_black_failure_block_R1_to_R24'], ('max black',word))
        check(wr['all_width_sweeps_equal_black_phase'] is True and wr['any_censored'] is False, ('flags',word))
        print('word_results',word,'PASS')

def cone_graph(R,T,trace,west_width,step=3):
    """Enumerate radius-R paired cones (center initial fixed to trace[0]) matching trace t=0..T,
    return (valid_count, states set, edge dict (s0,s3)->min assignment index)."""
    import numpy as np
    wm=np.arange(1<<R,dtype=np.uint32); em=np.arange(1<<R,dtype=np.uint32)
    arr=np.zeros((1<<R,1<<R,2*R+1),dtype=np.uint8)
    for k in range(1,R+1):
        arr[:,:,-k+R]=((wm>>(k-1))&1)[None,:].astype(np.uint8)
        arr[:,:,k+R]=((em>>(k-1))&1)[:,None].astype(np.uint8)
    ok=np.ones((1<<R,1<<R),dtype=bool); saved={}
    for t in range(T+1):
        ok &= (arr[:,:,R]==int(trace[t]))
        if t in (0,step): saved[t]=arr.copy()
        if t<T:
            b=np.zeros_like(arr); b[:,:,1:-1]=arr[:,:,:-2]^(arr[:,:,1:-1]|arr[:,:,2:]); arr=b
    ys,xs=np.nonzero(ok)
    states=set(); edges={}
    for y,x in zip(ys,xs):
        s0=''.join(str(saved[0][y,x,-k+R]) for k in range(1,west_width+1))
        s3=''.join(str(saved[step][y,x,-k+R]) for k in range(1,west_width+1))
        states.add(s0); states.add(s3)
        idx=int(y*(1<<R)+x)
        edges.setdefault((s0,s3),idx)
    return int(ok.sum()),states,edges

def reproduce_graphs():
    # S1
    s1=D['q001_s1_two_window_graph']
    count,states,edges=cone_graph(7,7,'00100100',4,step=3)
    check(count==s1['valid_paired_cones'],('s1 valid count',count,s1['valid_paired_cones']))
    check(states==set(D['cross_check']['s1_states']),('s1 states',states))
    exp={ (e[0],e[1]):e[2] for e in s1['all_edges'] }
    check(edges==exp,('s1 edges',edges,exp))
    # S2
    s2=D['q001_s2_graph']
    count,states,edges=cone_graph(10,10,'00100100100',7,step=3)
    check(count==s2['valid_paired_cones'],('s2 count',count))
    check(states==set(s2['s2_states']),('s2 states',states))
    exp={ (e[0],e[1]):e[2] for e in s2['all_edges'] }
    check(edges==exp,('s2 edges',edges,exp))
    # scalar witness edge
    w=s2['cycle_edge_scalar_checks'][0]
    wm,em=w['west_mask'],w['east_mask']; R=10
    row=[0]*(2*R+1)
    for k in range(1,R+1):
        row[-k+R]=(wm>>(k-1))&1; row[k+R]=(em>>(k-1))&1
    trace=''; states_t=[]
    for t in range(11):
        trace+=str(row[R])
        states_t.append(''.join(str(row[-k+R]) for k in range(1,8)))
        if t<10:
            b=[0]*(2*R+1)
            for i in range(1,2*R):
                b[i]=row[i-1] ^ (row[i] | row[i+1])
            row=b
    check(trace==w['center_trace'],('scalar trace',trace))
    check(states_t[0]==w['from'] and states_t[3]==w['to'],('scalar states',states_t[0],states_t[3]))
    check(w['scalar_replay'] is True,('scalar replay flag',))
    print('q001 S1/S2 graphs PASS (valid counts',D['q001_s1_two_window_graph']['valid_paired_cones'],s2['valid_paired_cones'],')')

def graph_summary(edges,states):
    # compute SCCs via simple reachability table over listed states
    V=sorted(states); idx={s:i for i,s in enumerate(V)}; n=len(V)
    adj=[[False]*n for _ in range(n)]
    for a,b in edges: adj[idx[a]][idx[b]]=True
    reach=[[adj[i][j] or i==j for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            if reach[i][k]:
                for j in range(n):
                    if reach[k][j]: reach[i][j]=True
    comps=[]; seen=set()
    for i in range(n):
        if i in seen: continue
        comp=[j for j in range(n) if reach[i][j] and reach[j][i]]
        seen.update(comp)
        comps.append(sorted(V[j] for j in comp))
    # cyclic if size>1 or self-loop
    cyclic=[c for c in comps if len(c)>1 or (c[0],c[0]) in edges]
    return len(V),len(edges),comps,cyclic

def reproduce_summaries():
    for key in ['q001_s1_two_window_graph','q001_s2_graph']:
        g=D[key]; edges=[(e[0],e[1]) for e in g['all_edges']]
        states=set(D['cross_check']['s1_states']) if key.endswith('s1_two_window_graph') else set(g['s2_states'])
        nv,ne,comps,cyclic=graph_summary(edges,states)
        summ=g['summary'] if 'summary' in g else g['graph_summary']
        check(summ['vertices']==nv and summ['edges']==ne,(key,'counts'))
        check(summ['scc_count']==len(comps),(key,'scc count',comps,summ))
        check(sorted([sorted(c) for c in cyclic], key=str)==sorted([sorted(c) for c in summ['cyclic_sccs']], key=str),(key,'cyclic sccs',cyclic,summ))
        check(sorted(summ['cyclic_scc_sizes'])==sorted(len(c) for c in cyclic),(key,'sizes'))
        print(key,'summary PASS; all SCCs:',comps)

def reproduce_sweeps_and_triangles():
    # S2 width sweep
    s2set=D['q001_s2_graph']['s2_states']
    maxfail=0
    for rec in D['q001_s2_width_sweep']['widths_1_to_24']:
        R=rec['width']; res=run_sweep(R,3,'001',s2set,'projection',cap_blocks=48,state_width=7)
        surv=bits_list(res['survivor_mask'])
        check(res['first_failure_block']==rec['first_failure_block'],('s2 sweep fail',R))
        check(surv==rec['survivors'],('s2 sweep survivors',R))
        check(len(surv)==rec['survivor_count_before_failure'],('s2 sweep count',R))
        maxfail=max(maxfail,res['first_failure_block'])
    check(maxfail==D['q001_s2_width_sweep']['max_first_failure_block'],'s2 maxfail')
    # S1 widths 16..24
    s1set=D['q001_s1_two_window_graph']['all_edges']
    s1states=sorted(set([e[0] for e in s1set]+[e[1] for e in s1set]))
    for rec in D['q001_extremal_triangles']['widths_16_to_24']:
        R=rec['width']; res=run_sweep(R,3,'001',s1states,'projection',cap_blocks=48,state_width=4)
        surv=bits_list(res['survivor_mask'])
        check(res['first_failure_block']==rec['first_failure_block'],('s1 fail',R))
        check(surv==rec['survivors'],('s1 survivors',R))
        check(max(surv)==rec['highest_mask'],('highest',R))
        check([''.join(str((m>>(k-1))&1) for k in range(1,R+1)) for m in surv]==rec['survivor_strings_W1_outward'],('strings',R))
        # trajectory of highest mask
        m=rec['highest_mask']; P=3; word='001'; c=[0,0,1]
        # rows of forced west evolution
        W=[(m>>(i-1))&1 for i in range(1,R+1)]
        rows=[]
        for t in range(3*rec['first_failure_block']+1):
            rows.append(W[:])
            ct=c[t%3]; n=len(W); new=[0]*(n+1)
            for i in range(1,n+2):
                Wip1=W[i] if i<n else 0; Wi=W[i-1] if i-1<n else 0
                Wim1=ct if i==1 else (W[i-2] if i-2<n else 0)
                new[i-1]=Wip1^(Wi|Wim1)
            W=new
        traj=[]
        for b in range(rec['first_failure_block']+1):
            Wt=rows[3*b]
            pref=''.join(str(Wt[k] if k<len(Wt) else 0) for k in range(7))
            traj.append({'block':b,'prefix':pref})
        check(traj==rec['highest_mask_prefix_trajectory'],('traj',R))
    # R24 triangles for four masks
    for ms,rows in D['q001_extremal_triangles']['width24_full_triangles_through_failure_start'].items():
        m=int(ms); R=24; c=[0,0,1]
        W=[(m>>(i-1))&1 for i in range(1,R+1)]
        for t in range(40):
            s=''.join(str(x) for x in W)
            check(s==rows[t]['W1_outward'] and rows[t]['t']==t,('triangle',ms,t))
            if t<39:
                ct=c[t%3]; n=len(W); new=[0]*(n+1)
                for i in range(1,n+2):
                    Wip1=W[i] if i<n else 0; Wi=W[i-1] if i-1<n else 0
                    Wim1=ct if i==1 else (W[i-2] if i-2<n else 0)
                    new[i-1]=Wip1^(Wi|Wim1)
                W=new
    print('S2 sweep, S1 16..24, R24 triangles PASS')


def check_md_tables():
    import re, hashlib
    mdpath=ROOT/'attachments/audit-and-formally-verify-ugn7/GENERALIZATION.md'
    md=mdpath.read_text()
    wr={w['word']:w for w in D['word_results']}
    rows=re.findall(r'^\|\s*(\d+)\s*\|\s*([^|]+)\|\s*([^|]+)\|\s*([^|]+)\|\s*([^|]+)\|$',md,re.M)
    check(len(rows)==24,('md word rows',len(rows)))
    for r,f01,s01,f011,s011 in rows:
        R=int(r); a=wr['01']['width_sweep'][R-1]; b=wr['011']['width_sweep'][R-1]
        exp=(str(a['projection']['block']),str(a['projection']['survivors_before']),
             str(b['projection']['block']),str(b['projection']['survivors_before']))
        got=(f01.strip().strip('`'),s01.strip(),f011.strip().strip('`'),s011.strip())
        check(exp==got,('md word table',R,exp,got))
    rows2=re.findall(r'^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*`([^`]*)`\s*\|$',md,re.M)
    check(len(rows2)==9,('md extremal rows',len(rows2)))
    for r,fb,masks in rows2:
        R=int(r); fb=int(fb)
        rec=[w for w in D['q001_extremal_triangles']['widths_16_to_24'] if w['width']==R][0]
        expms=', '.join(str(x) for x in rec['survivors'])
        check(fb==rec['first_failure_block'] and masks==expms,('md extremal',R))
    for path in [J, mdpath]:
        h=hashlib.sha256(path.read_bytes()).hexdigest()
        print('sha256',path.name,h)
    print('MD tables PASS (24 word rows + 9 extremal rows)')

if __name__=='__main__':
    t0=time.time()
    reproduce_word_results()
    reproduce_graphs()
    reproduce_summaries()
    reproduce_sweeps_and_triangles()
    check_md_tables()
    print('ALL ARTIFACT NUMERICS REPRODUCED in %.2fs'%(time.time()-t0))

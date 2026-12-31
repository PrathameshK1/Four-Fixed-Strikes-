"""Affine four-strike witness in mass units of 1/(6400 n).

This emitter is deliberately separate from literature/four_strikes.py.
The generated Lean tables need neither Python nor an optimization oracle.
"""
from collections import defaultdict
from fractions import Fraction as Q

G=(0,6,12,14,18,20,21,24,27)
QUOTED={'O':(18,), 'F':(6,14),'G':(14,18),'H':(6,18,21),'I':(14,18,21),'J':(18,21)}

def table(r,n,i,x,z,t):
    """x,z,t are the preceding, current and following masses at 0."""
    p=defaultdict(Q)
    for y in (12,14,20,21,27):
        p[y]=1280*n
    for y,a in {14:64,20:-64,21:-64,27:64}.items():
        p[y]+=a*i
    if r in 'GHIJ':
        p[21]-=448
        p[20]+=384
        p[27]+=64
    if r=='J':
        p[20]-=448
        p[14]+=64
        p[21]+=384
    excess=6400*n
    c={k:excess+sum(v*max(y-k,0) for y,v in p.items()) for k in G}
    d=6*z+3*x
    de=Q(0) if r in 'OF' else -d
    delta={0:0,6:6*z,12:2*d,14:6*(t if r=='J' else z),
           18:2*z if r in 'HI' else (-z if r=='J' else -x),
           20:Q(0) if r in 'HI' else (-(6*t+3*z)/2 if r=='J' else -d/2),
           21:de,24:de/2,27:0}
    c={k:c[k]+delta[k] for k in G}
    sl=[-6400*n]+[(c[v]-c[u])/(v-u) for u,v in zip(G,G[1:])]+[Q(0)]
    mu=defaultdict(Q)
    for h,y in enumerate(G):
        mass=sl[h+1]-sl[h]
        high=mass
        if r in 'GI' or r=='H' and y<20:
            high=Q(0)
        if r=='H' and y==20:
            high=p[20]/2-3*d/2
        if y==27 and r=='G':
            high=p[27]/2+d/12
        if y==27 and r=='H':
            high=Q(0)
        if y==27 and r in 'FJ':
            high=mass-p[27]/2-(z if r=='F' else -d/6)
        mu[y,y]+=high
        mu[y,max(0,y-6)]+=mass-high
    return mu,c,{k:excess+sum(w*max(0,s-k) for (y,s),w in mu.items()) for k in QUOTED[r]}

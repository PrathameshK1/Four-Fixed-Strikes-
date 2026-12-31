"""Independent floating-point diagnostic for the bounded calibration example.

Read exact text produced by the Lean CSV exporter. Build one variable per
date, shadow node and endpoint/kink of the legal settlement strip. Re-solve
after *simultaneously* deleting zero atoms. This numerical diagnostic is
not used by any theorem or certificate checker.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[name] = '1'

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
if __package__:
    from . import quote_table as table
else:
    import quote_table as table


def system(data,H):
    strikes = {6,14,18,21}
    nodes = sorted({0,6,H} | strikes | {k+6 for k in strikes})
    atoms = []
    for y in nodes:
        lo = max(0,y-6)
        atoms.extend((y,s) for s in sorted({lo,y} | {k for k in strikes if lo<k<y}))
    d,t = len(atoms),len(data)
    # u is a probability vector on every date. The final variable is the
    # common mean. Only old shadow nodes plus the new upper node are used.
    width = d*t+1
    rows, rhs, eq, values = [],[],[],[]
    def vec(i,w):
        v = np.zeros(width)
        v[d*i:d*(i+1)] = w
        return v
    def add(v,b):
        rows.append(v)
        rhs.append(float(b))
    def call(k,side):
        return [float(max(0,a[side]-k)) for a in atoms]
    for i,book in enumerate(data):
        eq.append(vec(i,1))
        values.append(1)
        mean = vec(i,call(0,0))
        mean[-1]=-1
        eq.append(mean)
        values.append(0)
        for k,l,h in book:
            x = vec(i,call(k,1))
            add(x,h)
            add(-x,-l)
        if i:
            for k in nodes[1:-1]:
                w = call(k,0)
                add(vec(i-1,w)-vec(i,w),0)
    return (dict(A_ub=csr_matrix(np.array(rows)),b_ub=rhs,A_eq=csr_matrix(np.array(eq)),b_eq=values),
            [(0.,1.)]*(width-1)+[(19.55,19.8)],
            [i*d+atoms.index((0,0)) for i in range(t)],
            [[i*d+j for j,(y,s) in enumerate(atoms) if y==6] for i in range(t)])


def rounds(data,H,max_rounds=None):
    args,bounds,zeros,lows = system(data,H)
    seen = set()
    history = []
    solves = 0
    for r in range(len(data)+1):
        if max_rounds is not None and max_rounds<r:
            raise ValueError('round budget')
        candidates = set(range(len(data))) - seen
        while True:
            goal = np.zeros(len(bounds))
            for i in candidates:
                goal[lows[i]]=-1.
            result = linprog(goal, bounds=bounds,method='highs-ds',
                             options={'primal_feasibility_tolerance':1e-9,
                                      'dual_feasibility_tolerance':1e-9},**args)
            solves += 1
            if result.status==2:
                return r,history,solves
            if not result.success:
                raise ArithmeticError(str(result.message))
            if not candidates or -result.fun < 2e-9:
                break
            # A positive atom in any one feasible assignment suffices to
            # exclude that date from this round's simultaneous deletion.
            live = {i for i in candidates if result.x[lows[i]].sum() > 2e-9}
            if not live:
                raise ArithmeticError('near-zero objective')
            candidates -= live
        if not candidates:
            return None,history,solves
        history.append([i+1 for i in sorted(candidates)])
        for i in candidates:
            bounds[zeros[i]]=(0.,0.)
        seen |= candidates
    raise RuntimeError('nontermination')


def evaluate(exe,n,drop=False):
    text = (exe/f'rounds-{n}.csv').read_text(encoding='ascii') if exe.is_dir() else table.run(exe,n)
    data = table.read_table(n,text)
    threshold = 32 - Q(5,20*n+1)
    outcomes = []
    for cap,want in [(threshold-Q(1,20),0),(threshold,n-1),
                      (threshold+Q(1,20),n),(Q(32),n),(Q(47),n)]:
        observed,deleted,calls = rounds(data,cap)
        table.require(observed==want,(n,cap,observed,want))
        outcomes.append(dict(cap=str(cap),empty=observed,deleted=deleted,lp=calls))
    ans = dict(n=n,tests=outcomes)
    if drop:
        dead = []
        for d,date in enumerate(data):
            for i,(k,_,_) in enumerate(date):
                panel=data.copy()
                panel[d]=date[:i]+date[i+1:]
                depth,_,_=rounds(panel,32)
                if depth is not None:
                    dead.append([d+1,k+3,depth])
        ans['still_empty_after_dropping']=dead
    return ans


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('n',nargs='*',type=int,default=[2,3,4,6])
    ap.add_argument('--exe',type=Path,default=table.EXE,help='quotes binary or folder of rounds-N.csv files')
    ap.add_argument('--drop',action='store_true',help='also remove each call in turn at cap 32')
    ap.add_argument('--out',type=Path)
    a=ap.parse_args()
    out=[]
    for n in a.n:
        row=evaluate(a.exe,n,a.drop)
        print(n,[v['empty'] for v in row['tests']],row.get('still_empty_after_dropping',''),flush=True)
        out.append(row)
    if a.out:
        with a.out.open('x',encoding='ascii') as f:
            json.dump(out,f,indent=2)
            f.write('\n')

"""Independently evaluate the rational premiums printed in Section 6.2.

This test runs the Lean exporter, checks decimal-free text serialization
and reads its sample file. No data, LP library, or network is required.
"""
import argparse
import csv
from fractions import Fraction as Q
import io
from math import lcm
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT/'.lake'/'build'/'bin'/('quotes.exe' if sys.platform == 'win32' else 'quotes')
HEADER = ['date','asset','strike','bid_ticks','ask_ticks','ticks_per_unit']


def require(x, msg):
    if not x:
        raise ValueError(msg)


def formulas(n):
    u, w = Q(1,100*n), Q(1,6400*n)
    yield {18:Q(19,5)}, {}
    for i in range(1,n):
        h = i-1
        yield {6:Q(66,5)-3*h*u}, {14:Q(28,5)-3*h*u}
        yield {18:Q(11,5)+6*i*u}, {14:Q(16,5)+(9*h+3)*u}
        yield {18:Q(12,5)-(h+12)*u}, {6:Q(48,5)-(9*h+24)*u,21:1}
        yield {}, {14:Q(13,5)+6*h*u}
        if i+1<n:
            yield {18:Q(16,5)+i*u}, {21:Q(8,5)+3*i*u}
    yield {6:(634304*n+576)*w/7}, {21:(10432*n-192)*w}


def read_table(n,text,compact=False):
    rows = csv.reader(io.StringIO(text))
    require(next(rows)==HEADER,'CSV headings')
    d = (100*n if n%7==2 else 700*n) if compact else 44800*n
    t,asset,k,b,a,unit = next(rows)
    require((t,asset,k,int(unit),Q(int(b),d),Q(int(a),d)) ==
            ('0','stock','',d,Q(99,5)-Q(1,4),Q(99,5)), 'stock')
    data = list(formulas(n))
    require(len(data)==5*n-4, 'maturity count')
    by_date = [[] for _ in data]
    expected = [(j,k,(bid[k] if k in bid else ask[k]-Q(1,4)))
                for j,(bid,ask) in enumerate(data,1) for k in sorted(bid.keys() | ask.keys())]
    require(len(expected)==10*n-9, 'contract count')
    for row,(j,k,bid) in zip(rows,expected,strict=True):
        t,asset,strike,b,a,unit = row
        require((int(t),asset,int(strike),int(unit))==(j,'call',k+3,d), 'contract')
        lo,hi = Q(int(b),d),Q(int(a),d)
        require(lo == bid > 0 and hi-lo == Q(1,4), 'price')
        by_date[j-1].append((k,lo,hi))
    require({i[1]+3 for i in expected}=={9,17,21,24}, 'strike set')
    return by_date


def run(exe,n,compact=False):
    args = [str(exe.resolve()),str(n)]+(['--coarsest'] if compact else [])
    return subprocess.run(args,check=True,stdout=subprocess.PIPE,
                          text=True,encoding='ascii').stdout


def main(exe):
    for bad in ('0','1','-1','3.0','invalid'):
        r = subprocess.run([str(exe.resolve()),bad],capture_output=True)
        require(r.returncode==2 and not r.stdout, 'bad n must be rejected')
    for n in (2,3,4,5,6,7,8,9,13,37,100,101):
        text = run(exe,n)
        rows = read_table(n,text)
        compact = run(exe,n,True)
        require(rows==read_table(n,compact,True), 'lower resolution moved a price')
        minimum = lcm(20,*(v.denominator for row in rows for _,b,a in row for v in (b,a)))
        denom = int(compact.splitlines()[1].split(',')[-1])
        require(denom==minimum, 'not the least integer tick count')
        if n == 3:
            require(text==(ROOT/'examples'/'three_rounds.csv').read_text(encoding='ascii'),
                    'sample file mismatch')
        print(f'n={n:3}  {len(rows):4} dates  {sum(map(len,rows)):4} exact price pairs, least units {minimum}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe',type=Path,default=EXE)
    main(parser.parse_args().exe)

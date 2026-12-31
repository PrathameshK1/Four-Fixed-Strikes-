"""Rational validation of the four-strike family in the earlier five-dates-per-block construction.

Run with Python 3.8+ and assertions enabled. No solver or third-party dependencies.
For each size check the strip inequalities and tight reference relations in
the fatal certificate, then test every round's survival witness separately.
"""
import argparse
from fractions import Fraction as Q
from typing import NamedTuple

D = 6
A, B, C, E = STRIKES = (6, 14, 18, 21)
U, V, W, R = (k+D for k in STRIKES)
GRID = tuple(sorted({0, D} | {v for k in STRIKES for v in (k, k+D)}))
assert GRID == (0, 6, 12, 14, 18, 20, 21, 24, 27)
M, WIDTH, EXCESS = Q(99, 5), Q(1, 4), Q(1)
VARIANTS = ('10n', '10n+1', '11n')


class Date(NamedTuple):
    role: str
    i: int
    p: dict
    x: dict
    price: dict
    quotes: dict


def lower(y):
    return max(0, y-D)


def call(s, k):
    return max(s-k, 0)


def curve(p):
    return {k: EXCESS + sum(a*call(y, k) for y, a in p.items()) for k in GRID}


def recover(x):
    m = [-1] + [(x[y]-x[k]) / (y-k) for k, y in zip(GRID, GRID[1:])] + [0]
    return {y: m[i+1]-m[i] for i, y in enumerate(GRID)}


def finite_lift(q, p, price):
    """Check the zero-excess version on the extra fixed grid node 47."""
    y = R+20
    a = Q(1, 20)
    s = max((R, lower(R)), key=lambda k: q[R, k])
    joint = q.copy()
    joint[R, s] -= a
    joint[y, s+20] = a
    assert sum(joint.values()) == 1 and min(joint.values()) >= 0
    assert lower(y) <= s+20 <= y
    shadow = {v: sum(w for (u, _), w in joint.items() if v == u) for v in (*GRID, y)}
    assert shadow[y] > 0 and shadow[A] == p[A] and shadow[0] == p[0]
    assert {k: sum(w*call(v, k) for v, w in shadow.items()) for k in GRID} == curve(p)
    assert sum(w*call(v, y) for v, w in shadow.items()) == 0
    assert {k: sum(w*call(x, k) for (_, x), w in joint.items()) for k in STRIKES} == price


def settle(role, p, base, z, Z, variant):
    """Return prices from the two strip endpoints. Check all joint masses."""
    q = {}
    for y, a in p.items():
        high = a
        if role in ('G', 'I') or (role == 'H' and y < V):
            high = Q(0)
        if role == 'H' and y == V:
            high = base[V]/2 - 3*Z/2
        if y == R and role == 'G':
            high = base[R]/2 + Z/12
        if y == R and role in ('F', 'H', 'J'):
            high = a - base[R]/2 - (z if role == 'F' else -Z/6)
        if y == R and role == 'H' and variant == '10n':
            high = Q(0)
        assert 0 <= high <= a, (role, p, base, z, Z, high)
        q[y, y] = high
        q[y, lower(y)] = q.get((y, lower(y)), 0) + (a-high)
    assert all(0 <= a <= 1 and lower(y) <= s <= y for (y, s), a in q.items())
    assert all(sum(a for (v, _), a in q.items() if v == y) == p[y] for y in GRID)
    price = {k: EXCESS + sum(a*call(s, k) for (_, s), a in q.items()) for k in STRIKES}
    finite_lift(q, p, price)
    return price


def quoted_sides(n, role, i, variant):
    """Closed-form quotes in integer ticks, independent of the reference laws."""
    h = i-1
    loss = 3840*n+192*(h+1) if variant == '10n' else 0
    quotes = {
        'O': ({C: 24320*n}, {}),
        'F': ({A: 84480*n-192*h}, {B: 35840*n-192*h}),
        'G': ({C: 14080*n+384*(h+1)}, {B: 20480*n+576*h+192}),
        'H': ({C: 19200*n+128*h-576-loss},
              {A: 65280*n-384*h-1344-loss, E: 10240*n+192*(h+1)-loss}),
        'I': ({}, {B: 16640*n+384*h}),
        'J': ({C: 20480*n+64*(h+1)}, {E: 10240*n+192*(h+1)}),
    }
    if variant == '11n' or (variant == '10n+1' and i == n):
        quotes['I'][1][E] = 6400*n
    if i == n:
        quotes['I'][1][C] = 10432*n-1
    bids, asks = quotes[role]
    tick = Q(1, 6400*n)
    intervals = {k: (v*tick, v*tick+WIDTH) for k, v in bids.items()}
    intervals.update({k: (v*tick-WIDTH, v*tick) for k, v in asks.items()})
    return intervals


def dates(n, variant='10n'):
    """The final ask is below the reference, so the reference is not a witness."""
    assert n >= 1 and variant in VARIANTS
    u = Q(1, 100*n)
    w = u/64
    p = {y: Q(int(y in (U, B, V, E, R)), 5) for y in GRID}

    def date(role, i, bids=(), asks=()):
        x = curve(p)
        assert x[0] == M and x[R] == EXCESS and min(p.values()) >= 0
        assert sum(p.values()) == 1 and recover(x) == p
        price = settle(role, p, p, Q(0), Q(0), variant)
        quotes = {k: (price[k], price[k]+WIDTH) for k in bids}
        for k in asks:
            a = price[k] - (w if role == 'I' and k == C else 0)
            quotes[k] = (a-WIDTH, a)
        assert all(0 < b and a-b == WIDTH for b, a in quotes.values())
        assert all((v*6400*n).denominator == 1 for q in quotes.values() for v in q)
        assert quotes == quoted_sides(n, role, i, variant)
        return Date(role, i, p.copy(), x, price, quotes)

    yield date('O', 1, (C,))
    for i in range(1, n+1):
        yield date('F', i, (A,), (B,))
        p[E] -= 7*u
        p[V] += 6*u
        p[R] += u
        yield date('G', i, (C,), (B,))
        yield date('H', i, (C,), (A, E))
        asks = [B] + ([C] if i == n else [])
        if variant == '11n' or (variant == '10n+1' and i == n):
            asks.append(E)
        yield date('I', i, (), asks)
        if i < n:
            p[V] -= 7*u
            p[B] += u
            p[E] += 6*u
            yield date('J', i, (C,), (E,))


def certificate(n, ds, variant='10n'):
    count = {'10n': 10*n, '10n+1': 10*n+1, '11n': 11*n}[variant]
    assert len(ds) == 5*n and sum(len(t.quotes) for t in ds) == count
    assert {k for t in ds for k in t.quotes} == set(STRIKES)
    assert M-WIDTH > 0 and WIDTH <= Q(D, 2)
    for left, right in zip(ds, ds[1:]):
        assert all(left.x[k] <= right.x[k] for k in GRID)
    for y in (*GRID, R+20):
        for s in {lower(y), y} | {k for k in STRIKES if lower(y) < k < y}:
            assert call(s, C) <= call(y, C)
            assert call(s, A)-call(s, B) <= call(y, A)-call(y, B)
            assert call(s, B)-call(s, C) >= call(y, V)-call(y, W)
            assert (call(s, A)-3*call(s, C)+2*call(s, E)
                    >= call(y, U)-3*call(y, V)+2*call(y, E))
            for k in (B, C, E):
                assert call(s, k) >= call(y, k+D)
            assert call(s, C)-call(s, E) <= call(y, C)-call(y, E)

    prev = ds[0]
    assert prev.quotes[C][0] == prev.x[C]
    for i in range(n):
        F, G, H, I = ds[5*i+1:5*i+5]
        assert prev.x[C] == F.x[C]
        assert F.quotes[A][0]-F.quotes[B][1] == F.x[A]-F.x[B]
        assert 2*F.x[A] == M+F.x[U]
        assert 3*F.x[C] == F.x[B]+2*F.x[V]
        assert F.x[V] == G.x[V] and G.x[E] == H.x[E]
        assert G.quotes[B][1]-G.quotes[C][0] == G.x[V]-G.x[W]
        assert 2*G.x[W] == G.x[E]+G.x[R]
        assert F.x[U] == H.x[U] == M-U
        assert (H.quotes[A][1]-3*H.quotes[C][0]+2*H.quotes[E][1]
                == H.x[U]-3*H.x[V]+2*H.x[E])
        assert H.x[V] == I.x[V] == I.quotes[B][1]
        cap = {'10n': H, '10n+1': ds[-1], '11n': I}[variant]
        assert G.x[R] == cap.x[R] == cap.quotes[E][1]
        if i+1 < n:
            J = ds[5*i+5]
            assert J.x[E] == H.x[E]
            assert J.quotes[C][0]-J.quotes[E][1] == J.x[C]-J.x[E]
            prev = J
        else:
            assert I.x[W] == G.x[W] == I.quotes[C][1]+Q(1, 6400*n)


def witness(n, j, ds, variant='10n'):
    w = Q(1, 6400*n)

    def state(i):
        z = w if i >= j else Q(0)
        ell = w if i > j else Q(0)
        return z, ell, 6*z+3*ell

    prev = {}
    for t in ds:
        z, ell, Z = state(t.i)
        nxt, elln, Zn = state(t.i+1)
        J = t.role == 'J'
        HI = t.role in ('H', 'I')
        vE = Q(0) if t.role in ('O', 'F') else -Z
        d = {0: Q(0), A: 6*z, U: 2*Z, R: Q(0), E: vE, W: vE/2,
             B: 6*(nxt if J else z), C: 2*z if HI else -elln if J else -ell,
             V: Q(0) if HI else -Zn/2 if J else -Z/2}
        x = {k: t.x[k]+d[k] for k in GRID}
        p = recover(x)
        assert x[0] == M and x[R] == EXCESS and min(p.values()) >= 0
        assert sum(p.values()) == 1 and curve(p) == x
        assert p[0] == z and p[A] == ell and p[C] == p[W] == 0 and p[R] > 0
        assert all(x[k] >= prev[k] for k in prev), (j, t, prev, x)
        prev = x
        price = settle(t.role, p, t.p, z, Z, variant)
        for k, (b, a) in t.quotes.items():
            assert b <= price[k] <= a, (j, t, k, price[k], b, a)
            expected = (Z-elln if J and k == C else
                        -Z/2 if t.role == 'I' and k == C else Q(0))
            assert price[k]-t.price[k] == expected
        if t.i < j:
            assert p[0] == 0
        if t.i > j:
            assert p[A] > 0
    assert p[0] < 1


def main():
    if not __debug__:
        raise SystemExit('Assertions required. Do not pass -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sizes', nargs='*', type=int, default=[1, 2, 3, 7, 16])
    parser.add_argument('--variant', choices=VARIANTS)
    args = parser.parse_args()
    for variant in ([args.variant] if args.variant else VARIANTS):
        for n in args.sizes:
            ds = list(dates(n, variant))
            certificate(n, ds, variant)
            for j in range(1, n+1):
                witness(n, j, ds, variant)
            print(f'{variant:5} n={n}  dates={len(ds)}  calls={sum(len(t.quotes) for t in ds)}'
                  f'  rational survival witnesses={n}  finite lifts and fatal certificate OK')


if __name__ == '__main__':
    main()

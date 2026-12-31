"""Integer check for the sharp three-strike depth-two example.

All prices and probabilities in the input tables are in units of 1/720.
Only the Python standard library is used.
"""
from collections import defaultdict

A, B, C, D = 3, 6, 10, 6
U, V, W = A+D, B+D, C+D
G = (0, A, B, U, C, V, W)
Q = 720
M = 8400
WIDTH = 180
# The key gives the side of each quote attained by the reference.
QUOTES = {
    'O': ({B: 2880}, {A: 4080}),
    'F': ({A: 5520}, {C: 720}),
    'I': ({}, {A: 1920}),
    'K': ({B: 3432}, {C: 720}),
    'L': ({}, {A: 2028}),
}

# Shadow weights at y=0,3,9,10,16. The last entry gives the upper weight
# at 10 for O or the lower weight at 16 for F,K.
BASE = {
    'O': (0, 0, 240, 240, 240, 120),
    'F': (0, 0, 240, 240, 240, 120),
    'I': (0, 0, 240, 240, 240, None),
    'K': (12, 0, 120, 348, 240, 120),
    'L': (12, 0, 120, 348, 240, None),
}
LOW = {
    'O': (0, 0, 258, 228, 234, 135),
    'F': (6, 0, 198, 282, 234, 114),
    'I': (6, 0, 198, 282, 234, None),
    'K': (16, 3, 77, 390, 234, 114),
    'L': (16, 3, 77, 390, 234, None),
}


def call(y, k):
    return max(0, y-k)


def lower(y):
    return max(0, y-D)


def joint(t, weights):
    p = dict(zip((0, A, U, C, W), weights[:5]))
    q = defaultdict(int)
    for y, a in p.items():
        high = a
        if t in ('I', 'L') or (t == 'O' and y < C):
            high = 0
        if t == 'O' and y == C:
            high = weights[-1]
        if t in ('F', 'K') and y == W:
            high = a-weights[-1]
        q[y, y] += high
        q[y, lower(y)] += a-high
    assert all(y in G and lower(y) <= s <= y and a >= 0 for (y, s), a in q.items())
    assert sum(q.values()) == Q
    return q


def witness(table, m):
    X = {}
    for t, weights in table.items():
        q = joint(t, weights)
        x = {k: sum(a*call(y, k) for (y, _), a in q.items()) for k in G}
        assert M-WIDTH <= x[0] == m <= M
        if X:
            old = X[next(reversed(X))]
            assert all(old[k] <= x[k] for k in G)
        X[t] = x
        bid, ask = QUOTES[t]
        for k in set(bid) | set(ask):
            price = sum(a*call(s, k) for (_, s), a in q.items())
            b = bid[k] if k in bid else ask[k]-WIDTH
            assert 0 < b <= price <= b+WIDTH
            change = 15 if table is LOW and t == 'K' and k == B else 0
            assert price == (bid[k] if k in bid else ask[k])+change
        assert weights[4] > 0
        if table is LOW and t in ('K', 'L'):
            assert weights[1] > 0
        if table is BASE and t in ('O', 'F', 'I'):
            assert weights[0] == 0
    return X


def certificate(X):
    for y in G:
        for s in {lower(y), y} | {k for k in (A, B, C) if lower(y) <= k <= y}:
            assert 2*call(s, A)-3*call(s, B) >= 2*call(y, U)-3*call(y, C)
            for k in A, B:
                assert call(s, k)-call(s, C) <= call(y, k)-call(y, C)
            assert call(s, A) >= call(y, U)
    O, F, I, K, L = X.values()
    assert O[U] == M-Q*U
    assert 2*O[U]-3*O[C] == 2*QUOTES['O'][1][A]-3*QUOTES['O'][0][B]
    assert O[C] == F[C] == K[C]
    assert F[A]-F[C] == QUOTES['F'][0][A]-QUOTES['F'][1][C]
    assert 3*F[A] == 2*M+F[U]
    assert F[U] == I[U] == QUOTES['I'][1][A]
    assert K[B]-K[C] == QUOTES['K'][0][B]-QUOTES['K'][1][C]
    assert 3*K[B] == M+2*K[U]
    assert K[U] == L[U] == QUOTES['L'][1][A]
    assert K[U]-M+Q*U == 9*12


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions required. Do not pass -O.')
    certificate(witness(BASE, M))
    witness(LOW, M-54)
    print('3 strikes, 5 dates, 8 calls. Both exact witnesses and both deletion certificates OK.')

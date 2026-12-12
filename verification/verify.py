#!/usr/bin/env python3
"""Independent small tests; no external packages. All vertex sets are bit masks."""
from itertools import combinations
import json

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def adjacency(n, edges):
    N = {1 << i: 0 for i in range(n)}
    for u,v in edges:
        assert u != v
        N[1 << u] |= 1 << v
        N[1 << v] |= 1 << u
    return N

def component(N, W):
    seen = 0
    while W & ~seen:
        todo = (W & ~seen) & -(W & ~seen)
        united = 0
        while todo:
            b = todo & -todo
            united |= b
            todo = (todo | (N[b] & W)) & ~united
        yield united
        seen |= united

def clq(N, W):
    return all(not (W & ~(N[v] | v)) for v in bits(W))

def hole(N, W):
    # A finite simple graph is a chordless cycle iff connected and 2-regular.
    return (W.bit_count() >= 4 and
            all((N[v]&W).bit_count() == 2 for v in bits(W)) and
            next(component(N,W)) == W)

def direct(N):
    # Independent chordality oracle: mark each cycle and all its supersets,
    # then minimize the number of single-vertex erasures to an unmarked set.
    m = 1 << len(N)
    holes = [W for W in range(m) if hole(N,W)]
    bad = bytearray(m)
    for H in holes:
        rest = (m-1)^H
        sub = rest
        while True:
            bad[H|sub] = 1
            if not sub: break
            sub = (sub-1)&rest
    cost = [0]*m
    for W in range(1,m):
        if bad[W]:
            cost[W] = 1 + min(cost[W^v] for v in bits(W))
    return set(holes),cost

def check_peel(n):
    all_edges = list(combinations(range(n), 2))
    count = splits = 0
    for F in range(1<<len(all_edges)):
        N = adjacency(n, [e for i,e in enumerate(all_edges) if F >> i & 1])
        _,cost = direct(N)
        W = (1<<n)-1
        for v in bits(W):
            if clq(N,N[v]):
                assert cost[W] == cost[W^v]
                count += 1
        components = list(component(N,W))
        if len(components) > 1:
            assert cost[W] == sum(cost[w] for w in components)
            splits += 1
    return 1<<len(all_edges), count, splits

def check_gadgets(n):
    edges = list(combinations(range(n),2))
    induced = atoms = noncomplete = actual_holes = 0
    for F in range(1<<len(edges)):
        active = [e for i,e in enumerate(edges) if F>>i & 1]
        G = list(edges)
        paths = {}
        for i,(u,v) in enumerate(active):
            a,b = n+2*i,n+2*i+1
            G.extend([(u,a),(a,b),(b,v)])
            paths[(1<<u)|(1<<v)] = (1<<u)|(1<<v)|(1<<a)|(1<<b)
        N = adjacency(n+2*len(active),G)
        holes,cost = direct(N)
        assert holes == set(paths.values())
        actual_holes += len(holes)
        if n and all(any(v in e for e in active) for v in range(n)):
            assert next(component(N,len(cost)-1)) == len(cost)-1
            assert all(not clq(N,N[x]) for x in N)
        cliques = sorted((W for W in range(1,len(cost)) if clq(N,W)),key=int.bit_count)
        core_covers = sorted(range(1<<n), key=int.bit_count)
        for W in range(len(cost)):
            induced += 1
            intact = [e for e,h in paths.items() if h & W == h]
            opt = next(c.bit_count() for c in core_covers if all(c & e for e in intact))
            assert opt == cost[W], (n,F,W,cost[W],opt)
            if not W or next(component(N,W)) != W: continue
            # Actual clique separator definition, not the predicted endpoint cut.
            if any(K & W == K and W != K and next(component(N,W^K)) != W^K
                   for K in cliques): continue
            atoms += 1
            if not clq(N,W):
                noncomplete += 1
                assert W in holes and W.bit_count() == 4 and cost[W] == 1
    return 1<<len(edges),induced,atoms,noncomplete,actual_holes

if __name__ == '__main__':
    s = [check_peel(n) for n in range(7)]
    t = [check_gadgets(n) for n in range(5)]
    summary = dict(zip(('simple_graphs_n_le_6','simplicial_deletions','nontrivial_component_splits'),
                       map(sum,zip(*s))))
    summary.update(zip(('base_graphs_n_le_4','induced_subsets','connected_atoms','nonclique_atoms','holes_in_full_graphs'),
                       map(sum,zip(*t))))
    print(json.dumps({'verification': 'PASS', **summary},indent=2))

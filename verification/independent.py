"""Independent small-instance cross-check, using recursive simplicial elimination,
not the other verifier's explicit enumeration of induced cycles."""
from itertools import combinations
from functools import lru_cache

def masks(size,k):
    for subset in combinations(range(size), k):
        yield sum(1 << i for i in subset)

def try_graph(n, edges):
    adj=[0]*(n+2*len(edges))
    def add(a,b):
        adj[a] |= 1<<b; adj[b] |= 1<<a
    for a,b in combinations(range(n),2):
        add(a,b)
    for j,(a,b) in enumerate(edges):
        u,v=n+2*j,n+2*j+1
        add(a,u); add(u,v); add(v,b)
    def bits(q):
        while q:
            b=q&-q
            yield b.bit_length()-1
            q^=b
    @lru_cache(None)
    def chordal(active):
        if not active:
            return True
        for v in bits(active):
            nb=adj[v]&active
            if all(not (nb & ~(adj[w]|(1<<w))) for w in bits(nb)):
                return chordal(active ^ (1 << v))
        return False
    kVc=next(k for k in range(n+1) if any(all(m & ((1<<a)|(1<<b)) for a,b in edges)
                  for m in masks(n,k)))
    allv=(1<<len(adj))-1
    kCvd=next(k for k in range(n+1) if any(chordal(allv^d) for d in masks(len(adj),k)))
    assert kVc==kCvd, (n,edges,kVc,kCvd)

if __name__=='__main__':
    count=0
    for n in range(1,5):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            try_graph(n,[e for j,e in enumerate(edges) if mask & (1<<j)])
            count+=1
    print(f'PASS: exact minimum CVD equals minimum VC on all {count} nonempty labelled orders 1–4')

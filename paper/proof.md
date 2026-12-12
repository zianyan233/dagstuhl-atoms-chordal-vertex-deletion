# Chordal Vertex Deletion separates two hereditary-class transfer principles

**Answer: yes.** This note addresses [Dagstuhl Seminar 25041, §4.3, p. 116](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue01/25041/html/DagRep.15.1.105/DagRep.15.1.105.html), proposed by Konrad Dabrowski, joint work with Karl Boddy and Daniël Paulusma. For background about the 27 obstruction families, see their [CIAC 2025 paper](https://doi.org/10.1007/978-3-031-92935-9_19).

All graphs are finite, simple and undirected. For a hereditary class $\mathcal G$, write $\mathcal A(\mathcal G)$ for its connected graphs with no clique cut-set, and $\mathcal S(\mathcal G)$ for its connected graphs that are complete or have no simplicial vertex. A vertex is simplicial when its open neighbourhood is a clique. A clique cut-set is a clique whose removal disconnects the graph. Algorithms on a graph class are meant on promise inputs, as is standard; the universal claim does not require recognizing arbitrary hereditary classes.

**Theorem.** Take the established, unweighted **Chordal Vertex Deletion** problem, abbreviated CVD. Given a graph $G$ and a nonnegative integer $k$, decide whether deleting at most $k$ vertices makes $G$ chordal.

1. For every hereditary $\mathcal G$, CVD is polynomial-time solvable on $\mathcal G$ if and only if it is polynomial-time solvable on $\mathcal S(\mathcal G)$.
2. There is a hereditary $\mathcal F$ on which CVD is NP-hard, but every graph in $\mathcal A(\mathcal F)$ is complete or a chordless four-cycle. CVD is therefore polynomial-time solvable on $\mathcal A(\mathcal F)$.

These are complexity statements as asked, without an assumption that P differs from NP. A claim that one class of polynomial-time implications is *strictly* larger, phrased purely as nonmembership in P rather than NP-hardness, would of course require such an assumption.

## Transfer after simplicial peeling

A hole is an induced cycle on at least four vertices. A graph is chordal if and only if it has no holes. Denote the minimum number of vertices meeting every hole by $\delta(G)$. This is precisely the CVD optimum because vertex deletion neither adds edges nor changes adjacency on a surviving vertex set.

A simplicial vertex lies in no hole: its two neighbours along the cycle would give a chord. Hence for a simplicial $v$, **the same deletion set**, restricted to surviving vertices if necessary, suffices before and after removing $v$. In particular $\delta(G)=\delta(G-v)$. Repeatedly remove any currently simplicial vertex; this includes isolated vertices. Let $C_1,\dots,C_t$ be the connected components of the remaining graph, allowing $t=0$. A hole cannot cross components, so
$$
\delta(G)=\sum_{i=1}^t\delta(C_i),\qquad
\sum_{i=1}^t |V(C_i)|\le |V(G)|.
$$
Each $C_i$ is induced, connected and has no simplicial vertex, hence belongs to $\mathcal S(\mathcal G)$ whenever $G\in\mathcal G$. No recognition oracle for $\mathcal G$ is needed. With an adjacency matrix, even testing all neighbourhood pairs afresh after each removal takes $O(n^4)$ time. Query the decision algorithm at budgets from zero up to each component's order until success. This uses at most $2n$ calls; summing and comparing to $k$ completes the reduction. The reverse implication is restriction.

## A hereditary class with trivial atoms

Start from an arbitrary Vertex Cover instance $(H,k)$. Form $T(H)$ by making the original vertices a clique $Q$. For each input edge $e=uv$ choose an orientation solely for notation and add fresh private vertices $a_e,b_e$ with the three edges
$$
u a_e,\quad a_e b_e,\quad b_e v .
$$
There are no other edges incident to private vertices. In particular the edge $uv$ is present because $Q$ is a clique. Define $\mathcal F$ to consist of every induced subgraph of every $T(H)$, up to isomorphism. This definition automatically gives heredity.

**Holes.** Every input edge produces one induced four-cycle $u,a_e,b_e,v,u$. Conversely a hole cannot be contained in $Q$. Once it uses a private vertex, both private vertices have degree two, so the entire three-edge path is forced. The adjacent endpoints $u,v$ must close the cycle immediately, for otherwise $uv$ is a chord. This also shows that in any induced subgraph the only holes are precisely the intact gadgets.

**Hardness.** A vertex cover of $H$ meets every gadget and is a CVD solution of the same size. Conversely map each deleted original vertex to itself and each deleted private vertex to the first endpoint of its edge. The image covers every input edge because every four-cycle had to be hit; cardinality cannot increase. Thus
$$
\delta(T(H))=\tau(H),
$$
where $\tau$ is the vertex cover number. The transformation has $|V(H)|+2|E(H)|$ vertices and $\binom{|V(H)|}{2}+3|E(H)|$ edges. This is a polynomial, budget-preserving reduction from [Vertex Cover](https://doi.org/10.1007/978-1-4684-2001-2_9). In fact deleting isolates from the input leaves its optimum unchanged; for a nonempty input with no isolates, the output is connected and has no simplicial vertices. A private vertex has two nonadjacent neighbours, and each original vertex sees a private neighbour and the other endpoint of its input edge, which are nonadjacent.

**Atoms.** Let $J$ be a connected induced subgraph of a lift. If all vertices are original, $J$ is complete. Otherwise choose a surviving private vertex of $e=uv$. If $J$ also contains a vertex outside $\{u,v,a_e,b_e\}$, deleting the surviving members of $\{u,v\}$ separates the surviving private vertices of this gadget from everything outside the four vertices. The cut is a clique, and it cannot be empty by connectedness. Thus an atom containing a private vertex is an induced subgraph of that four-cycle. The only connected proper induced subgraphs are a vertex, an edge, and a three-vertex path; the path has a clique cut-set. The only noncomplete atom is therefore the four-cycle itself. On an atom the answer is yes precisely when it is complete or $k\ge1$. No representation of the atom as a subgraph of a lift is needed.

**Optional recognition check.** Even if the restricted problem is treated as a language rather than a promise, $\mathcal F$ is recognizable in polynomial time. Test every candidate $Q$ of size at most three, and the one further candidate consisting of the vertices of degree at least three. These suffice: for a surviving clique of order at least four precisely its members have degree at least three. Require $Q$ to be complete; outside it require isolated vertices and disjoint edges, each outside vertex having at most one neighbour in $Q$. Whenever both ends of an outside edge have attachments to $Q$, these must be distinct and the unordered pair must not be used by a second outside edge. These tests are sufficient too: for a missing attachment use a fresh original vertex to be deleted later, and for each isolated outside vertex also introduce a fresh private partner to be deleted. Complete the originals to a clique and delete the introduced vertices. This realizes the candidate as an induced subgraph of a lift of a simple graph.

## Definition bridge used by Lean

The Lean file uses the conventional elimination criterion for chordality: every nonempty induced subgraph has a simplicial vertex. For completeness, here is the equivalence. A hole has no simplicial vertex. In the other direction, induct on order to show that a nonempty hole-free graph has a simplicial vertex, and two nonadjacent ones if it is not complete. Complete graphs are immediate; for a disconnected graph choose vertices by induction in different components. In a connected noncomplete graph choose nonadjacent $x,y$ and an inclusion-minimal $x$–$y$ separator $S$. Every member of $S$ sees both the $x$- and $y$-components of the complement of $S$, since putting just that member back restores an $x$–$y$ path. If two separator vertices were nonadjacent, shortest paths joining them internally through each of those two components would together induce a hole. Thus $S$ is a clique. In each of the two components $A$, apply induction to the proper induced subgraph on $A\cup S$. If complete, any vertex of $A$ works; otherwise at least one of two nonadjacent simplicial vertices is outside the clique $S$. This vertex remains simplicial in the full graph. The two components give nonadjacent choices, proving the induction. Apply the fact to every induced subgraph.

## Verification and scope

The Lean development uses finite simple graphs and sets of surviving vertices. It proves the simplicial peeling and additive cost identities, bounds the sum of the terminal orders, characterizes the intact gadget obstructions on all induced subgraphs, proves the equivalence for every budget, and classifies the connected atoms. The argument above gives the bridge between the two standard descriptions of chordality, the complexity accounting, and the optional recognition test. Vertex Cover hardness is an external result, not a Lean axiom.

The independent tests enumerate all labelled graphs through six vertices for the peeling and component identities. For every labelled input through four vertices, they verify the gadget construction and all induced subgraphs of the lifts. These finite checks are not needed for the general proof.

Chordal Vertex Deletion is an established problem; see [Jansen and Pilipczuk](https://arxiv.org/abs/1605.03001). The point here is not NP-hardness alone, but the combination of unrestricted transfer after simplicial peeling with control of every induced atom of the witnessing class. This AI-assisted research note has not been peer reviewed and makes no claim of priority.

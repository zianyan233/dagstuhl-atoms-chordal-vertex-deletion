# Chordal Vertex Deletion separates two transfer principles

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25120743.svg)](https://doi.org/10.5281/zenodo.25120743)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.25.0-4B5563)](lean/lean-toolchain)

**Research note.** The answer to [Dagstuhl 25041, §4.3](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue01/25041/html/DagRep.15.1.105/DagRep.15.1.105.html) is **yes**. On any hereditary class, Chordal Vertex Deletion is polynomial-time solvable if it is polynomial-time solvable on its connected members that are complete or have no simplicial vertex. In contrast, it is NP-hard on a hereditary class whose only connected atoms are cliques and chordless four-cycles.

[Paper PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof in English](paper/proof.md) · [中文概要](paper/proof.zh-CN.md)

## How the separation works

For any hereditary class, it suffices to solve the problem on its complete or simplicial-free connected members. A simplicial vertex lies on no induced cycle of length at least four, so peeling it preserves the optimum. Once peeling stops, add the optima of the remaining components.

For the hardness example, make the vertices of a Vertex Cover instance into a clique. For each input edge, add a private path of length three joining its endpoints. Each path and its original edge form a four-cycle, and there are no other holes. The minimum chordal deletion cost is exactly the original vertex cover number. In every induced subgraph, the surviving endpoints of a gadget separate its private vertices from the rest. Thus an atom (a connected graph with no clique cut-set) is complete or a four-cycle.

## What was checked

- [Atoms.lean](lean/Atoms.lean) proves the peeling and component identities, terminal size bound, gadget equivalence for every budget and classification of atoms.
- [Kernel log](verification/lean-check.txt): nine axiom reports, exit 0. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.
- [Exact enumeration](verification/verify.py): 33,868 labelled graphs through six vertices and 251,023 induced subsets of 76 lifts. Of 2,253 connected atoms, the 205 noncomplete ones were all four-cycles. [Counts](verification/verify.json) · [Independent optimum check](verification/independent.py).

The written proof supplies the equivalence of the two chordality criteria and the polynomial-time accounting. Vertex Cover hardness is an external theorem. This is not a formalization of NP-hardness from first principles.

## Reproduce

With elan, Bash and Python 3.10 or newer, run from the repository root:

```bash
(cd lean && lake update && lake exe cache get)
bash verification/verify.sh lean
```

With an existing Mathlib checkout at the [pinned revision](lean/lakefile.toml), run `bash verification/verify.sh /path/to/prebuilt/mathlib4`. The script compiles the Lean sources into a fresh temporary directory, checks the axiom reports and runs the independent Python checks. Set `LEAN_ONLY=1` to skip the finite checks.

[Machine-readable result](RESULT.json) · [File checksums](SHA256SUMS)

The mathematical exploration, proof drafting and formalization were AI-assisted. This note has not been peer reviewed and makes no claim of priority.

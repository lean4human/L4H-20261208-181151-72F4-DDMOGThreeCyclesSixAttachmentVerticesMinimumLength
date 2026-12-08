# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum common length of three directed cycles with exactly six attachment vertices

## Original statement

    Restrict Question 1.10 to $p=3$ and $s=6$. A common length $L\ge 3$ is feasible if three vertex-disjoint directed $L$-cycles form an ornament with exactly six attachment vertices on some finite difference distance magic oriented base with its given labeling. Prove that the least feasible length is $7$. Prove attainment at $L=7$ and the bound $L\ge 7$ for every feasible attachment on any such base.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. Section 1.2, Question 1.10, at p = 3 and s = 6.

## Definitions and assumptions

    The base is an orientation of a finite simple graph of order $n$ with a specified DDM labeling $g$ bijective onto $\{1,\ldots,n\}$. Edgeless bases are allowed. All vertex weights of a DDM labeling are equal and the common weight is zero. A vertex weight is the incoming neighbor label sum minus the outgoing neighbor label sum. The three consistently directed cycles are disjoint from the base and together have one bijective labeling $h$ onto $\{n+1,\ldots,n+3L\}$. For a cycle vertex $x$, write $w(x)=h(\operatorname{pred}x)-h(\operatorname{succ}x)$. In the unshifted weighted sum, each nonzero magnitude $a=|w(x)|$ must occur as a base label. If $w(x)=a>0$, add the arc from $x$ to the base vertex labeled $a$. If $w(x)=-a<0$, add the arc from that base vertex to $x$. Retain both internal arc sets and the given labelings. The joined graph must be oriented, its combined labeling must be DDM, and exactly six distinct base vertices must be incident to cross arcs.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kirillov–Nenashev–Shapiro–Vaintrob Problem 11.4 on Degree Recovery from the Loopy Polynomial

## Original statement

    Does the ordinary loopy polynomial $L_G(t,x_0,x_1,\ldots)$ determine the degree sequence of every finite undirected multigraph $G$, including graphs with loops?
    
    Equivalently, for any two such graphs $G$ and $H$, does $L_G=L_H$ imply
    $$
    \{\!\{\deg_G(v):v\in V(G)\}\!\}
    =
    \{\!\{\deg_H(w):w\in V(H)\}\!\}\,?
    $$
    Each vertex contributes one entry, so isolated vertices contribute zeros.

## Source or original work

    Anatol Kirillov, Gleb Nenashev, Boris Shapiro, and Arkady Vaintrob, The Loopy Polynomial: from Tutte’s Universal V-Function to Bizonotopal Geometry, arXiv:2609.07728v1, 7 September 2026. §11.1, p. 63, Problem 11.4. See also Remark 6.17 (pp. 33–34).

## Definitions and assumptions

    The two graphs are arbitrary finite undirected multigraphs with loops and parallel edges allowed. Each edge contributes once at each endpoint, so each loop contributes twice to its vertex degree. The vertex sets and edge occurrences of the two graphs are chosen independently.
    
    The ordinary loopy polynomial is the invariant of Definition 1.1 in $\mathbb Z[t,x_0,x_1,\ldots]$. For a nonloop edge $e$, set $L_G=L_{G/e}+tL_{G-e}$, where loopy contraction retains $e$ as a loop at the merged vertex. It is multiplicative on disjoint unions. A one-vertex graph with $m$ loops has polynomial $x_m$, and the empty graph has polynomial $1$.

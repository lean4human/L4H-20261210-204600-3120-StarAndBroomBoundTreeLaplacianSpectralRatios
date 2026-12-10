# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lin, Wang and Cai’s Conjecture 5.4 on Laplacian Spectral Ratios of Trees

## Original statement

    For every tree $T$ with $n\ge 8$ vertices, let
    $$
    b(n)=\begin{cases}
    (n-3)/2 & \text{if }n\text{ is odd},\\
    (n-4)/2 & \text{if }n\text{ is even}.
    \end{cases}
    $$
    Conjecture 5.4 asserts that
    $$
    R_L(K_{1,n-1})\le R_L(T)\le R_L(B_n^{b(n)}).
    $$
    Equality in the left inequality holds if and only if $T$ is isomorphic to the star $K_{1,n-1}$. Equality in the right inequality holds if and only if $T$ is isomorphic to the broom $B_n^{b(n)}$.

## Source or original work

    Zhen Lin, Jiajia Wang and Min Cai. The Laplacian spectral ratio of connected graphs. arXiv:2302.10491v1 (21 February 2023). Section 5, Conjecture 5.4, p. 16.

## Definitions and assumptions

    All graphs are finite, simple and undirected. For a connected graph $G$ with $m\ge 2$ vertices, its Laplacian is $L(G)=D(G)-A(G)$, where $D(G)$ is the diagonal degree matrix and $A(G)$ is the adjacency matrix. List the eigenvalues of $L(G)$ in nonincreasing order with multiplicity as $\mu_1(G)\ge\cdots\ge\mu_m(G)$. Its Laplacian spectral ratio is $R_L(G)=\mu_1(G)/\mu_{m-1}(G)$, the largest eigenvalue divided by the second smallest eigenvalue.
    
    Write $P_m$ for the path on $m$ vertices and $K_{1,t}$ for the star with $t$ leaves. To form the $n$-vertex broom $B_n^t$, take the disjoint path $P_{n-t-1}$ and star $K_{1,t}$ and join one endpoint of the path to the center of the star by an edge.

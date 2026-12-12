# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zero homomorphisms between nonisomorphic graph and random-walk evolution algebras

## Original statement

    Let $G=(V,E)$ be any finite connected simple undirected graph with at least two vertices. Suppose that the real algebras $\mathcal A(G)$ and $\mathcal A_{\mathrm{RW}}(G)$ defined below are nonisomorphic. Prove that every algebra homomorphism $\mathcal A(G)\to\mathcal A_{\mathrm{RW}}(G)$ and every algebra homomorphism $\mathcal A_{\mathrm{RW}}(G)\to\mathcal A(G)$ is the zero map.

## Source or original work

    Paula Cadavid, Mary Luz Rodiño Montoya and Pablo M. Rodríguez, On the isomorphisms between evolution algebras of graphs and random walks, December 2018 preprint revision, printed page ten, final sentence of Conjecture One.

## Definitions and assumptions

    Write $N(i)$ for the neighbors of vertex $i$ and $d_i=|N(i)|$ for its positive degree. On the real vector space with basis $(e_i)_{i\in V}$, both products satisfy $e_i e_j=0$ for $i\ne j$. Their squares are
    $$
    e_i^2=\sum_{j\in N(i)}e_j\quad\text{in }\mathcal A(G),
    \qquad
    e_i^2=\frac{1}{d_i}\sum_{j\in N(i)}e_j\quad\text{in }\mathcal A_{\mathrm{RW}}(G).
    $$
    Extend both products bilinearly. An algebra homomorphism is any real linear map $f$ that preserves multiplication for all pairs of elements. An isomorphism is a bijective algebra homomorphism.

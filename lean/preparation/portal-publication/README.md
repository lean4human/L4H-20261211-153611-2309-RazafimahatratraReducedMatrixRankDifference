# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Razafimahatratra’s question on the rank difference of the reduced matrix

## Original statement

    For every odd prime power $q$, suppose that the complex adjacency matrix $A_q$ of the Cayley digraph $\Gamma_q$ defined below is not diagonalizable and has $0$ as an eigenvalue. Must its reduced permutation matrix sum $B_q$ satisfy
    $$
    \operatorname{rank}_{\mathbb C}(B_q)-\operatorname{rank}_{\mathbb C}(B_q^2)\ge q?
    $$

## Source or original work

    Andriaherimanana Sarobidy Razafimahatratra, An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs, arXiv version one, 2026. Section Four, Question Four point Two, the rank difference clause at the end of the second sentence.

## Definitions and assumptions

    Write $q=p^k$ with $p$ an odd prime and $k\ge 1$, and let $G_q=\operatorname{PSL}_2(\mathbb F_q)=\operatorname{SL}_2(\mathbb F_q)/\{\pm I\}$. Let $h$ be the projective class of $\begin{pmatrix}1&1\\0&1\end{pmatrix}$. The connection set is
    $$
    C_q=\{(x,x^{-1}),(x,x^2),(x^{-2},x^{-1}) : x\text{ is conjugate to }h\text{ in }G_q\}.
    $$
    This is a set, so an element contributes once even if it occurs in several families. The vertex set of $\Gamma_q$ is $G_q\times G_q$, with an arc from $u$ to $v$ exactly when $vu^{-1}\in C_q$. The entry $A_q(u,v)$ is $1$ for an arc and $0$ otherwise. Diagonalizability means that $A_qP=PD$ for an invertible complex matrix $P$ and a diagonal complex matrix $D$. The zero eigenvalue condition means there is a nonzero complex vector $f$ with $A_q f=0$.
    
    Let $X_q=\mathbb P^1(\mathbb F_q)$ be the set of one-dimensional subspaces of $\mathbb F_q^2$. Let $\Phi$ be the permutation representation induced by the natural projective action of $G_q$ on $X_q$. With the convention that the basis vector at $s\in X_q$ is sent to the basis vector at $g\cdot s$ by $\Phi(g)$, the matrix on $X_q\times X_q$ is
    $$
    B_q=(\Phi\otimes\Phi)(C_q)=\sum_{(g,h')\in C_q}\Phi(g)\otimes\Phi(h').
    $$
    In particular, its row $y$ and column $z$ entry counts the elements $(g,h')\in C_q$ with $(g\cdot z_1,h'\cdot z_2)=y$. Ranks are taken over $\mathbb C$, and $B_q^2$ denotes the matrix product.

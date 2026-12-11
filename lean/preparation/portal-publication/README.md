# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The exponential generating function for Cayley permutations avoiding 231

## Original statement

    Let $a_n$ be the number of Cayley permutations of length $n$ avoiding the pattern $231$. Find an explicit expression for their exponential generating function $F(x)=\sum_{n\ge 0} a_n x^n/n!$. The Lean target asks for the following definite-integral evaluation, with the series converging to the indicated value for every $x\in\mathbb R$.
    
    $$
    F(x)=\frac12+\frac{e^x}{4}+\frac{1}{8\pi}
    \int_{4-2\sqrt{2}}^{4+2\sqrt{2}}\frac{e^{tx}\sqrt{8-(t-4)^2}}{t-1}\,dt.
    $$

## Source or original work

    Giulio Cerbai, Anders Claesson, Dana C. Ernst, and Hannah Golab. Pattern-avoiding Cayley permutations via combinatorial species. Australasian Journal of Combinatorics, volume 94, issue 2, 2026, pages 267–299. Section Seven, printed page 292, paragraph immediately after Equation Twelve.

## Definitions and assumptions

    For each $n\in\{0,1,2,\ldots\}$, a Cayley permutation of length $n$ is a word $w_1\cdots w_n$ whose distinct letters are exactly $\{1,\ldots,k\}$ for some $0\le k\le n$. The count ranges over all such alphabets and includes the unique empty word at $n=0$. The word avoids $231$ if there are no indices $1\le i<j<\ell\le n$ with $w_\ell<w_i<w_j$.

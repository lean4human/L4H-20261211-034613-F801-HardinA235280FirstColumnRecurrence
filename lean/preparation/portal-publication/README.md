# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s first-column recurrence conjecture for OEIS A235280

## Original statement

    For each positive integer $n$, let $a(n)=T(n,1)$ be the number of $(n+1)\times 2$ arrays $x$ with entries in $\{0,1,2,3,4\}$ such that every pair of consecutive rows satisfies
    
    $$
    \bigl|(x_{r,1}+x_{r+1,2})-(x_{r,2}+x_{r+1,1})\bigr|=5
    \qquad (1\le r\le n).
    $$
    
    Does the following recurrence hold for every integer $n\ge 5$?
    
    $$
    a(n)=10a(n-2)-24a(n-4).
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A235280, entry dated 5 January 2014. The first-column line under FORMULA, following the heading that describes the column formulas as empirical. In the preserved HTML, the heading is on line 265 and the formula is on line 269. The entry defines the array count on line 131 and gives the offset on line 186.

## Definitions and assumptions

    Each indexed array is counted once. The block condition and the signed recurrence are evaluated over the integers. The first full recurrence window uses indices $1$ through $5$.

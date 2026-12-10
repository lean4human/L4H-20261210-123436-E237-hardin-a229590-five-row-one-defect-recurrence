# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin's OEIS A229590 recurrence for five-row three-colorings with one defect

## Original statement

    For $n\ge 1$, let $a(n)$ be the number of $5\times n$ arrays over $\{0,1,2\}$ with exactly one monochromatic bond and with colors first introduced in the order $0,1,2$ when the cells are read row by row, from left to right within each row. Some colors may be absent. The bonds are the horizontal and antidiagonal neighbor pairs.
    
    Does the empirical recurrence in OEIS A229590 hold for every integer $n\ge 19$?
    
    $$
    \begin{aligned}
    a(n)={}&32a(n-1)-384a(n-2)+2200a(n-3)-6494a(n-4)\\
     &+9016a(n-5)-816a(n-6)-14888a(n-7)+18879a(n-8)\\
     &-5464a(n-9)-7472a(n-10)+8336a(n-11)-3648a(n-12)\\
     &+768a(n-13)-64a(n-14).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229590 (entry dated 26 September 2013). A229590, FORMULA, the line beginning “Empirical: a(n) = 32*a(n-1)” and specifying n > 18. NAME and OFFSET define the counted arrays and indexing.

## Definitions and assumptions

    Rows and columns are numbered from zero. Each unordered bond joins $(i,j)$ to $(i,j+1)$ when $0\le i<5$ and $0\le j<n-1$, or joins $(i,j+1)$ to $(i+1,j)$ when $0\le i<4$ and $0\le j<n-1$. These pairs give the entire bond set. The first-appearance rule means that before a cell with color $c$, each color smaller than $c$ has already occurred. A color may be absent. The counts are natural numbers, and the identity is taken over $\mathbb Z$.

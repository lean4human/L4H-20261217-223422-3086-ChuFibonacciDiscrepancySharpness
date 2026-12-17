# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is Chu’s Fibonacci discrepancy bound sharp?

## Original statement

    Let $F=\{0,1,2,3,5,8,\ldots\}$ be the set of Fibonacci numbers. Define
    $$
    \beta(F)=\inf_{(A_n)}\liminf_{n\to\infty}\frac{|A_n\setminus F|}{|A_n|},
    $$
    where the infimum ranges over all sequences of nonempty finite sets $A_n\subseteq\mathbb Z$ with $|A_n+A_n|>|A_n-A_n|$ for every $n$ and $|A_n|\to\infty$. Let $\alpha_0$ be the unique root in $(0,1)$ of $\alpha_0^2(2-\alpha_0)=\tfrac12$.
    
    Does $\beta(F)=1-\alpha_0$ hold?

## Source or original work

    Hùng Việt Chu, When Undergraduates Become Discoverers: Finite Reduction, MSTD Sets, and Fibonacci Numbers, arXiv:2612.25432v1 (2026), Section 3.1, Question 3.3, p. 23, equality clause. Theorem 1.4 is on p. 4, and the root is characterized on p. 22.

## Definitions and assumptions

    $A+A=\{a+b:a,b\in A\}$ and $A-A=\{a-b:a,b\in A\}$ count distinct values. The Fibonacci set includes zero and counts the repeated value $1$ once. Lean states the equality for every root in $(0,1)$, which is equivalent to the named-root equality by existence and uniqueness.

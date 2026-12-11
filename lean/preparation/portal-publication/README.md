# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The five-qubit sector-length polytope conjecture

## Original statement

    For a unit vector $\psi\in(\mathbb C^2)^{\otimes 5}$ and $m\in\{1,2,3,4,5\}$, define its sector length by
    $$
    S_m(\psi)=\sum_{\substack{\mu\in\{0,1,2,3\}^5\\\operatorname{wt}(\mu)=m}}
    \left|\langle\psi,\sigma_\mu\psi\rangle\right|^2,\qquad
    \sigma_\mu=\bigotimes_{i=1}^5\sigma_{\mu_i}.
    $$
    Here $\sigma_0=I$, $\sigma_1=X$, $\sigma_2=Y$, and $\sigma_3=Z$, where $X,Y,Z$ are the Pauli matrices. The weight $\operatorname{wt}(\mu)$ counts the nonzero entries in $\mu$. The Pauli strings are Hermitian, so their expectation values are real.
    
    Let $\mathcal S$ be the set of vectors $(S_1(\psi),\ldots,S_5(\psi))$ obtained as $\psi$ ranges over all unit vectors. Prove that $\mathcal S$ equals the polytope $\mathcal R$ consisting of all $(s_1,s_2,s_3,s_4,s_5)\in\mathbb R^5$ satisfying
    $$
    \begin{gathered}
    0\le s_1\le 5,\qquad 2s_1\le s_2\le 10,\\
    s_3=10+2s_1-s_2,\qquad
    s_4=15-s_2,\qquad
    s_5=6-3s_1+s_2 .
    \end{gathered}
    $$
    
    The equality requires a pure state for every point of $\mathcal R$, including every point of its relative interior.

## Source or original work

    Eduardo Serrano-Ensástiga, Olivier Giraud and John Martin, Multiqubit monogamy relations beyond shadow inequalities, Conjecture One on page eight at the end of Section Four, subsection D.

## Definitions and assumptions

    The system consists of five qubits in a normalized pure state. The sector lengths refer to the whole system, with $S_0$ omitted from the vector.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Vom Ende’s two converses for elementary quantum channel divisibility

## Original statement

    For each finite dimension $n\ge 2$, prove the following classification of right division by an elementary quantum channel $\Psi_{t,x,y}$. For a quantum channel $\Phi$, a finite Kraus representation $K=(K_j)_j$ of $\Phi$, and an ordered orthogonal unit pair $(x,y)$, let $E_\Phi(x,y)$ mean that $\Phi\circ\Psi_{t,x,y}^{-1}$ is completely positive for some $0<t<1$. Let $N_K(x,y)$ and $S_K(x,y)$ be the Kraus subspace criteria of Proposition 1 and Theorem 1, respectively, as defined below.
    
    1. For every $\Phi$, every such $K$, and every ordered orthogonal unit pair $(x,y)$, $N_K(x,y)\iff E_\Phi(x,y)$. For each $\Phi$ and $K$, an ordered orthogonal unit pair satisfying $N_K$ exists if and only if one satisfying $E_\Phi$ exists.
    2. There is a quantum channel $\Phi$ with an ordered orthogonal unit pair satisfying $E_\Phi$, yet for every finite Kraus representation $K$ of that same $\Phi$, every ordered orthogonal unit pair fails $S_K$. This gives a counterexample to the sufficiency criterion being necessary, both at a fixed pair and when only existence of a pair is required.

## Source or original work

    Frederik vom Ende, A Sufficient Criterion for Divisibility of Quantum Channels, arXiv:2407.17103v3 (20 March 2025). Publication DOI 10.1063/5.0231812. §V, p. 18 (PDF p. 18), paragraph beginning “An open question at this point is whether our sufficient condition is also necessary, and whether our necessary condition is also sufficient.”

## Definitions and assumptions

    A quantum channel is a complex-linear map on $M_n(\mathbb C)$ that is completely positive (positive under every finite ancillary amplification) and preserves the trace of every input matrix. A finite Kraus representation is a family with $\Phi(X)=\sum_j K_jXK_j^\dagger$ for every $X$. The vectors satisfy $x^\dagger x=y^\dagger y=1$ and $x^\dagger y=0$. The elementary channel and its inverse for such a pair and $0<t<1$ are given by
    $$
    K_t=I+(\sqrt{1-t}-1)xx^\dagger,\qquad L_t=\sqrt{t}\,yx^\dagger,\qquad
    \Psi_{t,x,y}(X)=K_t X K_t^\dagger+L_t X L_t^\dagger.
    $$
    
    $$
    \Psi_{t,x,y}^{-1}(X)=K_t^{-1}XK_t^{-1}-\frac{t}{1-t}\,(yx^\dagger)X(xy^\dagger),\qquad
    K_t^{-1}=I+\bigl((1-t)^{-1/2}-1\bigr)xx^\dagger.
    $$
    
    The inverse in equation (2) preserves trace, so $E_\Phi(x,y)$ is equivalent to the residual $\Phi\circ\Psi_{t,x,y}^{-1}$ being a quantum channel and giving the right factorization $\Phi=(\Phi\circ\Psi_{t,x,y}^{-1})\circ\Psi_{t,x,y}$ for some such $t$.
    
    Let $\mathcal K_\Phi=\operatorname{span}_{\mathbb C}\{K_j:j\}$ and take its orthogonal complement for the Hilbert–Schmidt inner product $\langle H,G\rangle_{\mathrm{HS}}=\operatorname{tr}(H^\dagger G)$. The condition $N_K(x,y)$ is $y^\dagger K_j^\dagger Gx=0$ for every $j$ and every $G\in\mathcal K_\Phi^\perp$. The condition $S_K(x,y)$ requires $N_K(x,y)$ and also $x^\dagger K_j^\dagger Gx=0$ for all the same $j,G$.

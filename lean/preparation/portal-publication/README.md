# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimality of the lifted eight-dimensional bad science matrix

## Original statement

    For a real $8\times8$ matrix $A$ whose rows all have Euclidean norm one, define
    
    $$\beta(A)=2^{-8}\sum_{x\in\{-1,1\}^{8}}\|Ax\|_\infty,\qquad \|y\|_\infty=\max_{1\le i\le 8}|y_i|.$$
    
    Let $I_k$ denote the $k\times k$ identity matrix. The matrix obtained by applying the lifting construction twice to $M_2/\sqrt{2}$ is $A_8$, where
    
    $$M_2=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad M_4=\begin{pmatrix}M_2&I_2\\ M_2&-I_2\end{pmatrix},\qquad A_8=\frac12\begin{pmatrix}M_4&I_4\\ M_4&-I_4\end{pmatrix}.$$
    
    Corollary 4 gives $\beta(A_8)=2$. Does $\beta(A)\le 2$ hold for every such $A$?

## Source or original work

    Alex Albors, Hisham Bhatti, Lukshya Ganjoo, Raymond Guo, Dmitriy Kunisky, Rohan Mukherjee, Alicia Stepin, and Tony Zeng, On the Structure of Bad Science Matrices, arXiv:2408.00933v2, 20 January 2025. The question is at the start of page six in Section 2.2, in the paragraph following Corollary 4.

## Definitions and assumptions

    The entries of $A$ are real, and $\sum_{j=1}^{8} A_{ij}^{2}=1$ for every $i\in\{1,\ldots,8\}$.

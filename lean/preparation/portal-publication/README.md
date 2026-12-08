# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Graph isomorphism equivalence for perfect evolution algebras over a fixed finite field (KMV Question 50, second part)

## Original statement

    For every fixed finite field $K$, are the isomorphism problem for perfect evolution $K$-algebras given by dense structure matrices in supplied natural bases and finite simple graph isomorphism given by dense Boolean adjacency matrices polynomial-time many-one equivalent?
    
    Give a reduction in each direction. The forward reduction sends each structure matrix to a finite simple graph and must preserve and reflect isomorphism for every pair of valid input matrices, including matrices of different dimensions. The reverse reduction sends each graph to an invertible structure matrix and must preserve and reflect graph isomorphism.
    
    For the forward construction, put $u=|K^\times|$, $p=nu$ for a matrix of dimension $n$, and let $N$ be the number of output vertices. Require $N\le 35u(n^2+1)$ and that the count of $p+4p^2$ core candidates plus $N^2$ Boolean cells be at most
    $$
    (u+4u^2)(n^2+1)+(35u(n^2+1))^2.
    $$
    For the reverse construction, enumerate the $e$ undirected edges of a graph on $n$ vertices. Require an output of dimension $n+e$ with $n^2$ endpoint pairs scanned and $(n+e)^2$ field entries written. Their sum must be at most $n^2+(n+n^2)^2$. The Lean statement checks the two isomorphism equivalences, the reverse outputs' invertibility and these size and work counts. Polynomial bit time follows with fixed field tables and polynomial overhead for accessing dense inputs and the enumerated descriptions.

## Source or original work

    Kaygorodov, Martín González and Viruel, arXiv:2610.22248v1, §2.2.9, Question 50 (Algorithms and complexity), second interrogative, p. 27. The fixed-field and dense-input formulation and the explicit counts follow the TrureTuring dossier.

## Definitions and assumptions

    The field $K$ is fixed for the entire reduction, including both inputs to each isomorphism comparison. Each field element has a fixed-length representation. Dimensions and vertex counts range over all nonnegative integers. A supplied natural basis $(e_i)$ satisfies $e_i e_j=0$ for $i\ne j$. Column $i$ of a structure matrix $C$ gives the coefficients of $e_i^2$, so the coordinate product is $(x,y)\mapsto C(x\odot y)$, where $\odot$ is coordinatewise multiplication. Perfection means that the products span the algebra. Here it is equivalent to $C$ being invertible. Algebra isomorphisms are all $K$-linear multiplication-preserving bijections. Graph adjacency matrices are symmetric with zero diagonal, and graph isomorphisms are all adjacency-preserving vertex bijections.

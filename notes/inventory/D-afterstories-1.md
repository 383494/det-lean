# Afterstories 1: environment inventory

Source: `/home/eiror/repos/det/cxapitroj/` (read-only). All numbered environments in one Afterstories chapter share a single counter; **indices below are per-file**, starting at 1, since each file is included separately via `subfile` and the build has not been inspected for cross-file continuation.

Only `\begin{...}` occurrences that are not commented out are counted. `restatable{theorem}` / `restatable{definition}` wrappers count as Theorem / Definition.

Per-file counts: file 1 = 20, file 2 = 17, file 3 = 25; **total = 62** (Theorem 42, Definition 3, Example 17). No `Principle`, `Assumption`, or unnumbered `remark*` occurs in these files.

## postrakonto - ecoj kaj permutajxoj kaj BC.tex

1. **Example** — For an upper-triangular $n\times n$ matrix $A$ (zero below the diagonal), compute $\det(A)$ by expanding along column 1.
2. **Example** — For a lower-triangular $A$ (zero above the diagonal), compute $\det(A)$ (using the transpose and the previous example).
3. **Example** — Using property (7) (adding a multiple of one column to another) to create zeros, compute the determinant of a $3\times3$ matrix.
4. **Example** — A $4\times4$ matrix; create zeros by column operations to compute its determinant.
5. **Example** — For the $n\times n$ matrix with $x$ on the diagonal and $y$ elsewhere, compute $\det(A)$.
6. **Example** [Vandermonde 阵的行列式] — For the Vandermonde matrix $V(x_1,\dots,x_n)$ with $[V]_{i,j}=x_i^{j-1}$, compute its determinant.
7. **Example** — For the companion-like matrix $P(x;a_0;a_1,\dots,a_n)$ (a bidiagonal $x$/$-1$ matrix with last column $a_n,\dots,a_1$ and corner $a_0x+a_1$), compute its determinant.
8. **Definition** [对换] — A transposition: swapping two entries $a_i,a_j$ of a permutation (adjacent transposition when the positions differ by 1).
9. **Example** — Illustrates transpositions on the permutation $3,2,5,1,4$, and that one transposition can equal several adjacent transpositions.
10. **Theorem** — If a permutation of $n$ distinct integers has inversion number $\tau=T$, then $T$ adjacent transpositions turn it into its natural order.
11. **Theorem** — One transposition changes the sign of a permutation: $s(b_1,\dots,b_n)=-s(a_1,\dots,a_n)$.
12. **Theorem** — For $n\ge2$ and $n$ distinct integers, among all their permutations the number with sign $1$ equals the number with sign $-1$.
13. **Theorem** — A function $f$ on all $n\times n$ matrices that is multilinear and alternating satisfies $f(A)=f(I)\det(A)$; if $f(I)=1$ then $f=\det$ (determinant uniquely determined by its properties).
14. **Theorem** — If $f$ is multilinear, alternating, with $f(I)=c$, and $h$ satisfies the same three properties, then $f(A)=h(A)$ for all $A$.
15. **Theorem** [Laplace] — Laplace expansion along chosen columns $j_1<\dots<j_k$: $\det(A)=\sum_{i_1<\dots<i_k}\det(A\submat{i_1\dots i_k}{j_1\dots j_k})(-1)^{\sum i+\sum j}\det(A(i_1\dots i_k|j_1\dots j_k))$.
16. **Theorem** [Binet--Cauchy 公式] — For $A$ ($m\times n$) and $B$ ($n\times m$): if $n>m$ then $\det(BA)=0$; if $n\le m$ then $\det(BA)=\sum_{j_1<\dots<j_n}\det(B\submat{1\dots n}{j_1\dots j_n})\det(A\submat{j_1\dots j_n}{1\dots n})$; in particular $\det(BA)=\det(B)\det(A)$ when $n=m$.
17. **Theorem** — Cauchy–Binet for minors: for $A$ ($s\times n$), $B$ ($m\times s$) and $k\le\min(m,n)$, $\det((BA)\submat{i_1\dots i_k}{\ell_1\dots\ell_k})=0$ if $k>s$, else $\sum_{j_1<\dots<j_k\le s}\det(B\submat{i_1\dots i_k}{j_1\dots j_k})\det(A\submat{j_1\dots j_k}{\ell_1\dots\ell_k})$.
18. **Theorem** — Same Cauchy–Binet identity for minors, stated for $n\times n$ matrices $A,B$ with $k\le n$.
19. **Theorem** — The version for complementary minors: $\det((BA)(i_1\dots i_k|\ell_1\dots\ell_k))=\sum_{j_1<\dots<j_k}\det(B(i_1\dots i_k|j_1\dots j_k))\det(A(j_1\dots j_k|\ell_1\dots\ell_k))$.
20. **Example** — Induction proof that $P(n): \det(BA)=\det(B)\det(A)$ for all $n\times n$ matrices, using expansion and the minor identity.

## postrakonto - ecoj de determinantoj.tex

1. **Theorem** — Expansion about any row $i$: $\det(A)=\sum_{j=1}^n(-1)^{i+j}[A]_{i,j}\det(A(i|j))$.
2. **Theorem** — For $n\ge2$: $\det(A)=\sum_{1\le i<k\le n}\det\begin{bmatrix}[A]_{i,1}&[A]_{i,2}\\ [A]_{k,1}&[A]_{k,2}\end{bmatrix}(-1)^{i+k+1+2}\det(A(i,k|1,2))$.
3. **Theorem** — If two adjacent equal columns imply zero determinant (I), then swapping adjacent columns $A\to B$ gives $\det(B)=-\det(A)$ (II), by multilinearity.
4. **Theorem** — If swapping adjacent columns negates the determinant (II), then swapping any two columns negates it (III).
5. **Theorem** — A multilinear, alternating $f$ on $n\times n$ matrices satisfies $f(A)=f(I)\det(A)$; if $f(I)=1$, $f=\det$ (checking uniqueness).
6. **Theorem** — If $f$ is multilinear in the first column and antisymmetric, then $f(A)=f(I)\det(A)$; if $f(I)=1$, $f=\det$.
7. **Definition** [倍加] — Column addition operation: replacing column $q$ by column $q$ plus $s$ times column $p$ ($p\ne q$), giving matrix $B$.
8. **Theorem** — A multilinear, alternating $f$ is invariant under column addition (倍加不变性): $f(B)=f(A)$.
9. **Theorem** — If $f$ is invariant under column addition and multiplicatively homogeneous (多齐性), then $f(A)=f(I)\det(A)$; if $f(I)=1$, $f=\det$.
10. **Theorem** — If $A\ne0$ has a nonzero $r\times r$ minor $A_r$ but no nonzero $(r+1)$-minor, then every row $a_p$ is a linear combination of the $r$ chosen rows.
11. **Theorem** — Same hypothesis ($A_r$ nonzero maximal minor), but for columns: every column $a_q$ is a linear combination of the $r$ chosen columns.
12. **Theorem** — Using column additions one can transform any $m\times n$ matrix $A$ into $B$ with $[B]_{i,j}=0$ whenever $i<j$.
13. **Theorem** — If $f$ is column-addition invariant and multiplicatively homogeneous, and $[A]_{i,j}=0$ for $i<j$, then $f(A)=f(I_n)\det(A)$.
14. **Definition** [保乘的] — A function $m$ on numbers is multiplicative if $m(1)=1$ and $m(st)=m(s)m(t)$.
15. **Theorem** — If $f$ is column-addition invariant and satisfies a variant of homogeneity with multiplicative $m$, then $f(A)=f(I)\,m(\det(A))$.
16. **Theorem** — Same but for a triangular $A$ ($[A]_{i,j}=0$ for $i<j$): $f(A)=f(I_n)\,m(\det(A))$.
17. **Theorem** — If $f$ is column-addition invariant and satisfies $f(\dots,sx,\dots)=|s|f(\dots,x,\dots)$, then $f(A)=f(I)\,|\det(A)|$.

## postrakonto - nenulaj determinantoj.tex

1. **Theorem** — Among real numbers $y_1,\dots,y_n$ there is an index $i$ with $y_i\ge y_k$ for all $k$.
2. **Theorem** — For $n\ge2$ real numbers, there are distinct $i,j$ with $y_i\ge y_j\ge y_k$ for all $k\ne i$, $y_j\ge y_k$ for all $k\ne i$, and $y_i\ge y_k$ for all $k$.
3. **Theorem** — Among nonnegative reals not all zero, there is $i$ with $y_i\ge y_k$ for all $k$ and $y_i>0$.
4. **Theorem** — Same as (3) with $n\ge2$, but giving distinct $i,j$ with $y_i\ge y_j\ge y_k$ for $k\ne i$, plus the extra conclusions.
5. **Theorem** — If $\det(A)=0$ for an $n\times n$ matrix, then for some $i$, $|[A]_{i,i}|\le\sum_{u\ne i}|[A]_{i,u}|$.
6. **Example** — For $A=\begin{bmatrix}0&1\\-1&0\end{bmatrix}$ (so $\det=1\ne0$), the inequality of (5) nevertheless holds for $i=1$ or $2$.
7. **Theorem** — If $\det(A)=0$ and $n\ge2$, then for some distinct $j,k$, $|[A]_{j,j}||[A]_{k,k}|\le(\sum_{p\ne j}|[A]_{j,p}|)(\sum_{q\ne k}|[A]_{k,q}|)$.
8. **Example** — A $3\times3$ matrix with $\det=0$, yet $|[A]_{j,j}||[A]_{k,k}||[A]_{\ell,\ell}|$ is exceeded by the product of the corresponding row sums (showing no triple-index analogue).
9. **Theorem** — If $\det(A)=0$, then for some $i$, $|[A]_{i,i}|\le\sum_{u\ne i}|[A]_{u,i}|$ (column version).
10. **Theorem** — If $\det(A)=0$ and $n\ge2$, then for some distinct $j,k$, $|[A]_{j,j}||[A]_{k,k}|\le(\sum_{p\ne j}|[A]_{p,j}|)(\sum_{q\ne k}|[A]_{q,k}|)$ (column version).
11. **Theorem** — If for every $i$, $|[A]_{i,i}|>\sum_{u\ne i}|[A]_{i,u}|$, then $\det(A)\ne0$ (Levy–Desplanques, row).
12. **Theorem** — If for every distinct $j,k$, $|[A]_{j,j}||[A]_{k,k}|>(\sum_{p\ne j}|[A]_{j,p}|)(\sum_{q\ne k}|[A]_{k,q}|)$, then $\det(A)\ne0$.
13. **Theorem** — If for every $i$, $|[A]_{i,i}|>\sum_{u\ne i}|[A]_{u,i}|$, then $\det(A)\ne0$ (column version).
14. **Theorem** — If for every distinct $j,k$, $|[A]_{j,j}||[A]_{k,k}|>(\sum_{p\ne j}|[A]_{p,j}|)(\sum_{q\ne k}|[A]_{q,k}|)$, then $\det(A)\ne0$ (column version).
15. **Example** [emp:NonzeroDet1] — $A=\begin{bmatrix}9&6&2\\3&8&4\\5&1&7\end{bmatrix}$ satisfies the row criterion, so $\det\ne0$ (indeed $388$).
16. **Example** [emp:NonzeroDet2] — $A=\begin{bmatrix}20&11&1\\4&15&1\\13&15&3\end{bmatrix}$ can't be decided by the first four theorems; after choosing $B$, show $\det(A)\ne0$ (indeed $476$).
17. **Example** [emp:NonzeroDet3] — The tridiagonal $A$ with diagonal $2$ and off-diagonal $\pm1$; show $\det(A)\ne0$ via a matrix $C$.
18. **Theorem** — If $b>0$ and $mt+b\ne0$ for all $t\in(0,1]$, then $m+b>0$.
19. **Theorem** — If $A$ is a real $n\times n$ matrix with $[A]_{i,i}>\sum_{u\ne i}|[A]_{i,u}|$ for all $i$, then $\det(A)>0$.
20. **Theorem** — If $A$ is real with $[A]_{i,i}>\sum_{u\ne i}|[A]_{u,i}|$ for all $i$, then $\det(A)>0$ (column version).
21. **Example** [continues=emp:NonzeroDet1] — The same $3\times3$ matrix as real matrix satisfies the strict row inequalities, so $\det>0$ (indeed $388$).
22. **Example** [continues=emp:NonzeroDet3] — The same tridiagonal real matrix; cannot be settled directly by the theorems, but $\det(C)>0$ gives $\det(A)>0$.
23. **Theorem** — If $A$ is real, $n\ge2$, all $[A]_{i,i}>0$, and for all distinct $j,k$, $[A]_{j,j}[A]_{k,k}>(\sum_{p\ne j}|[A]_{j,p}|)(\sum_{q\ne k}|[A]_{k,q}|)$, then $\det(A)>0$.
24. **Theorem** — Same with column sums: $[A]_{j,j}[A]_{k,k}>(\sum_{p\ne j}|[A]_{p,j}|)(\sum_{q\ne k}|[A]_{q,k}|)$ gives $\det(A)>0$.
25. **Example** [continues=emp:NonzeroDet2] — The same $3\times3$ real matrix as example 16; after choosing $B$, conclude $\det(A)>0$ (indeed $476$).

Remarks: none (`remark*` does not occur in any of the three files).

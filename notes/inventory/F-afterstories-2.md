# Afterstories (2): classical adjugate matrices, pfaffians

## postrakonto - klasikaj adjunktaj matricoj.tex

1. **Theorem** (line 12) — For numbers $x$, $y$, $z$: if $x + y = x + z$ or $y + x = z + x$, then $y = z$.
2. **Theorem** (line 58) — For $m \times n$ matrices $A$, $B$, $C$: if $A + B = A + C$ or $B + A = C + A$, then $B = C$.
3. **Theorem** (line 90) — For numbers $x$, $y$, $z$ with $x \neq 0$: if $xy = xz$ or $yx = zx$, then $y = z$.
4. **Theorem** (line 100) — For $m \times n$ matrices $A$, $B$ and a number $x \neq 0$: if $xA = xB$, then $A = B$.
5. **Theorem** (line 118) — For an $n$-square matrix $A$ with $\det(A) \neq 0$: if $AB = AC$ (with $n \times m$ matrices $B$, $C$) then $B = C$; if $FA = GA$ (with $m \times n$ matrices $F$, $G$) then $F = G$.
6. **Theorem** (line 162) — Generalization of (5): if $A$ is $s \times n$ with an $n$-square submatrix $L = A\submat{i_1,\dots,i_n}{1,\dots,n}$ of nonzero determinant and $AB = AC$, then $B = C$; similarly, if $H$ is $n \times t$ with an $n$-square submatrix $K = H\submat{1,\dots,n}{j_1,\dots,j_n}$ of nonzero determinant and $FH = GH$, then $F = G$.
7. **Theorem** (line 292) — For an $n$-square matrix $A$: $\operatorname{adj}(A^{\mathrm{T}}) = (\operatorname{adj}(A))^{\mathrm{T}}$.
8. **Theorem** (line 325) — For an $n$-square matrix $A$ and a number $c$: $\operatorname{adj}(cA) = c^{n-1} \operatorname{adj}(A)$.
9. **Theorem** (line 421) — For an $n$-square matrix $A$, a positive integer $k \leq n$ and increasing $i_1,\dots,i_k$, $j_1,\dots,j_k \leq n$: $\det\left((\operatorname{adj}(A))\submat{i_1,\dots,i_k}{j_1,\dots,j_k}\right) = (\det(A))^{k-1} (-1)^{j_1+\dots+j_k+i_1+\dots+i_k} \det(A({j_1,\dots,j_k}|{i_1,\dots,i_k}))$.
10. **Theorem** (line 656) — If $A$ is an $n$-square matrix with $\det(A) = 0$, then there is $s \leq n$ such that every column of $\operatorname{adj}(A)$ is a scalar multiple of column $s$ of $\operatorname{adj}(A)$.
11. **Theorem** (line 1045) — Block multiplication: for $A = \begin{bmatrix} A_{1,1} & A_{1,2} \\ A_{2,1} & A_{2,2} \end{bmatrix}$ and $B = \begin{bmatrix} B_{1,1} & B_{1,2} \\ B_{2,1} & B_{2,2} \end{bmatrix}$ with compatible sizes, $AB = \begin{bmatrix} A_{1,1}B_{1,1} + A_{1,2}B_{2,1} & A_{1,1}B_{1,2} + A_{1,2}B_{2,2} \\ A_{2,1}B_{1,1} + A_{2,2}B_{2,1} & A_{2,1}B_{1,2} + A_{2,2}B_{2,2} \end{bmatrix}$.

No unnumbered remarks.

## postrakonto - pfaffoj.tex

1. **Theorem** (line 25) — For $m \times n$ matrices $A$, $B$, an $n \times s$ matrix $C$ and a number $k$: $(A + B)^{\mathrm{T}} = A^{\mathrm{T}} + B^{\mathrm{T}}$, $(kA)^{\mathrm{T}} = kA^{\mathrm{T}}$, and $(AC)^{\mathrm{T}} = C^{\mathrm{T}} A^{\mathrm{T}}$.
2. **Theorem** (line 135) — For $A_1,\dots,A_n$ of sizes $m_0 \times m_1, \dots, m_{n-1} \times m_n$: $(A_1 A_2 \dots A_n)^{\mathrm{T}} = A_n^{\mathrm{T}} \dots A_2^{\mathrm{T}} A_1^{\mathrm{T}}$.
3. **Definition** (line 222) — A $2m$-square matrix $A$ satisfying $A^{\mathrm{T}} K_m A = K_m$ is called a *symplectic matrix*.
4. **Theorem** (line 347) — (1) $I_{2m}$ and $K_m$ are symplectic; (2) for a $2m$-square symplectic $A$, $(\det(A))^2 = 1$; (3) if $A$, $B$ are symplectic and $t^2 = 1$, then $AB$, $tA$, $A^{\mathrm{T}}$, $\operatorname{adj}(A)$ are symplectic.
5. **Definition** (line 420) — An $n$-square matrix $A$ with $[A]_{i,i} = 0$ and $[A]_{i,j} + [A]_{j,i} = 0$ is called an *antisymmetric matrix*.
6. **Example** (line 428) — Shapes of antisymmetric matrices: order $1$ is $[0]$; order $2$ is $\begin{bmatrix} 0 & a \\ -a & 0 \end{bmatrix}$; order $3$ is $\begin{bmatrix} 0 & a & b \\ -a & 0 & c \\ -b & -c & 0 \end{bmatrix}$; order $4$ is $\begin{bmatrix} 0 & a & b & c \\ -a & 0 & d & e \\ -b & -d & 0 & f \\ -c & -e & -f & 0 \end{bmatrix}$.
7. **Example** (line 458) — $K_m = \begin{bmatrix} 0 & I_m \\ -I_m & 0 \end{bmatrix}$ is antisymmetric.
8. **Theorem** (line 477) — For $n$-square antisymmetric $A$, $B$, a number $k$ and an $n \times m$ matrix $X$: $0$, $A + B$, $kA$ (in particular $(-1)A = -A = A^{\mathrm{T}}$), and $X^{\mathrm{T}} A X$ are antisymmetric.
9. **Example** (line 605) — A $1$-square antisymmetric $A$ is $[0]$, so $\det(A) = 0$.
10. **Example** (line 611) — A $2$-square antisymmetric $A = \begin{bmatrix} 0 & a \\ -a & 0 \end{bmatrix}$ has $\det(A) = a^2 = [A]_{1,2}^2$.
11. **Example** (line 624) — A $3$-square antisymmetric matrix has $\det(A) = 0$.
12. **Example** (line 665) — A $4$-square antisymmetric matrix has $\det(A) = (af - be + cd)^2 = ([A]_{1,2}[A]_{3,4} - [A]_{1,3}[A]_{2,4} + [A]_{1,4}[A]_{2,3})^2$.
13. **Theorem** (line 739) — An antisymmetric matrix of odd order has $\det(A) = 0$.
14. **Theorem** (line 1114) — With $E(n;p,q;s)$ defined by $[E(n;p,q;s)]_{i,j} = s$ if $i = p, j = q$ and $[I_n]_{i,j}$ otherwise: adding $s$ times column $p$ of $A$ to column $q$ (leaving other columns) gives $A E(n;p,q;s)$.
15. **Theorem** (line 1153) — With $E(m;q,p;s)$: adding $s$ times row $p$ of $A$ to row $q$ (leaving other rows) gives $E(m;q,p;s) A$.
16. **Theorem** (line 1221) — For $n$-square antisymmetric $A$: (1) doing a column addition followed by the corresponding row addition keeps the matrix antisymmetric; (2) doing the row operation first and then the column operation gives the same result $G = C$.
17. **Theorem** (line 1361) — For an $n$-square antisymmetric $A$, simultaneous column/row additions can turn $A$ into the block form with $2 \times 2$ diagonal blocks $\begin{bmatrix} 0 & b_i \\ -b_i & 0 \end{bmatrix}$ (and a zero block when $n$ is odd), as in the displayed equations for even and odd $n$.
18. **Theorem** (line 1602) — There exist $E_1,\dots,E_w$ of the form $E(n;p,q;s)$ such that $V^{\mathrm{T}} A V$ (with $V = E_1 E_2 \dots E_w$) is the antisymmetric matrix of the canonical form (even or odd $n$).
19. **Definition** (line 1729) — The *pfaffian* of an $n$-square antisymmetric $A$: $\operatorname{pf}(A) = 0$ for $n = 1$, $[A]_{1,2}$ for $n = 2$, and $\sum_{j=2}^{n} (-1)^{j} [A]_{1,j} \operatorname{pf}(A({1,j}|{1,j}))$ for $n \geq 3$.
20. **Example** (line 1755) — A $1$-square antisymmetric $A$ has $\operatorname{pf}(A) = 0$ (as does $\det(A)$).
21. **Example** (line 1762) — A $2$-square antisymmetric $A$ has $\operatorname{pf}(A) = [A]_{1,2}$ and $\det(A) = [A]_{1,2}^2 = (\operatorname{pf}(A))^2$.
22. **Example** (line 1770) — A $3$-square antisymmetric $A$ has $\operatorname{pf}(A) = [A]_{1,2}\cdot 0 - [A]_{1,3}\cdot 0 = 0$ (as does $\det(A)$).
23. **Example** (line 1790) — A $4$-square antisymmetric $A$ has $\operatorname{pf}(A) = [A]_{1,2}[A]_{3,4} - [A]_{1,3}[A]_{2,4} + [A]_{1,4}[A]_{2,3}$, and $\det(A) = (\operatorname{pf}(A))^2$.
24. **Example** (line 1826) — For the $2m$-square antisymmetric $B$ with $2 \times 2$ blocks $\begin{bmatrix} 0 & b_i \\ -b_i & 0 \end{bmatrix}$, one computes $\operatorname{pf}(B) = b_1 b_2 \dots b_m$, and $\det(B) = (\operatorname{pf}(B))^2$.
25. **Example** (line 1883) — For $A$ an $n$-square and $D$ a $t$-square antisymmetric matrix, $\operatorname{pf}\!\begin{bmatrix} A & 0 \\ 0 & D \end{bmatrix} = \operatorname{pf}(A) \operatorname{pf}(D)$, proved by induction ($M$ is antisymmetric).
26. **Example** (line 2124) — For $S(A) = \begin{bmatrix} 0 & A \\ -A^{\mathrm{T}} & 0 \end{bmatrix}$ ($A$ $m$-square, $S(A)$ antisymmetric), induction on $m$ gives $\operatorname{pf}(S(A)) = (-1)^{m(m-1)/2} \det(A)$, and $\det(S(A)) = (\operatorname{pf}(S(A)))^2$.
27. **Theorem** (line 2249) — (1) $\operatorname{pf}\!\begin{bmatrix} A & 0 \\ 0 & D \end{bmatrix} = \operatorname{pf}(A)\operatorname{pf}(D)$ for antisymmetric $A$, $D$; (2) $\operatorname{pf}\!\begin{bmatrix} 0 & A \\ -A^{\mathrm{T}} & 0 \end{bmatrix} = (-1)^{m(m-1)/2} \det(A)$, in particular $\operatorname{pf}(K_m) = (-1)^{m(m-1)/2}$; (3) the pfaffian of the $b_i$-block matrix is $b_1 b_2 \dots b_m$.
28. **Theorem** (line 2305) — The pfaffian of an antisymmetric matrix of odd order is $0$.
29. **Theorem** (line 2342) — For a $2m$-square antisymmetric $A$ and a number $x$: $\operatorname{pf}(xA) = x^m \operatorname{pf}(A)$; in particular $\operatorname{pf}(A^{\mathrm{T}}) = \operatorname{pf}((-1)A) = (-1)^m \operatorname{pf}(A)$.
30. **Theorem** (line 2413) — For $n$-square antisymmetric $A$, $B$, $C$ that agree off row/column $q$ and satisfy $[C]_{i,j} = s[A]_{i,j} + t[B]_{i,j}$ when $i = q$ or $j = q$: $\operatorname{pf}(C) = s \operatorname{pf}(A) + t \operatorname{pf}(B)$.
31. **Theorem** (line 2666) — Swapping columns $p$, $q$ and then rows $p$, $q$ of an antisymmetric $A$ gives an antisymmetric $C$ with $\operatorname{pf}(C) = -\operatorname{pf}(A)$.
32. **Theorem** (line 3223) — If columns $p$, $q$ ($p \neq q$) of an antisymmetric $A$ are equal (hence rows $p$, $q$ too), then $\operatorname{pf}(A) = 0$.
33. **Example** (line 3564) — For $S \in \{\text{"integral"}, \text{"rational"}, \text{"real"}, \text{"complex"}\}$, the pfaffian of an $S$-antisymmetric matrix is an $S$-number (no division in its definition), so $\det(A)$ is a square: a perfect square for integral $A$, a nonnegative real for real $A$.
34. **Theorem** (line 3601) — Expansion along row $i$ ($n > 2$): $\operatorname{pf}(A) = \sum_{\substack{1 \leq j \leq n \\ j \neq i}} (-1)^{i-1+j+\rho(i,j)} [A]_{i,j} \operatorname{pf}(A({i,j}|{i,j}))$.
35. **Example** (line 3753) — Using $[A]_{i,j} = -[A]_{j,i}$, the row-$j$ expansion equals $\sum_{i \neq j} (-1)^{i-1+j+\rho(i,j)} [A]_{i,j} \operatorname{pf}(A({i,j}|{i,j}))$, i.e. formally expansion along column $j$.
36. **Theorem** (line 3857) — Using finitely many column and row additions, any $m \times n$ matrix $A$ can be turned into $B$ with $[B]_{i,j} = 0$ whenever $i \neq j$.
37. **Theorem** (line 4005) — Explicitly, there are $E$-type matrices $G_1,\dots,G_u$ (right, $E(n;p,q;s)$) and $H_1,\dots,H_u$ (left, $E(m;p',q';s')$) with $[(H_u \dots H_2 H_1) A (G_1 G_2 \dots G_u)]_{i,j} = 0$ for $i \neq j$.
38. **Theorem** (line 4049) — $E(n;p,q;s) E(n;p,q;-s) = I_n = E(n;p,q;-s) E(n;p,q;s)$.
39. **Theorem** (line 4192) — If $D$ is diagonal ($[D]_{i,j} = 0$ for $i \neq j$), then $CD$ is the matrix whose column $j$ is $d_j$ times column $j$ of $C$, with $d_j = [D]_{j,j}$ for $j \leq \min(m,n)$ and $d_j = 0$ otherwise.
40. **Definition** (line 4249) — Replacing column $q$ of $A$ by $s$ times it (leaving other columns) is called a *(column) multiplication operation* (倍乘).
41. **Theorem** (line 4269) — With $M(n;q;s)$ obtained from $I_n$ by multiplying column $q$ by $s$: $[A M(n;q;s)]_{i,j} = [A]_{i,j}$ for $j \neq q$ and $= s[A]_{i,q}$ for $j = q$.
42. **Theorem** (line 4303) — A diagonal $n$-square $D$ equals $M(n;1;[D]_{1,1}) M(n;2;[D]_{2,2}) \dots M(n;n;[D]_{n,n})$.
43. **Example** (line 4407) — Three column additions followed by one column multiplication swap two columns: $[A E(n;q,p;1) E(n;p,q;-1) E(n;q,p;1)]_{i,j}$ gives $[A]_{i,q}$ at $j = p$, $-[A]_{i,p}$ at $j = q$, $[A]_{i,j}$ otherwise; with $M(n;q;-1)$ appended the sign becomes positive.
44. **Theorem** (line 4503) — For antisymmetric $A$: $\operatorname{pf}((M(n;q;s))^{\mathrm{T}} A M(n;q;s)) = \operatorname{pf}(A) \det(M(n;q;s))$.
45. **Theorem** (line 4631) — For antisymmetric $A$: $\operatorname{pf}((E(n;p,q;s))^{\mathrm{T}} A E(n;p,q;s)) = \operatorname{pf}(A) \det(E(n;p,q;s))$.
46. **Theorem** (line 4673) — For antisymmetric $A$ and any $n$-square $P$: $\operatorname{pf}(P^{\mathrm{T}} A P) = \operatorname{pf}(A) \det(P)$.
47. **Theorem** (line 4841) — If $A^{\mathrm{T}} K_m A = K_m$ (i.e. $A$ is symplectic), then $\det(A) = 1$.
48. **Definition** (line 4952) — The *qfaffian*: $\operatorname{qf}(A) = \sum s(i_1,j_1,\dots,i_m,j_m) [A]_{i_1,j_1} \dots [A]_{i_m,j_m}$ over distinct indices with $i_1 < j_1, \dots, i_m < j_m$ and $i_1 < \dots < i_m$.
49. **Example** (line 4979) — For a $2$-square antisymmetric $A$, $\operatorname{qf}(A) = s(1,2)[A]_{1,2} = [A]_{1,2} = \operatorname{pf}(A)$.
50. **Example** (line 4987) — For a $4$-square antisymmetric $A$, $\operatorname{qf}(A) = [A]_{1,2}[A]_{3,4} - [A]_{1,3}[A]_{2,4} + [A]_{1,4}[A]_{2,3} = \operatorname{pf}(A)$.
51. **Theorem** (line 5021) — For a $2m$-square antisymmetric $A$ and $h_1 < \dots < h_{2k}$: $\operatorname{qf}(A\submat{h_1,\dots,h_{2k}}{h_1,\dots,h_{2k}}) = \sum s(i_1,j_1,\dots,i_k,j_k) [A]_{i_1,j_1} \dots [A]_{i_k,j_k}$ over permutations of the $h$'s with $i_r < j_r$ and $i_1 < \dots < i_k$.
52. **Theorem** (line 5141) — For a permutation $p_1 = 1, p_2, \dots, p_n$ of $1,\dots,n$: $s(p_1,p_2,\dots,p_n) = (-1)^{p_2 - 2} s(p_3,\dots,p_n)$.
53. **Theorem** (line 5222) — For a $2m$-square antisymmetric $A$: $\operatorname{pf}(A) = \sum s(i_1,j_1,\dots,i_m,j_m) [A]_{i_1,j_1} \dots [A]_{i_m,j_m}$ over the same index set as $\operatorname{qf}$ (i.e. $\operatorname{pf}(A) = \operatorname{qf}(A)$).
54. **Theorem** (line 5386) — Summing $s(u_1,v_1,\dots,u_m,v_m)[A]_{u_1,v_1}\dots[A]_{u_m,v_m}$ over all ordered tuples of distinct indices equals $2^m m!$ times the corresponding restricted sum, hence $\operatorname{pf}(A) = \frac{1}{2^m m!} \sum s(u_1,v_1,\dots,u_m,v_m)[A]_{u_1,v_1}\dots[A]_{u_m,v_m}$.
55. **Theorem** (line 5572) — Cauchy–Binet type formula for pfaffians: for an $\ell$-square antisymmetric $A$ and $n \times \ell$ matrix $P$, if $n > \ell$ then $\operatorname{pf}(P A P^{\mathrm{T}}) = 0$; if $n \leq \ell$ then $\operatorname{pf}(P A P^{\mathrm{T}}) = \sum_{j_1 < \dots < j_n} \det(P\submat{1,\dots,n}{j_1,\dots,j_n}) \operatorname{pf}(A\submat{j_1,\dots,j_n}{j_1,\dots,j_n})$; in particular if $n = \ell$, $\operatorname{pf}(P A P^{\mathrm{T}}) = \det(P) \operatorname{pf}(A)$.
56. **Theorem** (line 6249) — For $m \leq n$ and a lower-triangular full-rank $m \times n$ matrix $B$ (zero above the diagonal, nonzero diagonal entries): column additions turn $B$ into the diagonal $D$ with $[D]_{i,i} = [B]_{i,i}$, and further column additions turn $D$ into $M$ with $[M]_{1,1} = [B]_{1,1}[B]_{2,2}\dots[B]_{m,m}$ and $[M]_{i,j} = [I_n]_{i,j}$ otherwise.
57. **Theorem** (line 6325) — If $A$ is $m$-square with $\det(A) \neq 0$, column additions turn $A$ into $M$ with $[M]_{1,1} = \det(A)$ and $[M]_{i,j} = [I_m]_{i,j}$ otherwise.
58. **Theorem** (line 6373) — If the $m \times n$ matrix $A$ ($m \leq n$) has an $m$-square submatrix $K = A\submat{1,\dots,m}{j_1,\dots,j_m}$ with $\det(K) \neq 0$, then column additions turn $A$ into $M$ with $[M]_{1,1} = \det(K)$ and $[M]_{i,j} = [I_n]_{i,j}$ otherwise.
59. **Example** (line 6599) — For $n \geq 3$, the $A$ with $[A]_{i,j} = 1$ only at $(1,2), (1,3), (2,1), (3,1)$ has $\det(A) = 0$ but cannot be made diagonal by column additions alone (nor by row additions alone); however, row and column additions together do make it diagonal (e.g. $E(n;3,2;-1) A E(n;2,3;-1)$, then $E(n;1,2;1/2)\cdot E(n;2,1;1/2)$, then $E(n;2,1;-1)\cdot E(n;1,2;-1)$).
60. **Theorem** (line 6743) — For an $n$-square symmetric $A$, paired column additions and corresponding row additions (column first, then row, alternately) turn $A$ into an $n$-square $B$ with $[B]_{i,j} = 0$ for $i \neq j$ (and $B$ symmetric).
61. **Theorem** (line 6856) — Equivalently, there are $E$-type matrices $E_1,\dots,E_u$ such that, with $V = E_1 E_2 \dots E_u$, we have $[V^{\mathrm{T}} A V]_{i,j} = 0$ for $i \neq j$.
62. **Definition** (line 6941) — $A$ is *congruent* to $B$ if there is an $n$-square $P$ with $\det(P) \neq 0$ and $B = P^{\mathrm{T}} A P$.
63. **Theorem** (line 7188) — For $n$-square $A$, $B$: $\det(BA) = \det(B)\det(A)$.
64. **Theorem** (line 7241) — If a function $f$ on $n$-square matrices is invariant under column additions and satisfies $f(B) = f(A) m(s)$ when column $q$ is multiplied by $s$ (with $m$ multiplicative: $m(1) = 1$, $m(st) = m(s)m(t)$), then $f(A) = f(I) m(\det(A))$.
65. **Theorem** (line 7340) — If $f$ on $n$-square matrices is multiplicative ($f(AB) = f(A)f(B)$) and $f(D) = m(\det(D))$ for diagonal $D$ (with $m$ multiplicative), then $f(A) = m(\det(A))$.
66. **Theorem** (line 7508) — For an $n$-square $A$: $\det(A^{\mathrm{T}}) = \det(A)$.
67. **Theorem** (line 7799) — Swapping columns $p$, $q$ of an $n$-square $A$ gives $B$ with $\det(B) = -\det(A)$.
68. **Theorem** (line 7869) — For a diagonal $n$-square $D$, $\operatorname{adj}(D)$ is diagonal ($[\operatorname{adj}(D)]_{i,j} = 0$ for $i \neq j$).
69. **Theorem** (line 7955) — For a diagonal $D$: $[\operatorname{adj}(D)]_{i,j} = \det(D(i|i)) = \prod_{\ell \neq i} [D]_{\ell,\ell}$ when $i = j$, and $0$ otherwise.
70. **Theorem** (line 7997) — For $M(n;q;s)$: $[\operatorname{adj}(M(n;q;s))]_{i,j} = s$ if $i = j \neq q$, $1$ if $i = j = q$, $0$ otherwise; hence $\det(\operatorname{adj}(M(n;q;s))) = (\det(M(n;q;s)))^{n-1}$, $[\operatorname{adj}(\operatorname{adj}(M(n;q;s)))]_{i,j} = s^{n-2}$ (if $i = j \neq q$), $s^{n-1}$ (if $i = j = q$), $0$ otherwise, and $\operatorname{adj}(\operatorname{adj}(M(n;q;s))) = (\det(M(n;q;s)))^{n-2} M(n;q;s)$.
71. **Theorem** (line 8085) — $\operatorname{adj}(A M(n;q;s)) = \operatorname{adj}(M(n;q;s)) \operatorname{adj}(A)$.
72. **Theorem** (line 8195) — $\operatorname{adj}(E(n;p,q;s)) = E(n;p,q;-s)$; hence $\det(\operatorname{adj}(E(n;p,q;s))) = (\det(E(n;p,q;s)))^{n-1}$ and $\operatorname{adj}(\operatorname{adj}(E(n;p,q;s))) = (\det(E(n;p,q;s)))^{n-2} E(n;p,q;s)$.
73. **Theorem** (line 8268) — $\operatorname{adj}(A E(n;p,q;s)) = \operatorname{adj}(E(n;p,q;s)) \operatorname{adj}(A)$.
74. **Theorem** (line 8819) — For antisymmetric $A$: $\operatorname{pf}((E(n;p,q;s))^{\mathrm{T}} A E(n;p,q;s)) = \operatorname{pf}(A) \det(E(n;p,q;s))$ (a repeat of item 45).
75. **Theorem** (line 8861) — For antisymmetric $A$ and $n$-square $P$: $\operatorname{pf}(P^{\mathrm{T}} A P) = \operatorname{pf}(A) \det(P)$ (a repeat of item 46).

No unnumbered remarks.

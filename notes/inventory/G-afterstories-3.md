# Afterstories (3): rank, resultants, miscellaneous examples

Every numbered environment (`definition`, `theorem`, `principle`, `assumption`, `example`, including `restatable` wrappers of these), in source order, numbered within each file from 1. Only `\begin{...}` that are not commented out are counted. Unnumbered `remark*` instances: none in any of these files. There are also no `principle` environments.

## postrakonto - ranko.tex

1. **Theorem** (restatable `TheoremQualitativeTheoryOfLinearSystemOfEquations`, lines 24–53; inside `\ifSubfilesClassLoaded`, i.e. the repeated copy of the theorem from the Solvability section) — For $m \times n$ $A$ and $m \times t$ $B$, with $G = [A, B]$: if $A$ has an $r$-order submatrix of nonzero determinant but none of order $r+1$, then $AX = B$ is solvable iff $G$ has no $(r+1)$-order submatrix of nonzero determinant; the solution is non-unique if $r < n$ and unique if $r = n$.
2. **Theorem** (line 63) — Same setting: $AX = B$ has a solution iff $G$ lacks a nonzero-determinant $(r+1)$-order submatrix, with the same uniqueness statement.
3. **Definition** (line 400) — The *rank* $\operatorname{rank}(A)$ is the unique nonnegative $r$ such that $A$ has a nonzero-determinant $r$-order submatrix but none of order $r+1$; for $A = 0$, $r = 0$ (the $0$-order determinant is $1$).
4. **Theorem** (line 433) — $\operatorname{rank}([A, AC]) = \operatorname{rank}(A)$ for $m \times n$ $A$ and $n \times t$ $C$.
5. **Theorem** (line 462) — $\operatorname{rank}(A) = \operatorname{rank}(A^{\mathrm{T}})$.
6. **Theorem** (line 478) — $\operatorname{rank}(AC) \leq \operatorname{rank}(A)$.
7. **Theorem** (line 529) — $\operatorname{rank}(AC) \leq \operatorname{rank}(A)$ and $\operatorname{rank}(AC) \leq \operatorname{rank}(C)$.
8. **Theorem** (line 562) — If $\det(P) \neq 0$ and $\det(Q) \neq 0$, then $\operatorname{rank}(QAP) = \operatorname{rank}(A)$.
9. **Example** (line 622) — For a diagonal-like $D$ with exactly $r$ nonzero diagonal entries $[D]_{i_k,i_k}$: $\operatorname{rank}(D) = r$.
10. **Definition** (line 831) — The *Tiānyī symbol* (tianyi) is $\infty$, with $\infty \neq x$, $\infty > x$, $x < \infty$ for every integer $x$, and $\infty = \infty$.
11. **Definition** (line 870) — The *pivot* $\operatorname{pivot}(A; i)$ of row $i$: $\infty$ if row $i$ is all zero, otherwise the first column index $k_i$ with $[A]_{i,k_i} \neq 0$ and $[A]_{i,j} = 0$ for $j < k_i$.
12. **Example** (line 932) — Examples of REF matrices (with marked non-tianyi pivots) and of matrices that are not REF.
13. **Theorem** (line 987) — Row additions can turn any $A$ into some REF matrix $B$.
14. **Example** (line 1122) — On several matrices, row additions are used to turn them into REF.
15. **Example** (line 1184) — Working a concrete $5 \times 6$ matrix $G$ into REF by adding rows $2,\dots,5$ to row 1 etc.
16. **Theorem** (line 1281) — Adding $s$ times equation $p$ to equation $q$ (leaving the others) gives a system with exactly the same solutions.
17. **Theorem** (line 1721) — For a system reduced by equation additions to a REF-type form: if $b'_{r+1} \neq 0$ it is unsolvable; if $b'_{r+1} = 0$ it is solvable, uniquely if $r = n$ and non-uniquely if $r < n$.
18. **Theorem** (line 1746) — For a REF matrix $F$ with $r$ nonzero rows: $\operatorname{rank}(F) = r$.
19. **Theorem** (line 1804) — With $G = [A, B]$ reduced by row additions to REF $G'$: the matrix $A'$ of the first $n$ columns is REF and reachable from $A$; $\operatorname{rank}(A) = \operatorname{rank}(A') = r$ and $\operatorname{rank}(G) = \operatorname{rank}(G')$; $[G']_{r+1,n+1} \neq 0$ corresponds to $\operatorname{rank}(G) > \operatorname{rank}(A)$, and $[G']_{r+1,n+1} = 0$ (or absent) to $\operatorname{rank}(G) = \operatorname{rank}(A)$.
20. **Theorem** (line 1998) — For $G = [A, B]$: if $\operatorname{rank}(G) = \operatorname{rank}(A)$, then $AX = B$ is solvable (non-uniquely if $\operatorname{rank}(A) < n$, uniquely if $= n$); if $\operatorname{rank}(G) > \operatorname{rank}(A)$, it is unsolvable ($\operatorname{rank}(G) < \operatorname{rank}(A)$ is impossible).
21. **Example** (line 2036) — Solving a concrete $5 \times 5$ system by Cramer's formula, computing five $5$-square determinants.
22. **Example** (line 2156) — For the parametric $3$-equation system in $k$: determine when it is solvable, when it is not, and solve it (e.g. for $k = 1$: $x = 1 - c$, $y = c$).
23. **Definition** (line 2351) — *SREF* (special row-echelon form): pivots are finite and increasing for $i \leq r$, infinite beyond $r$, and every entry above a pivot is $0$.
24. **Example** (line 2389) — A $2 \times 3$ matrix $G$ that is neither REF nor SREF, made REF (actually SREF) by a row addition.
25. **Theorem** (line 2431) — Row additions turn any $A$ into some SREF $D$.
26. **Theorem** (line 2499) — For $G = [A, B]$, row additions turn $G$ into REF $G'$ whose first $n$ columns form an SREF matrix $A'$.
27. **Theorem** (line 2782) — Cramer: for the $n \times n$ system $AX = B$, if $\det(A) \neq 0$ then $x_i = \det(A\{i,B\})/\det(A)$ uniquely; if $\det(A) = 0$ then it is unsolvable or has non-unique solutions.
28. **Theorem** (line 3131) — Two REF matrices $B$, $C$ related both ways by $P$, $Q$ ($B = PC$, $C = QB$) have the same number $r$ of nonzero rows and the same pivots $k_i = k'_i$.
29. **Theorem** (line 3399) — Same for SREF $B$, $C$, plus: row $i$ of $B$ is $[B]_{i,k_i}/[C]_{i,k_i}$ times row $i$ of $C$.
30. **Definition** (line 3586) — *RREF* (reduced row-echelon form): like SREF, with each pivot entry equal to $1$.
31. **Theorem** (line 3632) — Row additions and row multiplications (never by $0$) turn any $A$ into some RREF $D$.
32. **Example** (line 3667) — An SREF $G_2$ that is not RREF, made RREF $G_3$ by multiplying rows by $1/2$ and $-1$.
33. **Example** (line 3692) — A proof that row additions alone cannot turn the SREF $A = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$ into an RREF (determinant would change sign).
34. **Theorem** (line 3727) — Two RREF matrices $B$, $B'$ related both ways by $P$, $Q$ must be equal.
35. **Theorem** (line 3794) — The RREF matrix obtained from $A$ is unique.

## postrakonto - rezultantoj.tex

1. **Assumption** (restatable `AssumptionResultant`, lines 15–32) — Standing assumption for the section: $n$, $m$ are nonnegative integers with $m + n \geq 1$; $f(x) = a_0 x^n + \dots + a_n$, $g(x) = b_0 x^m + \dots + b_m$, with $a_k = 0$ for $k < 0$ or $k > n$ and $b_k = 0$ for $k < 0$ or $k > m$.
2. **Definition** (line 34) — The *Sylvester matrix* $S(f,g;n,m)$ is the $(m+n)$-square matrix with $[S]_{i,j} = a_{i-j}$ for $j \leq m$ and $b_{i-(j-m)}$ for $j > m$; its determinant is the *resultant* of $f$, $g$.
3. **Example** (line 54) — The explicit Sylvester matrix for $n = 2$, $m = 5$.
4. **Example** (line 83) — For $m = n = 1$: $f(x) = a_0x + a_1$, $g(x) = b_0x + b_1$, $S(f,g;1,1) = \begin{bmatrix} a_0 & b_0 \\ a_1 & b_1 \end{bmatrix}$, $\det = a_0b_1 - b_0a_1$.
5. **Example** (line 103, `emp:morniszero`) — For $n = 0$: $f(x) = a_0$, $S(f,g;0,m) = a_0 I_m$, $\det = a_0^m$; dually for $m = 0$, $S(f,g;n,0) = b_0 I_n$, $\det = b_0^n$.
6. **Example** (line 124) — If $a_0 = 0 = b_0$, then row 1 of $S(f,g;n,m)$ is all zero, so $\det(S) = 0$.
7. **Theorem** (line 192, `thm:necessary-condition-for-the-existence-of-a-common-root`) — If $f(c) = 0 = g(c)$ for some $c$, then $\det(S(f,g;n,m)) = 0$.
8. **Theorem** (line 203) — With $C_{m+n} = [1, x, \dots, x^{m+n-1}]$ and $Y$ a column, writing $u$, $v$ from $Y$: (1) $[C_{m+n}S]_{1,j} = f(x)x^{m-j}$ for $j \leq m$ and $g(x)x^{n-(j-m)}$ for $j > m$; (2) $[C_{m+n}SY]_{1,1} = f(x)u(x) + g(x)v(x)$; (3) the coefficients of $f u + g v$ are the entries of $SY$.
9. **Theorem** (line 435) — There is a column $P \neq 0$ with $[AP]_{i,1} = \det(A)$ for $i = n$ and $0$ otherwise.
10. **Theorem** (line 483, `thm:resultant-Bézout`) — (1) There exist polynomials $u$, $v$ with $f u + g v = \det(S(f,g;n,m))$ (a constant); (2) if $f$ and $g$ have a common root $c$, then $\det(S) = 0$.
11. **Theorem** (line 668, `thm:resultant-swap`) — (1) $S(g,f;m,n)$ has its columns obtained from those of $S(f,g;n,m)$ by a cyclic shift; (2) $\det(S(g,f;m,n)) = (-1)^{mn}\det(S(f,g;n,m))$.
12. **Theorem** (line 736, `thm:resultant-recursive`) — For $h(x) = f(x)(x - t)$: $\det(S(h,g;n+1,m)) = \det(S(f,g;n,m))\,g(t)$, and $\det(S(g,h;m,n+1)) = (-1)^m \det(S(g,f;m,n))\,g(t)$.
13. **Theorem** (line 884) — If $f(x) = a_0(x - x_1)\dots(x - x_n)$, then $\det(S(f,g;n,m)) = a_0^m g(x_1)\dots g(x_n)$; if $g(x) = b_0(x - y_1)\dots(x - y_m)$, then $\det(S) = (-1)^{mn} b_0^n f(y_1)\dots f(y_m)$.
14. **Theorem** (line 938) — (1) A common root implies $\det(S) = 0$; (2) conversely, if $\det(S) = 0$ then $a_0 = 0 = b_0$, or (when $a_0 \neq 0$ or $b_0 \neq 0$) $f$ and $g$ have a common root.
15. **Theorem** (line 1012) — For $m \geq n$ and $p(x) = g(x) + f(x)q(x)$: $\det(S(f,p;n,m)) = \det(S(f,g;n,m))$ and $\det(S(p,f;m,n)) = \det(S(g,f;m,n))$.
16. **Example** (line 1147) — Computing $\det(S)$ for $G(x) = g(x)$ written with $c_k = b_{k-1}$ (a shifted indexing), concluding $\det(S(f,G)) = (-1)^{md} b_0^d \det(S(f,g;n,m))$.
17. **Example** (line 1251) — With $F$, $G$ indexed in reverse ($c_\ell = a_{n-\ell}$, $d_\ell = b_{m-\ell}$), showing the Sylvester determinant only changes by $(-1)^{mn}$.
18. **Definition** (line 1482) — The *derivative* $\mathrm{D}f(x) = \sum_{i=0}^{n-1} (n-i)a_i x^{n-1-i}$ of a polynomial.
19. **Example** (line 1498) — $\mathrm{D}(ax^2 + bx + c) = 2ax + b$.
20. **Example** (line 1503) — $\mathrm{D}(c x^i) = i c x^{i-1}$ ($i \geq 1$), and $\mathrm{D}(c x^0) = 0$.
21. **Theorem** (line 1513) — $\mathrm{D}\sum c_k f_k = \sum c_k \mathrm{D}f_k$ (linearity).
22. **Theorem** (line 1590) — Product rule: $\mathrm{D}(fg) = (\mathrm{D}f)g + f(\mathrm{D}g)$.
23. **Theorem** (line 1743) — Generalized product rule for $\mathrm{D}(f_1 f_2 \dots f_r)$.
24. **Theorem** (line 1825) — (1) If $f(x) = (x - c)q(x)$, then $\mathrm{D}f(c) = q(c)$; (2) for $f(x) = a_0\prod(x - x_i)$ and $L_i(x) = \prod_{j \neq i}(x_i - x_j)$, a formula for $\mathrm{D}f(x)$ in terms of the $L_i$.
25. **Theorem** (line 1898) — Division with remainder: $f(x) = (x - c)q(x) + f(c)$, with $\deg q = n - 1$ when $n \geq 1$ and $a_0 \neq 0$.
26. **Theorem** (line 1992) — Factor theorem: $f(x) = (x - d)p(x) \Rightarrow f(d) = 0$; conversely $f(c) = 0 \Rightarrow f(x) = (x - c)q(x)$ with $\deg q = n - 1$.
27. **Theorem** (line 2022, `eq:Viète`) — $\prod_{i=1}^n (x + w_i) = x^n + \sum_k x^{n-k}\sum_{\ell_1 < \dots < \ell_k} w_{\ell_1}\dots w_{\ell_k}$.
28. **Theorem** (line 2199) — For $f(x) = a_0\prod(x - x_i)$: (1) coefficients in terms of elementary symmetric sums, $b_k = (-1)^k a_0 \sum x_{\ell_1}\dots x_{\ell_k}$; (2) if $a_0 \neq 0$, $\deg f = n$; (3) $c$ among the $x_i$ implies $f(c) = 0$, and conversely (if $a_0 \neq 0$) $d$ not among them implies $f(d) \neq 0$.
29. **Example** (line 2333) — Solving the two quadratic equations in $x$, $y$ ($11x^2 - 2xy - 44y^2 - x + 26y - 32 = 0$ etc.) by elimination, e.g. yielding $x = -5$, $y = -2$.
30. **Example** (line 2530) — Eliminating $t$ from $x = (1 + 8t - t^2)/(1 + t^2)$, $y = 4t/(1 + t^2)$ to get a relation between $x$, $y$ (with $(x,y) \neq (-1,0)$).
31. **Example** (line 2747) — For $c^2 + c = 1$, computing $c^4 - c^2 + 2c + 1$ via resultants, getting $v(c) = y = 2$.
32. **Definition** (line 2815) — *Root*: $c$ with $f(c) = 0$; *multiple root*: $c$ with $f(c) = 0$ and $\mathrm{D}f(c) = 0$.
33. **Example** (line 2827) — For a quadratic with discriminant $0$, the double root $r = -b/(2a)$ satisfies $f(r) = 0 = \mathrm{D}f(r)$, hence is a multiple root in the new sense.
34. **Example** (line 2852) — The zero polynomial: every number is a (multiple) root; a nonzero constant: no roots; a linear $ax + b$: root $-b/a$ but no multiple root.
35. **Theorem** (line 2871) — $c$ is a multiple root iff $f(x) = (x - c)^2 s(x)$ for some $s$; conversely $f(x) = (x - d)^2 u(x)$ makes $d$ a multiple root.
36. **Definition** (line 3045) — The *discriminant*: $0$ for the zero polynomial, $c^{-2}$ for a nonzero constant $c$, and $(-1)^{n(n-1)/2}\det(T(f;n))$ otherwise.
37. **Theorem** (line 3068) — For $f(x) = a_0\prod(x - x_i)$ with $a_0 \neq 0$: discriminant $= a_0^{2n-2}\prod_{i<k}(x_k - x_i)^2 = (-1)^{n(n-1)/2}\det(T(f;n))$; the resultant $\det(S(f,\mathrm{D}f;n,n-1))$ relates to it; (3) for real $x_i$ the discriminant is nonnegative.
38. **Example** (line 3113) — Relating the discriminant $b^2 - 4ac$ of a quadratic to the book's definition.
39. **Example** (line 3146) — Computing the discriminant of $f(x) = a_0 x^n + a_{n-1}x + a_n$, obtaining $(-1)^{n(n-1)/2} a_0^{n-2}(n^n a_0 a_n^{n-1} + (1-n)^{n-1}a_{n-1}^n)$.
40. **Theorem** (line 3567) — For $f$, $g$ with roots $x_i$, $y_j$: (1) $h(x;z,r) = g(z - rx)$ has resultant $a_0^m b_0^n \prod_{i,j}(z - (y_j + r x_i))$ with roots $y_j + r x_i$; (2) $p(x;z) = x^m g(z/x)$ gives $a_0^m b_0^n \prod(z - x_i y_j)$ with roots $x_i y_j$; (3) $q(x;z) = g(zx)$ gives $(-1)^{mn} a_n^m b_0^n \prod(z - y_j/x_i)$ with roots $y_j/x_i$.
41. **Example** (line 3692) — For $f = x^2 - x - 1$ and $g = x^2 + x + 1$, finding the polynomials with roots $y_j - x_i$ and $x_i y_j$.
42. **Theorem** (line 3975) — For $r(x;z) = u(x)z - v(x)$ with $u(x_i) \neq 0$: $\det(S(f,r;n,m)) = a_0^m (\prod u(x_i)) \prod (z - v(x_i)/u(x_i))$, an $n$-degree polynomial with roots $v(x_i)/u(x_i)$.
43. **Example** (line 4052) — With $u(x) = x$, $v(x) = 1$: the resultant is $(-1)^n z^n f(1/z)$.

## postrakonto - diversajxoj.tex

1. **Example** (line 10) — For diagonal $D$ with entries $d_i$: $\det(A + D) = \det(D) + \sum_k \sum_{j_1<\dots<j_k} \det(A\submat{j_1,\dots,j_k}{j_1,\dots,j_k}) \det(D(\dots)) + \det(A)$.
2. **Example** (line 313) — Specializing to $xI_n$: $\det(xI_n + A) = x^n + \sum_{k=1}^n x^{n-k} \sum_{j_1<\dots<j_k} \det(A\submat{j_1,\dots,j_k}{j_1,\dots,j_k})$.
3. **Example** (line 415, `emp:sum-of-principal-minors-of-AB-and-that-of-BA`) — For $m \geq n$, $A$ ($m \times n$), $B$ ($n \times m$) and $k \leq n$: the sum of $k$-principal minors of $AB$ equals that of $BA$ (via Binet–Cauchy).
4. **Example** (line 466) — For the same $A$, $B$ and a number $x$: $\det(xI_m + AB)$ expands in terms of the principal minors of $AB$ (hence equals $\det(xI_n + BA)$).
5. **Example** (line 576) — For $C$ with $[C]_{i,j} = 1 + a_ib_i$ ($i = j$) and $a_ib_j$ otherwise: $\det(C) = 1 + b_1a_1 + \dots + b_ma_m$.
6. **Example** (line 868) — With powers $A^m$ defined recursively, by induction: $(kA)^m = k^m A^m$, $\det(A^m) = (\det A)^m$, $(A^m)^{\mathrm{T}} = (A^{\mathrm{T}})^m$, $\operatorname{adj}(A^m) = (\operatorname{adj} A)^m$ (the last three left as exercises).
7. **Example** (line 939) — $\det(xA + B) = \sum d_k x^{n-k}$ with $d_0 = \det(A)$, $d_n = \det(B)$, for $n$-square $A$, $B$; proved by induction (the $d_k$ are the mixed terms).
8. **Example** (line 1159) — Expanding $\det(xI - A) = \sum c_k x^{n-k}$ with $c_0 = 1$, $c_n = (-1)^n\det(A)$, using $\operatorname{adj}(xI - A)$; specifically $c_k = (-1)^k \sum_{j_1<\dots<j_k} \det(A\submat{j_1,\dots,j_k}{j_1,\dots,j_k})$ and $c_n = (-1)^n \det(A)$.
9. **Theorem** (line 1378) — (1) $\det(xI - A) = \sum c_k x^{n-k}$ with $c_0 = 1$, $c_n = (-1)^n\det(A)$, $c_k = (-1)^k\sum \det(A\submat{j_1,\dots,j_k}{j_1,\dots,j_k})$; (2) $\operatorname{adj}(-A) = c_0 A^{n-1} + \dots + c_{n-1}I$ and $\operatorname{adj}(A) = (-1)^{n-1}\operatorname{adj}(-A)$; (3) Cayley–Hamilton: $c_0 A^n + c_1 A^{n-1} + \dots + c_n I = 0$.
10. **Example** (line 1423) — Verifying the $n = 2$ case: $\det(xI - A) = x^2 - (a+d)x + (ad - cb)$, matching the formulas for $c_k$, and (3).
11. **Example** (line 1592) — Expanding $\det(A)$ along row $i$ and applying it to antisymmetric $A$, deriving $\sum_{k \neq i}(-1)^{i-1+k+\rho(i,k)}[A]_{i,k}\operatorname{pf}(A({i,k}|{i,k})) = (-1)^{\rho(j,i)}\operatorname{pf}(A({i,j}|{i,j}))\operatorname{pf}(A)$.
12. **Theorem** (line 2088) — For $2m$-square antisymmetric $A$ and $i \neq k, \ell$: $\det(A({i,k}|{i,\ell})) = \operatorname{pf}(A({i,k}|{i,k}))\operatorname{pf}(A({i,\ell}|{i,\ell}))$, and $\det(A(i|\ell)) = (-1)^{\rho(i,j)}(-1)^{i+j}\operatorname{pf}(A({i,j}|{i,j}))\operatorname{pf}(A)$ for $i \neq j$ (and $0$ for $i = j$).
13. **Example** (line 2124) — For $(2m-1)$-square antisymmetric $A$ embedded in $B$: $(-1)^{j+i}\det(A(j|i)) = (-1)^i \operatorname{pf}(A(i|i)) \cdot (-1)^j \operatorname{pf}(A(j|j))$; hence with $[X]_{i,1} = (-1)^i \operatorname{pf}(A(i|i))$, $\operatorname{adj}(A) = X X^{\mathrm{T}}$.
14. **Example** (line 2167) — For $2m$-square antisymmetric $A$: $\operatorname{pf}(A^{\mathrm{T}}\operatorname{adj}(A)A) = \operatorname{pf}(\operatorname{adj}(A))\det(A)$, and $\operatorname{pf}(\operatorname{adj}(A)) = (-1)^m (\det A)^{m-1}\operatorname{pf}(A) = (-1)^m(\operatorname{pf} A)^{2m-1}$.
15. **Example** (line 2200) — For an operation $\mathrm{D}$ with $\mathrm{D}(a+b) = \mathrm{D}a + \mathrm{D}b$ and $\mathrm{D}(ab) = \mathrm{D}(a)b + a\mathrm{D}(b)$: deriving the product/power rules, and finally $\mathrm{D}(\det(A)) = \operatorname{tr}(\operatorname{adj}(A)\mathrm{D}_{\mathrm{c}}(A))$.
16. **Example** (line 2661) — Computing $\mathrm{D}(\operatorname{pf}(A))$ for antisymmetric $A$ by induction on $n$, obtaining $\mathrm{D}(\operatorname{pf}(A)) = \sum_{i<j}(-1)^{i+j-1}\mathrm{D}([A]_{i,j})\operatorname{pf}(A({i,j}|{i,j}))$.
17. **Example** (line 2914) — Properties of the trace: $\operatorname{tr}(A+B)$, $\operatorname{tr}(kA)$, $\operatorname{tr}(AB) = \operatorname{tr}(BA)$ etc., with a counterexample showing $\operatorname{tr}(AB) \neq \operatorname{tr}(A)\operatorname{tr}(B)$ ($\operatorname{tr}(AB) = 0$ while $\operatorname{tr}(A) = 1 = \operatorname{tr}(B)$).
18. **Example** (line 3031) — For $n$-square $A$: there is $n$-square $B$ with $AB = \det(A)I_n = BA$ (taking $B = \operatorname{adj}(A)$, or constructing one when $\operatorname{adj}(A) = 0$).
19. **Example** (line 3229) — For the complex Hermitian $A$ with $[A]_{k,\ell} = k + \mathrm{i}\ell$ ($k < \ell$) etc.: computing $\det$ for $n = 2$, $3$, and showing $\det(A) \neq 0$ for all $n$ (e.g. $\det(Q) = 1 + \mathrm{i}$ for the transformed $Q$).
20. **Example** (line 3858) — For the companion-type $T(f;n)$ of a polynomial, verifying the relation $\Delta(0,b,c) = b^2 = b^2 \Delta(b,c)$ for $n = 2$, etc. (discriminant recursion).
21. **Example** (line 4037) — For $f = a_0\prod(x - x_i)$, $g_1$, $g_2$: multiplicativity of the Sylvester determinant, $\det(S(f_1f_2, g; p+q, r)) = \det(S(f_1,g;p,r))\det(S(f_2,g;q,r))$.
22. **Example** (line 4143) — For $f$, $g$ with nonzero leading coefficients: expressing the discriminant as $\det(S(fg, \mathrm{D}(fg); m+n, m+n-1)) = (-1)^{mn}(\det S(f,g;n,m))^2 \det(S(f,\mathrm{D}f;n,n-1))$, and the final product $(-1)^{n(n-1)/2}\det(T(f;n)) \cdot (-1)^{m(m-1)/2}\det(T(g;m))$.
23. **Example** (line 4240) — For $g \circ f$ (composition): the derivative rule $\mathrm{D}(g \circ f)(x) = (\mathrm{D}g)(f(x)) \cdot \mathrm{D}f(x)$.
24. **Example** (line 4320) — For $f = a_0\prod(x - x_i)$ and $L_i(x) = \prod_{j \neq i}(x - x_i)$: the Lagrange-style relation $\sum_{0 \leq k < \ell} a_k s_{\ell-k} + \ell a_\ell = 0$ (power-sum identities).
25. **Theorem** [Newton 公式] (line 4485) — With $c_k$ the elementary symmetric polynomials and $s_k$ the power sums: $\sum_{0 \leq k < \ell}(-1)^k c_k s_{\ell-k} + (-1)^\ell \ell c_\ell = 0$ for every nonnegative $\ell$.
26. **Example** (line 4517) — Using Newton's formula to express power sums $s_m$ in terms of the $c_k$, and verifying $(-1)^{\ell-1}\det(B')/1 = \det(B')$.
27. **Theorem** (line 4671) — With $P_\ell$, $Q_\ell$ built from $i$ and $s_{i-(j-1)}$ etc.: $c_\ell = \det(P_\ell)/\ell!$ and $s_\ell = \det(Q_\ell)$.

No unnumbered remarks.

Verified counts (non-commented `\begin`, `restatable` wrappers counted as their underlying kind):
- `postrakonto - ranko.tex`: 35 (Theorem 21, Definition 5, Example 9)
- `postrakonto - rezultantoj.tex`: 43 (Assumption 1, Definition 4, Theorem 21, Example 17)
- `postrakonto - diversajxoj.tex`: 27 (Theorem 4, Example 23)

**Total: 105** (Theorem 46, Definition 9, Example 49, Assumption 1).

Notes: the one `restatable{assumption}` (the standing assumption) and the one `restatable{theorem}` in ranko (inside `\ifSubfilesClassLoaded`) are counted as Assumption / Theorem, following the convention of the sibling notes. Excluded: three commented-out `example` blocks in diversajxoj (lines 682–754, 756–866, 1549–1590) and one inside the `comment` environment after `\end{document}` (lines 4718–4956); the `restatable` in ranko is not commented out.

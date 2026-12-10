# A. Main front chapters inventory

Every numbered environment, in source order, numbered by its position among all numbered environments of the chapter (definitions and examples included). `restatable{theorem}` / `restatable{definition}` wrappers count as Theorem / Definition. No unnumbered `remark*` instances occur in any of the four files.

## determinanto - antauxkondicxoj.tex

1. **Example** — From the list \(1,\dots,10\) with entries \(2,6,8\) removed, expresses the position \(f(x)\) of \(x\) in the new list: first piecewise, then as \(f(x) = x - (\rho(x,2)+\rho(x,6)+\rho(x,8))\), checking all six reorderings of the sum.
2. **Definition** [\(\rho\)-记号] — Defines \(\rho(i,j) = 0\) for \(i<j\), \(\rho(i,j) = 1\) for \(i \geq j\).
3. **Theorem** [缺项定位] (locating missing items) — After deleting positions \(i_1,\dots,i_k\) from \(1,\dots,n\), the position of a remaining entry \(x\) is \(f(x) = x - (\rho(x,i_1)+\dots+\rho(x,i_k))\).
4. **Definition** [排列] — A permutation of \(n\) distinct letters is any ordered list \(a_{i_1},\dots,a_{i_n}\) of them.
5. **Theorem** — For a permutation \(i_1,\dots,i_n\) of \(1,\dots,n\): \(\rho(i_n,i_1)+\dots+\rho(i_n,i_{n-1}) = i_n - 1\) (equivalently \(i_n - (\dots) = 1\)).
6. **Definition** [符号记号] — Defines \(\operatorname{sgn}(x) = 1, 0, -1\) according as \(x>0\), \(x=0\), \(x<0\).
7. **Definition** [整数文字列的符号] — For an integer list \(c_1,\dots,c_n\), defines its sign \(s(c_1,\dots,c_n) = \prod_{1 \leq i<j \leq n} \operatorname{sgn}(c_j - c_i)\).
8. **Theorem** — For a permutation \(c_1,\dots,c_n\) of distinct integers, \(s(c_1,\dots,c_n) = (-1)^{\tau(c_1,\dots,c_n)}\), where \(\tau\) is the number of inversions.

## determinanto - determinantoj.tex

1. **Definition** [阵] — Defines an \(m \times n\) matrix, its size, rows, columns and \((i,j)\)-entry, square/n-level matrices, integer/rational/real/number matrices, and equality of matrices.
2. **Theorem** — Equality of matrices: \(A=A\), and if \(A=C\) and \(B=C\) then \(B=A\).
3. **Definition** [转置] — Defines the transpose \(A^{\mathrm{T}}\) of an \(m \times n\) matrix by \([A^{\mathrm{T}}]_{i,j} = [A]_{j,i}\).
4. **Example** — Computes the transpose of a general \(m \times n\) matrix as an \(n \times m\) matrix; rows of \(A^{\mathrm{T}}\) correspond to columns of \(A\), and interchanging rows and columns gives \(A^{\mathrm{T}}\).
5. **Theorem** — \((A^{\mathrm{T}})^{\mathrm{T}} = A\).
6. **Definition** [子阵, 1] — Defines the submatrix \(A({i_1,\dots,i_s}|{j_1,\dots,j_t})\) obtained by deleting rows \(i_1,\dots,i_s\) and columns \(j_1,\dots,j_t\).
7. **Example** — For a \(3 \times 4\) matrix computes \(A({1}|{2})\), \(A({2,3}|{4})\) and \(A({3,1}|{4,2}) = A({1,3}|{2,4})\).
8. **Definition** [子阵, 2] — Defines the selected-rows-and-columns submatrix \(A\submat{i_1,\dots,i_s}{j_1,\dots,j_t}\), keeping the original order.
9. **Example** — Computes \(A\submat{2}{3}=[8]\), \(A\submat{1}{1,3}=[1,7]\), \(A\submat{3,1}{4,2}=A\submat{1,3}{2,4}\); stresses that order matters, so \(A\submat{3,1}{4,2} \neq \begin{bmatrix} [A]_{3,4} & [A]_{3,2} \\ [A]_{1,4} & [A]_{1,2} \end{bmatrix}\).
10. **Definition** [阵的加法] — Defines \([A+B]_{i,j} = [A]_{i,j} + [B]_{i,j}\) for same-size matrices.
11. **Example** — Adds \(\begin{bmatrix}1&3&5\\2&4&6\end{bmatrix}\) and \(\begin{bmatrix}7&8&9\\10&11&12\end{bmatrix}\), obtaining \(\begin{bmatrix}8&11&14\\12&15&18\end{bmatrix}\).
12. **Definition** [阵的数乘] — Defines \([kA]_{i,j} = k[A]_{i,j}\).
13. **Example** — Computes \(7A\) for \(A=\begin{bmatrix}1&3&5\\2&4&6\end{bmatrix}\), getting \(\begin{bmatrix}7&21&35\\14&28&42\end{bmatrix}\).
14. **Definition** [行列式] (restatable `DefinitionDeterminants`) — Defines \(\det(A) = [A]_{1,1}\) for \(n=1\), and \(\det(A) = \sum_{i=1}^{n} (-1)^{i+1} [A]_{i,1} \det(A(i|1))\) for \(n \geq 2\), recursively.
15. **Example** — For a \(1\)-level matrix, \(\det([a]) = [A]_{1,1} = a\).
16. **Example** — For \(A=\begin{bmatrix}a&c\\b&d\end{bmatrix}\), the definition yields \(\det(A) = ad - bc\), with a diagonal-rule figure.
17. **Example** — For a \(3\)-level matrix, expands \(\det(A)\) into the six signed terms, with a figure; derives the \(3 \times 3\) formula.
18. **Example** (labelled `emp:DetOfSquareMatrixOfSize4`) — For a \(4\)-level matrix, expands \(\det(A)\) recursively into 24 signed terms, with a figure; notes the general \(n \geq 4\) formula is not worth memorising.
19. **Theorem** (restatable `TheoremExpansionAboutAnyColumn`) — Expansion about any column: \(\det(A) = \sum_{i=1}^{n} (-1)^{i+j} [A]_{i,j} \det(A(i|j))\) for \(1 \leq j \leq n\).
20. **Theorem** (restatable `TheoremLaplace`) — Generalised Laplace expansion along columns \(j_1<\dots<j_k\): \(\det(A) = \sum_{i_1<\dots<i_k} \det\!\left(A\submat{i_1,\dots,i_k}{j_1,\dots,j_k}\right) (-1)^{i_1+\dots+i_k+j_1+\dots+j_k} \det(A({i_1,\dots,i_k}|{j_1,\dots,j_k}))\).
21. **Example** — Computes the determinant of a \(4\)-level matrix by Laplace expansion along columns \(1,2\), obtaining \(1\).
22. **Example** — For a \(4\)-level matrix with columns \(a,a',a,a'\) (etc.), computes \(\det(A)\) by expanding along columns \(1,2\) in two ways and gets \(0\).
23. **Theorem** (restatable `TheoremFullExpansion`) — Full expansion: for distinct \(j_1,\dots,j_n\), \(\det(A) = \sum_{i_1,\dots,i_n\ \text{distinct}} s(i_1,\dots,i_n)\, s(j_1,\dots,j_n)\, [A]_{i_1,j_1}\dots[A]_{i_n,j_n}\); in particular with \(j_p=p\), since \(s(1,\dots,n)=1\).
24. **Example** — Applies the full expansion to a \(1\)-level matrix, recovering \(\det(A) = [A]_{1,1}\).
25. **Example** — Applies it to a \(2\)-level matrix with the two index pairs \((1,2)\), \((2,1)\) and signs \(s(1,2)=1\), \(s(2,1)=-1\).
26. **Example** — Applies it to a \(3\)-level matrix, listing the six permutations and their signs.
27. **Example** — Applies it to a \(4\)-level matrix, listing the 24 permutations, agreeing with the earlier recursive computation.
28. **Definition** — Defines the matrix \([c_1, c_2, \dots, c_n]\) formed from \(n\) column matrices \(c_1,\dots,c_n\) (each \(m \times 1\)), with entries \(\left[\begin{bmatrix}c_1&\cdots&c_n\end{bmatrix}\right]_{i,j} = [c_j]_{i,1}\).
29. **Example** — Builds a matrix from four given columns \(c_1,c_2,c_3,c_4\).
30. **Theorem** — For columns: \([c_1,\dots,c_n] + [d_1,\dots,d_n] = [c_1+d_1,\dots,c_n+d_n]\) and \(k[c_1,\dots,c_n] = [kc_1,\dots,kc_n]\).
31. **Example** — Computes \(\det[c_1,c_2,c_3]\) for specific columns, getting the determinant of \(\begin{bmatrix}1&4&8\\2&6&5\\3&9&7\end{bmatrix}\).
32. **Definition** — Defines the matrix \(\begin{bmatrix} r_1 \\ \vdots \\ r_m \end{bmatrix}\) formed from \(m\) row matrices \(r_1,\dots,r_m\) (each \(1 \times n\)).
33. **Theorem** — Analogous to the column case: row-stacked matrices add entrywise, and scalar multiplication acts on each row.
34. **Theorem** (restatable `TheoremColumnSwapAndSign`) — If \(A=[a_1,\dots,a_n]\) and \(\ell_1,\dots,\ell_n\) is a permutation of \(1,\dots,n\), then \(\det[a_{\ell_1},\dots,a_{\ell_n}] = s(\ell_1,\dots,\ell_n) \det(A)\).
35. **Example** — For \(a_1=\begin{bmatrix}1\\2\\3\end{bmatrix}\), \(a_2=\begin{bmatrix}4\\6\\9\end{bmatrix}\), \(a_3=\begin{bmatrix}8\\5\\7\end{bmatrix}\), computes \(\det[a_1,a_2,a_3] = -1\) via the diagonal rule, matching \(-\det(A)\).
36. **Example** — For a \(4\)-level matrix with repeated columns \(a_3 = a_1\), uses the column-swap sign rule to get \(\det(A) = -\det(A)\), hence \(\det(A)=0\).

## determinanto - ecoj de determinantoj.tex

1. **Definition** [\(\delta\)-记号] — Defines \(\delta(i,j) = 0\) if \(i \neq j\), \(1\) if \(i=j\).
2. **Definition** [单位阵] — Defines the \(n\)-level identity matrix \(I_n\) by \([I_n]_{i,j} = \delta(i,j)\); writes \(I\) when the size is not stressed.
3. **Example** — Identity matrices of levels \(1,2,3\); in general \(I_n\) has \(n\) ones and \(n^2-n\) zeros, the ones where row and column indices coincide.
4. **Theorem** — An \(n \times 1\) matrix can be written, in exactly one way, as a sum of scalar multiples of the columns of \(I_n\).
5. **Example** — Writes \(x = \begin{bmatrix}6\\2\\8\end{bmatrix}\) as \(6e_1 + 2e_2 + 8e_3\) (columns of \(I_3\)).
6. **Theorem** — A \(1 \times n\) matrix can be written, in exactly one way, as a sum of scalar multiples of the rows of \(I_n\).
7. **Theorem** [规范性] (normalisation) — The determinant of the identity matrix is \(1\).
8. **Theorem** (restatable `TheoremExpansionAboutAnyColumn`) — Restates expansion about any column (subfile fix: \(\det(A) = \sum_{i=1}^{n} (-1)^{i+j} [A]_{i,j} \det(A(i|j))\)).
9. **Theorem** [多线性] (multilinearity) — The determinant is multilinear as a function of the columns.
10. **Theorem** [交错性] (alternation) — If a square matrix has two equal columns, its determinant is \(0\).
11. **Theorem** [反称性] (antisymmetry) — Swapping columns \(p\) and \(q\) (\(p<q\)) changes the sign of the determinant.
12. **Theorem** (restatable `TheoremDetIsUniquelyDeterminedByItsProperties`) — If \(f\) is multilinear and alternating in columns, then \(f(A) = f(I)\det(A)\); if moreover \(f(I)=1\), \(f\) is the determinant.
13. **Theorem** — If \(f\) satisfies normalisation, column multilinearity and column alternation, then \(f\) is the determinant function.
14. **Definition** — Defines a "determinant function" on \(n\)-level matrices as a function satisfying normalisation, multilinearity and alternation.
15. **Theorem** (restatable `TheoremExpansionAboutRowOne`) — Expansion about row \(1\): \(\det(A) = \sum_{j=1}^{n} (-1)^{1+j} [A]_{1,j} \det(A(1|j))\).
16. **Theorem** — \(\det(A^{\mathrm{T}}) = \det(A)\).
17. **Theorem** (restatable `TheoremExpansionAboutAnyRow`) — Expansion about any row: \(\det(A) = \sum_{j=1}^{n} (-1)^{i+j} [A]_{i,j} \det(A(i|j))\).
18. **Theorem** [多线性] (multilinearity) — The determinant is multilinear as a function of the rows.
19. **Theorem** [交错性] (alternation) — If a square matrix has two equal rows, its determinant is \(0\).
20. **Theorem** [反称性] (antisymmetry) — Swapping rows \(p\) and \(q\) (\(p<q\)) changes the sign of the determinant.
21. **Theorem** — If \(f\) is row-multilinear and row-alternating, then \(f(A) = f(I)\det(A)\); in particular if \(f(I)=1\), \(f\) is the determinant.
22. **Theorem** — If \(f\) satisfies normalisation, row multilinearity and row alternation, then \(f\) is the determinant function.
23. **Definition** — Defines a "determinant function" using the row versions of normalisation, multilinearity and alternation.
24. **Theorem** — Laplace expansion along rows: \(\det(A) = \sum_{j_1<\dots<j_k} \det\!\left(A\submat{i_1,\dots,i_k}{j_1,\dots,j_k}\right) (-1)^{\sum i + \sum j} \det(A({i_1,\dots,i_k}|{j_1,\dots,j_k}))\).
25. **Theorem** — Full expansion with fixed rows \(i_1,\dots,i_n\): \(\det(A) = \sum_{j_1,\dots,j_n\ \text{distinct}} s(i_1,\dots,i_n)\, s(j_1,\dots,j_n)\, [A]_{i_1,j_1}\dots[A]_{i_n,j_n}\).
26. **Theorem** — Row version of the column-swap sign rule: \(\det\begin{bmatrix} a_{\ell_1} \\ \vdots \\ a_{\ell_n} \end{bmatrix} = s(\ell_1,\dots,\ell_n) \det(A)\).

## determinanto - matrica multipliko.tex

1. **Definition** — Defines the product \(AB\) of an \(m \times s\) matrix \(A\) and an \(s \times n\) matrix \(B\) by \([AB]_{i,j} = \sum_{k=1}^{s} [A]_{i,k} [B]_{k,j}\).
2. **Example** — Multiplies \(A=\begin{bmatrix}3&2\\10&7\end{bmatrix}\) and \(B=\begin{bmatrix}5&4\\11&9\end{bmatrix}\), obtaining \(AB=\begin{bmatrix}37&30\\127&103\end{bmatrix}\) and \(BA=\begin{bmatrix}55&38\\123&85\end{bmatrix}\): even same-size products need not commute.
3. **Example** — Two nonzero matrices \(A=\begin{bmatrix}0&0\\1&0\end{bmatrix}\), \(B=\begin{bmatrix}0&0\\0&1\end{bmatrix}\) with \(AB=0\).
4. **Theorem** — Matrix multiplication properties: (1) associativity \((AB)C = A(BC)\); (2) \((A+D)B = AB+DB\); (3) \(A(B+G) = AB+AG\); (4) \(I_m A = A = A I_s\); (5) \((xA)B = x(AB) = A(xB)\).
5. **Theorem** — If \(A=[a_1,\dots,a_n]\), then \(BA = [Ba_1,\dots,Ba_n]\).
6. **Theorem** — If \(A=[a_1,\dots,a_n]\) and \(X\) is \(n \times 1\), then \(AX = [X]_{1,1} a_1 + \dots + [X]_{n,1} a_n\).
7. **Theorem** [Binet--Cauchy 公式, 青春版] — For \(n\)-level matrices \(A\), \(B\): \(\det(BA) = \det(B)\det(A)\).
8. **Example** — Checks \(\det(BA) = \det(B)\det(A)\) numerically on two \(2\)-level matrices.
9. **Theorem** (restatable `TheoremExpansionAboutAnyColumn`) — Restates expansion about any column (subfile fix).
10. **Theorem** (restatable `TheoremExpansionAboutAnyRow`) — Restates expansion about any row (subfile fix).
11. **Theorem** — If \(k \neq j\) then \(\sum_{\ell=1}^{n} (-1)^{\ell+k} [A]_{\ell,j} \det(A(\ell|k)) = 0\); similarly \(\sum_{s=1}^{n} (-1)^{k+s} [A]_{i,s} \det(A(k|s)) = 0\) when \(i \neq k\).
12. **Example** — Illustrates the previous theorem with \(A=\begin{bmatrix}1&4&8\\2&6&5\\3&9&7\end{bmatrix}\), verifying \(-3[A]_{1,j} + 44[A]_{2,j} - 28[A]_{3,j} = 0\) for \(j=2,3\).
13. **Theorem** — The adjugate-sum identity: \(\sum_{\ell=1}^{n} (-1)^{\ell+k} \det(A(\ell|k))\,[A]_{\ell,j} = \det(A)\,\delta(k,j)\), and the row analogue \(\sum_{s=1}^{n} [A]_{i,s}(-1)^{k+s}\det(A(k|s)) = \det(A)\,\delta(i,k)\).
14. **Definition** [古伴] (adjugate, classical adjoint) — Defines \(\operatorname{adj}(A)\) by \([\operatorname{adj}(A)]_{i,j} = (-1)^{j+i} \det(A(j|i))\).
15. **Example** — Computes the adjugate of \(A=\begin{bmatrix}1&4&8\\2&6&5\\3&9&7\end{bmatrix}\) from nine \(2\)-level determinants.
16. **Theorem** — \(\operatorname{adj}(A)\,A = \det(A)\,I = A\operatorname{adj}(A)\).
17. **Example** — For the same \(A\) (of determinant \(1\)), verifies \(\operatorname{adj}(A)\,A = 1I = A\operatorname{adj}(A)\).
18. **Theorem** — If \(\det(A) \neq 0\), then \(B = (\det(A))^{-1}\operatorname{adj}(A)\) satisfies \(BA = I = AB\).

---

Notes.

- Per-file counts (numbered environments): `determinanto - antauxkondicxoj.tex` 8 (Example 1, Definition 4, Theorem 3); `determinanto - determinantoj.tex` 36 (Definition 9, Theorem 8, Example 19); `determinanto - ecoj de determinantoj.tex` 26 (Definition 4, Theorem 20, Example 2); `determinanto - matrica multipliko.tex` 18 (Definition 2, Theorem 10, Example 6). Total 88.
- Non-commented literal `\begin{definition|theorem|principle|assumption|example}` occurrences: 8 + 31 + 22 + 16 = 77. The remaining 11 are `restatable` wrappers (5 + 4 + 2), counted as Theorem/Definition as in the sibling notes.
- `restatable` instances: in `determinanto - determinantoj.tex` all 5 are unconditional; in `determinanto - ecoj de determinantoj.tex` and `determinanto - matrica multipliko.tex` the repeated ones sit inside `\ifSubfilesClassLoaded{...}` (typeset only when the file is compiled as a subfile, otherwise the saved theorem is reused). They are not commented out, so they are listed.
- Commented-out `\begin{...}` excluded: `determinanto - determinantoj.tex` line 227 (`example`); `determinanto - ecoj de determinantoj.tex` line 968 (`definition`).

# B. Main matter (back) inventory

Every numbered environment (`definition`, `theorem`, `principle`, `assumption`, `example`, including `restatable` wrappers of these), in source order, numbered by its position among all numbered environments of the chapter (definitions and examples included). Unnumbered `remark*` instances: none in any of these files.

## determinanto - SdLE 1.tex

1. **Example** — Chicken-and-rabbit puzzle: \(x_1 + x_2 = 35\), \(2x_1 + 4x_2 = 94\); \((23, 12)\) is a non-zero solution, \((12, 23)\) is not.
2. **Example** — The system \(x_1 + 2x_2 + 3x_3 = 0\), \(4x_1 + 5x_2 + 6x_3 = 0\): for each \(k\), \((k, -2k, k)\) is a solution, zero when \(k = 0\).
3. **Example** — Rewrites a \(2 \times 2\) system as the matrix equation \(A X = B\), verifies the solution \(C = \begin{bmatrix} 23 \\ 12 \end{bmatrix}\), and shows \(D = \begin{bmatrix} 12 \\ 23 \end{bmatrix}\) is not a solution.
4. **Example** — Rewrites the homogeneous \(2 \times 3\) system as a matrix equation and verifies \(C = k \begin{bmatrix} 1 \\ -2 \\ 1 \end{bmatrix}\).
5. **Theorem** [Cramer 公式, 1] — If \(\det {(A)} \neq 0\), the system \(A X = B\) has the unique solution \(X = (\det {(A)})^{-1} \operatorname{adj} {(A)}\,B\).
6. **Example** — The one-variable equation \(a x = b\) (\(a \neq 0\)) is the \(1 \times 1\) special case of Cramer's formula.
7. **Example** — Applies Cramer's formula to the \(2 \times 2\) system with \(A = \begin{bmatrix} 1 & 1 \\ 2 & 4 \end{bmatrix}\), \(B = \begin{bmatrix} 35 \\ 94 \end{bmatrix}\), obtaining \(X = \begin{bmatrix} 23 \\ 12 \end{bmatrix}\).
8. **Theorem** [Cramer 公式, 2] — If \(\det {(A)} \neq 0\), then \(x_i = \frac{\det {(A \{i, B\})}}{\det {(A)}}\) for \(i = 1\), \(2\), \(\dots\), \(n\), where \(A \{i, B\}\) replaces column \(i\) of \(A\) by \(B\).
9. **Example** — Writes out the \(2 \times 2\) case of Cramer's formula: \(x_1 = \frac{b_1 a_{2,2} - b_2 a_{1,2}}{a_{1,1} a_{2,2} - a_{2,1} a_{1,2}}\), \(x_2 = \frac{a_{1,1} b_2 - a_{2,1} b_1}{a_{1,1} a_{2,2} - a_{2,1} a_{1,2}}\).
10. **Example** — Solves \(x_1 + x_2 = 35\), \(2x_1 + 4x_2 = 94\) by the formula, getting \(x_1 = 23\), \(x_2 = 12\).

## determinanto - SdLE 2.tex

1. **Example** — For \(A = \begin{bmatrix} 1 & 1 \\ -1 & -1 \end{bmatrix}\) (\(\det {(A)} = 0\)): when \(b = -1\) the system has several solutions; when \(b = 0\) it has none.
2. **Theorem** — If \(\det {(A)} \neq 0\), then for every \(B\) there is a \(C\) with \(A C = B\).
3. **Theorem** — Conversely, if \(A C = B\) is solvable for every \(B\), then \(\det {(A)} \neq 0\) (if \(\det {(A)} = 0\), some \(B\) is unsolvable).
4. **Theorem** — Given \(A C = B\): (1) if \(A X = 0\) has only the zero solution, then \(A X = B\) has a unique solution; (2) if a non-zero \(D\) has \(A D = 0\), then the solution is not unique.
5. **Theorem** — If \(A X = 0\) has a non-zero solution, then \(\det {(A)} = 0\) (if \(\det {(A)} \neq 0\), only the zero solution).
6. **Theorem** — If \(\det {(A)} = 0\), then \(A X = 0\) has a non-zero solution (if only the zero solution, then \(\det {(A)} \neq 0\)).
7. **Example** — If \(A\) is the zero \(5\)-level matrix, then \(A S = 0\) for every non-zero \(5 \times 1\) matrix \(S\).
8. **Example** — With \(\det {(A)} = 0\), \(A \neq 0\) and \(\operatorname{adj} {(A)} \neq 0\), a non-zero column of the adjugate gives a non-zero solution of \(A X = 0\).
9. **Example** — With \(\det {(A)} = 0\), \(A \neq 0\) but \(\operatorname{adj} {(A)} = 0\): uses an \(r\)-level submatrix with non-zero determinant and the adjugate of an \((r+1)\)-level submatrix \(E\) to build a non-zero \(W\) with \(A W = 0\) (illustrated with \(r = 2\) and a \(5\)-level \(M\)).
10. **Theorem** — Summary: if \(A\) is \(n\)-level, then when \(\det {(A)} \neq 0\), \(A X = B\) has a unique solution; when \(\det {(A)} = 0\), it either has no solution or more than one.

## determinanto - SdLE 3.tex

1. **Theorem** — For \(A\) of size \(m \times n\) and \(A C = B\): (1) if \(A X = 0\) has only the zero solution, then \(A X = B\) has a unique solution; (2) if a non-zero \(D\) has \(A D = 0\), the solution is not unique.
2. **Theorem** — If \(A\) has no submatrix of size \(r+1\) with non-zero determinant, then for every \(s > r\) it has no submatrix of size \(s\) with non-zero determinant.
3. **Theorem** — There is a unique non-negative integer \(r\) such that \(A\) has a submatrix of size \(r\) with non-zero determinant but none of size \(r+1\).
4. **Theorem** [\(0\) 的作用] — Inserting a row of \(0\) into \(A\) (and \(B\)) below row \(k\), giving \(\underbar{A}\), \(\underbar{B}\): (1) \(A C = B\) implies \(\underbar{A} C = \underbar{B}\); (2) conversely; (3)–(4) the maximal size \(r\) of a submatrix with non-zero determinant is preserved in both directions.
5. **Theorem** — If \(A\) has a submatrix of size \(r\) with non-zero determinant but none of size \(r+1\), and \(r < n\), then \(A X = 0\) has a non-zero solution.
6. **Theorem** — If \(A\) has a submatrix of size \(n\) with non-zero determinant, then \(A X = 0\) has only the zero solution.
7. **Theorem** — Summary: with \(A\) having maximal non-vanishing minor size \(r\): (1) if \(r < n\), \(A X = 0\) has a non-zero solution; (2) if \(r = n\), only the zero solution.
8. **Theorem** — If \(A X = B\) is solvable and \(A\) has maximal non-vanishing minor size \(r\): (1) if \(r < n\) the solution is not unique; (2) if \(r = n\) it is unique.
9. **Theorem** [TheoremNecessityForConsistency] — If \(A C = B\) and \(G = [A, B]\), then there is a non-negative \(r\) such that \(A\) (and \(G\)) has a submatrix of size \(r\) with non-zero determinant but \(G\) (and \(A\)) has none of size \(r+1\).
10. **Theorem** — Adding \(x\) times column \(p\) of \(A\) to column \(q\) (or a multiple of row \(p\) to row \(q\)) leaves the determinant unchanged: \(\det {(L)} = \det {(A)}\).
11. **Theorem** — If \(A \neq 0\) has maximal non-vanishing minor size \(r\), then for every row index \(p\) there are \(d_{p,1}, \dots, d_{p,r}\) with \([A]_{p,q} = \sum_{s=1}^{r} [A]_{i_s,q} d_{p,s}\) for all \(q\).
12. **Theorem** [TheoremLinearCombinationOfRows] — Same statement in row-vector form: each row \(a_p\) equals \(\sum_{s=1}^{r} d_{p,s} a_{i_s}\).
13. **Example** — A \(4 \times 6\) matrix \(A\) with a \(3\)-level submatrix of non-zero determinant but no \(4\)-level one; every row is a linear combination of the first three rows, and of the first four.
14. **Theorem** — Converse (sufficiency): if \(A\) has a non-vanishing \(r\)-minor but \(G = [A, B]\) has no non-vanishing \((r+1)\)-minor, then \(A X = B\) is solvable.
15. **Theorem** [TheoremQualitativeTheoryOfLinearSystemOfEquations] — If \(A\) has maximal non-vanishing minor size \(r\): (1) if \(G\) has no non-vanishing \((r+1)\)-minor, \(A X = B\) is solvable (non-unique if \(r < n\), unique if \(r = n\)); (2) if \(G\) has a non-vanishing \((r+1)\)-minor, it is unsolvable.
16. **Theorem** — For \(U\) of size \(r \times n\) with \(r < n\) and non-vanishing \(r\)-minor \(T\): (1) a \(C\) with free parameters \(c_{j_{r+1}}, \dots, c_{j_n}\) satisfies \(U C = V\); (2) every solution \(D\) of \(U D = V\) has that form.
17. **Theorem** — Unified formula for all solutions of \(U X = V\) when \(r \leq n\): \(x_{j_k} = \frac{\det {(T\{k, V\})}}{\det {(T)}} + \sum_{r < \ell \leq n} c_{j_\ell} \frac{-\det {(T\{k, u_{j_\ell}\})}}{\det {(T)}}\) for \(k \leq r\), and \(x_{j_k} = c_{j_k}\) for \(k > r\), with \(c_{j_{r+1}}, \dots, c_{j_n}\) arbitrary.
18. **Theorem** — Final summary: with \(A\) maximal minor size \(r\) and \(G\) maximal minor size \(s\), \(s = r\) or \(s > r\); \(s > r\) iff unsolvable; \(s = r\) iff solvable (unique iff \(r = n\)); when \(s = r\), gives the complete solution formula via \(U X = V\), where \(U = A\submat{i_1,\dots,i_r}{1,\dots,n}\), \(V = B\submat{i_1,\dots,i_r}{1}\), \(x_{j_k} = \frac{\det {(T\{k, V\})}}{\det {(T)}} + \sum_{r < \ell \leq n} c_{j_\ell} \frac{-\det {(T\{k, u_{j_\ell}\})}}{\det {(T)}}\) for \(k \leq r\) and \(x_{j_k} = c_{j_k}\) for \(k > r\).
## determinanto - BC.tex

1. **Theorem** [Binet--Cauchy 公式] — For \(A\) of size \(m \times n\) and \(B\) of size \(n \times m\): (1) if \(n > m\), \(\det {(B A)} = 0\); (2) if \(n \leq m\), \(\det {(B A)} = \sum_{1 \leq j_1 < \dots < j_n \leq m} \det {(B\submat{1,\dots,n}{j_1,\dots,j_n})} \det {(A\submat{j_1,\dots,j_n}{1,\dots,n})}\); in particular \(\det {(B A)} = \det {(B)} \det {(A)}\) when \(n = m\).
2. **Example** — For \(A = \begin{bmatrix} 1 & 3 & 5 \\ 2 & 4 & 6 \end{bmatrix}\), \(B = \begin{bmatrix} 7 & 10 \\ 8 & 11 \\ 9 & 12 \end{bmatrix}\): direct computation gives \(\det {(B A)} = 0 = \det {(A B)}\) and the formula reproduces \(\det {(A B)} = 36\).
3. **Example** — For \(A = \begin{bmatrix} 3 & 2 \\ 10 & 7 \end{bmatrix}\), \(B = \begin{bmatrix} 5 & 4 \\ 11 & 9 \end{bmatrix}\): \(A B \neq B A\) but \(\det {(A B)} = 1 = \det {(B A)}\), as predicted by \(\det {(A B)} = \det {(A)} \det {(B)} = \det {(B A)}\).
4. **Theorem** [TheoremFullExpansion] — Full expansion: \(\det {(A)} = \sum_{i_1, \dots, i_n} s(i_1, \dots, i_n) s(j_1, \dots, j_n) [A]_{i_1,j_1} \dots [A]_{i_n,j_n}\) over distinct \(i_1, \dots, i_n\), for any distinct \(j_1, \dots, j_n\).
5. **Theorem** [TheoremColumnSwapAndSign] — If \(A = [a_1, \dots, a_n]\) and \(\ell_1, \dots, \ell_n\) are distinct, then \(\det {[a_{\ell_1}, \dots, a_{\ell_n}]} = s(\ell_1, \dots, \ell_n) \det {(A)}\).
6. **Theorem** — For an \(n \times m\) matrix \(C\) (\(m \geq n\)) with distinct chosen columns \(k_1, \dots, k_n\) and \(j_1, \dots, j_n\) their increasing rearrangement: \(\det {[c_{k_1}, \dots, c_{k_n}]} = s(k_1, \dots, k_n) \det {[c_{j_1}, \dots, c_{j_n}]}\).
7. **Theorem** — For \(D\) of size \(m \times n\) (\(m \geq n\)) and \(i_1 < \dots < i_n\): \(\det {(D\submat{i_1,\dots,i_n}{1,\dots,n})} = \sum_{k} s(k_1, \dots, k_n) [D]_{k_1,1} \dots [D]_{k_n,n}\), summed over permutations \(k\) of \(i_1, \dots, i_n\).
8. **Theorem** — If \(f(k_1, \dots, k_n) = 0\) whenever two indices coincide, then \(\sum_{k_1,\dots,k_n} f = \sum_{\text{distinct } k} f = \sum_{1 \leq j_1 < \dots < j_n \leq m} \sum_{k \text{ permutation of } j} f(k_1, \dots, k_n)\).

## determinanto - diversajxoj.tex

1. **Example** — Prove \(\det {(k A)} = k^n \det {(A)}\) for an \(n\)-level \(A\) and a number \(k\).
2. **Definition** [行列式] — Recursive definition of \(\det {(A)}\): \([A]_{1,1}\) if \(n = 1\), and \(\sum_{i=1}^{n} (-1)^{i+1} [A]_{i,1} \det {(A(i|1))}\) if \(n \geq 2\).
3. **Definition** — Block-matrix notation: \(\begin{bmatrix} A & C \\ B & D \end{bmatrix}\) denotes the \((m+n) \times (s+t)\) matrix \(M\) assembled from \(A\) (\(m \times s\)), \(B\) (\(n \times s\)), \(C\) (\(m \times t\)), \(D\) (\(n \times t\)).
4. **Example** — Prove \(\det {\begin{bmatrix} A & C \\ 0 & D \end{bmatrix}} = \det {(A)} \det {(D)}\) for \(n\)-level \(A\), \(t\)-level \(D\), \(n \times t\) \(C\), and the \(t \times n\) zero matrix in the lower-left corner.

## determinanto - la lasta leciono.tex

(No numbered environments.)

---

Verified non-commented counts: SdLE 1: 10 (8 examples, 2 theorems); SdLE 2: 10 (4 examples, 6 theorems); SdLE 3: 18 (1 example, 17 theorems, of which 3 are `restatable`); BC: 8 (2 examples, 6 theorems, of which 3 are `restatable`); diversajxoj: 4 (2 examples, 2 definitions, of which 1 is a `restatable`); la lasta leciono: 0. Total: 50.

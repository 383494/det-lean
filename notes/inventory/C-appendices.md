# C. Appendices inventory

Every numbered environment, in source order, numbered by its position among all numbered environments of the chapter (definitions and examples included). Unnumbered `remark*` instances: none in either file.

## duvariablaj polinomoj de grado du.tex

1. **Theorem** — No [rational] number has square equal to \(2\).
2. **Definition** — Defines a complex number as an ordered pair of symbols \(a + \mathrm{i} b\) (\(a\), \(b\) real, \(\mathrm{i}\) not real), equality of such expressions, and shorthand notations (\(a\) for \(a + \mathrm{i} 0\), \(\mathrm{i} b\) for \(0 + \mathrm{i} b\), \(a - \mathrm{i} b\), \(a \pm \mathrm{i}\), etc.).
3. **Example** — Computes sum and product of \(2 + \mathrm{i} 5\) and \(3 + \mathrm{i} 7\): sum \(5 + \mathrm{i} 12\), product \(-29 + \mathrm{i} 29\).
4. **Example** — Computes \(\mathrm{i} \cdot \mathrm{i} = (0 + \mathrm{i} 1)(0 + \mathrm{i} 1) = -1\).
5. **Theorem** — Complex addition and multiplication satisfy closure, associativity, commutativity, identities \(0\) and \(1\), additive inverses, multiplicative inverses \(\operatorname{rec}{(x)}\) for \(x \neq 0\), and distributivity (11 properties).
6. **Definition** — For \(y = c + \mathrm{i} d\) (\(c\), \(d\) real), defines the opposite \(-y = -c + \mathrm{i}(-d)\) and, for \(y \neq 0\), the reciprocal \(\operatorname{rec}{(y)} = \frac{c}{c^2+d^2} + \mathrm{i}\frac{-d}{c^2+d^2}\).
7. **Definition** — Defines difference \(x - y = x + (-y)\) and, for \(y \neq 0\), quotient \(\frac{x}{y} = x \cdot \operatorname{rec}{(y)}\).
8. **Example** — Computes difference and quotient of \(2 + \mathrm{i} 5\) and \(3 + \mathrm{i} 7\) (difference \(-1 - \mathrm{i} 2\)).
9. **Definition** — For a natural number \(m\), defines the \(m\)-th power \(x^m = 1\) if \(m = 0\), \(x^{m-1} x\) if \(m \geq 1\).
10. **Definition** — For \(x \neq 0\) and integer \(m\): if \(m \geq 0\), \(x^m\) is already defined; if \(m < 0\), \(x^m = (\operatorname{rec}{(x)})^{-m}\).
11. **Theorem** — Cancellation laws for complex addition and multiplication: \(x + y = x + z\) or \(y + x = z + x\) implies \(y = z\); for \(x \neq 0\), \(x y = x z\) or \(y x = z x\) implies \(y = z\).
12. **Theorem** — For every complex \(x\), \(0x = 0 = x0\).
13. **Theorem** — For any complex \(x\), \(y\), \((-x)(-y) = x y\).
14. **Theorem** — No order relation on the complex numbers is compatible with their multiplication.
15. **Theorem** — For every complex \(z\) there is a complex \(w\) with \(w^2 = z\) (complex square roots exist).
16. **Example** — Finds square roots of \(5 + \mathrm{i} 12\): solving \(a^2 - b^2 = 5\), \(2ab = 12\) yields \((a^2+b^2)^2 = 13^2\), so \(w = \pm(3 + \mathrm{i} 2)\).
17. **Theorem** — For complex \(a_0, a_1, a_2\) with \(a_0 \neq 0\), there is a complex \(z\) with \(a_0 z^2 + a_1 z + a_2 = 0\).
18. **Theorem** — A polynomial of degree \(n \leq 2\) with complex coefficients factors as \(p(x) = a_0 (x - x_1)\dots(x - x_n)\) for complex \(x_1,\dots,x_n\).
19. **Definition** — Defines the determinant of a \(3 \times 3\) matrix \((a_{i,j})\) as \(a_{1,1}a_{2,2}a_{3,3} + a_{1,2}a_{2,3}a_{3,1} + a_{1,3}a_{2,1}a_{3,2} - a_{1,1}a_{2,3}a_{3,2} - a_{1,2}a_{2,1}a_{3,3} - a_{1,3}a_{2,2}a_{3,1}\).
20. **Example** — Computes \(\det\begin{bmatrix} a & b & c \\ c & a & b \\ b & c & a \end{bmatrix} = a^3 + b^3 + c^3 - 3abc\).
21. **Theorem** — For \(a \neq 0\), \(ax^2 + 2bx = \frac{(ax+b)^2 - b^2}{a}\); in particular \(x^2 + 2bx = (x+b)^2 - b^2\).
22. **Theorem** — \(a^3 \pm b^3 = (a \pm b)(a^2 \mp ab + b^2)\).
23. **Theorem** — With \(\omega = (-1 + \mathrm{i}\sqrt{3})/2\): \(\omega^2 + \omega = -1\) and \(\omega^3 = 1\).
24. **Theorem** — \(a^3 \pm 3a^2 b + 3ab^2 \pm b^3 = (a \pm b)^3\).
25. **Theorem** — \(a^3 + b^3 + c^3 - 3abc = (a+b+c)(a^2+b^2+c^2-ab-bc-ca) = (a+b+c)(a+\omega b+\omega^2 c)(a+\omega^2 b+\omega c)\).
26. **Theorem** — \(x^3 - 3bcx - (b^3+c^3) = (x-(b+c))(x-(\omega b+\omega^2 c))(x-(\omega^2 b+\omega c))\).
27. **Theorem** — For every complex \(z\) there is a complex \(w\) with \(w^3 = z\) (complex cube roots exist).
28. **Theorem** — A polynomial of degree \(n \leq 3\) with complex coefficients factors as \(p(x) = a_0 (x - x_1)\dots(x - x_n)\).
29. **Theorem** — For \(f(x,y) = Ax^2 + 2Bxy + Cy^2 + 2Dx + 2Ey + F\): if all coefficients vanish then \(f(z,w) = 0\) for every pair; conversely if \(f(z,w) = 0\) for every pair then all coefficients vanish.
30. **Theorem** — Two polynomials \(f_1, f_2\) of the form \(A x^2 + 2Bxy + Cy^2 + 2Dx + 2Ey + F\) are equal as functions of \((z,w)\) iff all corresponding coefficients coincide.
31. **Definition** — Defines the discriminant \(\Delta\) of \(f(x,y) = Ax^2 + 2Bxy + Cy^2 + 2Dx + 2Ey + F\) as the determinant \(\begin{vmatrix} A & B & D \\ B & C & E \\ D & E & F \end{vmatrix} = ACF + 2BED - (AE^2 + CD^2 + FB^2)\).
32. **Theorem** — If \(f(x,y) = (a_1 x + a_2 y + a_3)(a_4 x + a_5 y + a_6)\), then its discriminant is \(0\).
33. **Theorem** — If the discriminant of \(f\) is \(0\), then \(f(x,y) = (a_1 x + a_2 y + a_3)(a_4 x + a_5 y + a_6)\) for some complex \(a_1,\dots,a_6\).
34. **Theorem** — The discriminant of \(f\) is \(0\) iff \(f\) is a product of two (complex) polynomials in two variables of degree \({\leq} 1\).
35. **Example** — For \(b(x,y) = 2x^2 + 2xy + y^2 + 2x + 2y + 2\) the discriminant is \(1\), so \(b\) cannot be written as a product of two \({\leq} 1\)-degree polynomials.
36. **Example** — For \(f(x,y) = x^2 + y^2\) the discriminant is \(0\), so it factors into two \({\leq} 1\)-degree factors, but the coefficients cannot all be real.
37. **Example** — Solves the system \(x^2 - y^2 - 4x + 4 = 0\), \(x^2 + y^2 - 2x = 0\) by factoring \(f_1\), obtaining \((1,1)\), \((1,-1)\), \((2,0)\).
38. **Example** (labeled `emp:A0301`) — Attempts the old method on the system \(x^2 + 3y^2 + 2x - 11 = 0\), \(3x^2 - y^2 - 4x - 3 = 0\); computes discriminants \(\Delta_1 = -36\), \(\Delta_2 = 13\) and finds direct factorization fails.
39. **Theorem** — For any complex \(k\), the system \(\eqref{eq:A0301}\) has the same solutions as \(f_1(x,y) + kf_2(x,y) = 0\), \(f_2(x,y) = 0\).
40. **Example** (continues `emp:A0301`) — Solves the previously unsolvable system by choosing \(k\): computes \(\Delta_3 = (k-3)(13k^2 + 32k + 12)\) for \(f_3 = f_1 + k f_2\) and picks \(k = 3\).
41. **Example** — Solves \(x^4 - 2x^3 - 10x^2 + 44x - 48 = 0\) via the system \(-2xy + y^2 + 44x - 10y - 48 = 0\), \(x^2 - y = 0\), tuning \(k\) using the discriminant \(\Delta_3 = -\frac{1}{4}(k+8)(k^2 + 12k + \dots)\).
42. **Theorem** — A polynomial of degree \(n \leq 4\) with complex coefficients factors as \(p(x) = a_0 (x - x_1)\dots(x - x_n)\).
43. **Theorem** [代数基本定理] (Fundamental theorem of algebra) — Every nonconstant polynomial \(p(x) = a_0 x^n + \dots + a_n\) of degree \(n \geq 1\) with complex coefficients factors as \(p(x) = a_0 (x - x_1)\dots(x - x_n)\).

File 1 count: 43 numbered environments (25 Theorem, 7 Definition, 11 Example).

## matematika indukto.tex

1. **Principle** [数学归纳法] (Mathematical induction) — If \(P(n_0)\) holds and \(P(n) \Rightarrow P(n+1)\) for all \(n \geq n_0\), then \(P(n)\) holds for every integer \(n \geq n_0\).
2. **Example** — Proves by induction that \(1 + 3 + \dots + (2n-1) = n^2\) (with basis \(n_0 = 1\) and the induction step).
3. **Example** [缺起始步] (missing base step) — A flawed "proof" by induction of \(1 + 3 + \dots + (2n-1) = n^2 + 1\), illustrating a missing basis step.
4. **Example** [缺递推步] (missing induction step) — A flawed "proof" that any \(n\) numbers \(a_1,\dots,a_n\) are equal, illustrating a bogus induction step.
5. **Example** — With \(a_1 = a_2 = 1\), \(a_n = a_{n-1} + 2a_{n-2}\), proves \(a_n = \frac{2^n - (-1)^n}{3}\), discussing the need for two base cases.
6. **Example** — Defines factors, reducible/irreducible positive integers, and proves by induction that every integer \(> 1\) is a product of irreducibles.
7. **Definition** — For a nonnegative integer \(m\), defines the \(m\)-th power \(x^m = 1\) if \(m = 0\), \(x^{m-1} x\) if \(m \geq 1\).
8. **Example** — Proves by induction on \(m\) that \(1^m = 1\) for every nonnegative \(m\).
9. **Example** — Assuming \(x y = y x\), proves \(y^m x = x y^m\) by induction on \(m\).
10. **Theorem** — For nonnegative \(m\), \(\ell\): \(x^{\ell+m} = x^\ell x^m\), \((x^\ell)^m = x^{\ell m}\), and \((xy)^m = x^m y^m\) when \(xy = yx\).
11. **Theorem** — If \(ux = 1 = xv\), then \(u = v\) (uniqueness of the inverse).
12. **Definition** — For \(x\) with a reciprocal and integer \(m\): if \(m \geq 0\), \(x^m\) is already defined; if \(m < 0\), \(x^m = (\operatorname{rec}{(x)})^{-m}\).
13. **Example** — For \(x = \pm 1\) and negative \(m\), \(\operatorname{rec}{(x)} = x\), so \(x^m = x^{-m}\); hence \(1^n = 1\) for every integer \(n\).
14. **Theorem** — For \(x\), \(y\) with reciprocals and nonnegative \(m\): \(\operatorname{rec}{(\operatorname{rec}{(x)})} = x\); \(\operatorname{rec}{(x^m)} = (\operatorname{rec}{(x)})^m\); \(\operatorname{rec}{(xy)} = \operatorname{rec}{(y)}\operatorname{rec}{(x)}\); and commutativity of \(\operatorname{rec}{(y)}\) under \(zy = yz\) and of the two reciprocals under \(xy = yx\).
15. **Theorem** — For \(x\), \(y\) with reciprocals and integers \(m\), \(\ell\): \(x^{\ell+m} = x^\ell x^m\), \((x^\ell)^m = x^{\ell m}\), \((xy)^m = x^m y^m\) when \(xy = yx\).
16. **Definition** — Defines set, element, empty set, \(a \in A\), membership and set-builder notation \(A = \{x \mid p(x)\}\).
17. **Definition** — Defines ordered pair \((a,b)\) and equality of ordered pairs: \((a,b) = (c,d)\) iff \(a = c\) and \(b = d\).
18. **Example** — Illustrates the sets \(\mathbb{Z}\) and \(\mathbb{N}\) and membership, e.g. \(\mathbb{N} = \{0,1,2,\dots\}\), \(-1 \in \mathbb{Z}\) but \(-1 \notin \mathbb{N}\).
19. **Definition** — For nonempty sets \(S\), \(T\), defines the Cartesian product \(S \times T = \{(s,t) \mid s \in S, t \in T\}\).
20. **Example** — For \(A = \{1,2,3\}\), \(B = \{4,5\}\), computes \(A \times B\) and \(B \times A\), noting equal cardinality \(6\) but different elements.
21. **Definition** — Defines a binary operation \(\circ\) on a nonempty set \(S\): exactly one \(r \in S\) is assigned to each ordered pair \((a,b)\), written \(a \circ b = r\).
22. **Example** — Addition and multiplication are binary operations on \(\mathbb{N}\) and \(\mathbb{Z}\), while subtraction is a binary operation on \(\mathbb{Z}\) but not on \(\mathbb{N}\).
23. **Example** — \((11 - 5) - 2 \neq 11 - (5 - 2)\), showing subtraction is not associative.
24. **Definition** — Defines associativity: \((a \circ b) \circ c = a \circ (b \circ c)\) for all \(a, b, c \in S\).
25. **Theorem** — If \(\circ\) on nonempty \(S\) is associative, then any bracketing of \(a_1 \circ a_2 \circ \dots \circ a_n\) (keeping the order) gives the same result.
26. **Definition** — Defines the left-associated product \([a_1,\dots,a_n]\) recursively: \(a_1\) for \(n=1\), \(a_1 \circ a_2\) for \(n=2\), \([a_1,\dots,a_{n-1}] \circ a_n\) for \(n \geq 3\).
27. **Example** — \(7 - 3 \neq 3 - 7\), showing subtraction is not commutative.
28. **Definition** — Defines commutativity: \(a \circ b = b \circ a\) for all \(a, b \in S\).
29. **Theorem** — If \(\circ\) is associative and commutative, then any bracketing and any reordering of \(a_1,\dots,a_n\) gives the same result.
30. **Example** — On \(\mathbb{Z}\) with \(a \circ b = ab - (a+b)\), \(\circ\) is commutative but not associative: \((1 \circ 0) \circ 0 = 1\) while \(1 \circ (0 \circ 0) = -1\).
31. **Definition** — Defines left distributivity \(a \circ (b \oplus c) = (a \circ b) \oplus (a \circ c)\), right distributivity, and distributivity for two operations on \(S\).
32. **Theorem** — If \(\oplus\) is associative and \(\circ\) distributes on the left over \(\oplus\), then \(b \circ (a_1 \oplus \dots \oplus a_n) = (b \circ a_1) \oplus \dots \oplus (b \circ a_n)\).
33. **Theorem** — If \(\oplus\) is associative and \(\circ\) distributes on the right over \(\oplus\), then \((a_1 \oplus \dots \oplus a_n) \circ b = (a_1 \circ b) \oplus \dots \oplus (a_n \circ b)\).
34. **Theorem** — If \(\oplus\) is associative and \(\circ\) distributes over \(\oplus\) on both sides, then both generalized distributive identities hold simultaneously.

File 2 count: 34 numbered environments (9 Theorem, 1 Principle, 10 Definition, 14 Example).

## Counts

| File | Numbered environments |
| --- | --- |
| duvariablaj polinomoj de grado du.tex | 43 |
| matematika indukto.tex | 34 |
| **Total** | **77** |

Commented-out `\begin{...}` lines excluded: file 1 has 2 theorems (lines 1416, 1425) and 1 example (inside the `comment` block at line 3041); file 2 has 1 example (line 1675). No `assumption` environments occur in either file.

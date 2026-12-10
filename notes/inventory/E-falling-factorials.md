## postrakonto - falling factorials.tex

Per-file index (all numbered environments share one counter in this book, so items are numbered sequentially within this file only), starting at 1. Total numbered environments: 55 (all before the trailing `comment` block at line 4308; the 4 environments inside that block are excluded).

1. **Theorem** — Laws of matrix operations for $a \times b$ matrices: commutativity and associativity of addition, additive identity and inverses, scalar laws, associativity and distributivity of multiplication, $I_a A = A$, $A I_b = A$.
2. **Theorem** — The same laws restated for square matrices of order $s$: addition, scalar multiplication, multiplication, identity $I$.
3. **Theorem** — Consequences for square matrices: cancellation laws for addition, $-(-A) = A$, $A + C = B \iff C = B - A$, $-(A \pm B) = -A \mp B$, $(A - B)C = AC - BC$, $A(B - C) = AB - AC$, $0A = 0 = A0$, $(-A)B = -(AB) = A(-B)$, $(-A)(-B) = AB$.
4. **Definition** — The $m$-th power $A^m$ of an $s$-level matrix for nonnegative $m$: $A^0 = I$, $A^m = A^{m-1}A$ for $m \geq 1$.
5. **Example** — Proof by induction that $I^m = I$ for the identity matrix.
6. **Theorem** — Exponent laws: $A^{\ell+m} = A^\ell A^m$ and $(A^\ell)^m = A^{\ell m}$.
7. **Example** — With $m=2$ and non-commuting $2 \times 2$ matrices, $(AB)^2 \neq A^2 B^2$, showing the commutativity hypothesis is needed.
8. **Theorem** — If $AB = BA$, then $(AB)^m = A^m B^m$.
9. **Theorem** — If a set of $m$ same-order matrices pairwise commute, every product $A_{i_1} \dots A_{i_m}$ equals $A_1 \dots A_m$; the product does not depend on order.
10. **Definition** — The falling factorial $\operatorname{fa}{(x,n;h)}$ for commuting $s$-level matrices $x$, $h$: $\operatorname{fa}{(x,0;h)} = I$, $\operatorname{fa}{(x,n;h)} = \operatorname{fa}{(x,n-1;h)}\,(x-(n-1)h)$ for $n \geq 1$, and $\operatorname{fa}{(x,n;h)} = 0$ for $n < 0$.
11. **Example** — For nonnegative integers, $\operatorname{fa}{(n,n;1)} = n!$ and $n! = n \cdot (n-1)!$.
12. **Theorem** — If $x$, $y$, $h$ commute pairwise, then $(x - ih)(y - jh) = (y - jh)(x - ih)$ for integers $i$, $j$.
13. **Theorem** — Properties of the falling factorial: (1) $\operatorname{fa}{(x,n;h)} = (x-(n-1)h)\operatorname{fa}{(x,n-1;h)}$, (2) $\operatorname{fa}{(x+h,n;h)} = (x+h)\operatorname{fa}{(x,n-1;h)}$, (3) $\operatorname{fa}{(x+h,n;h)} - \operatorname{fa}{(x,n;h)} = n h \operatorname{fa}{(x,n-1;h)}$, (4) the analogous summation identity over $0 \leq i < m$ (with $x=0$ special case), (5) $\operatorname{fa}{(x,n;-h)} = \operatorname{fa}{(x+(n-1)h,n;h)}$, (6) $\operatorname{fa}{(-x,n;h)} = (-1)^n \operatorname{fa}{(x+(n-1)h,n;h)}$ (for $n \neq 0$ where applicable).
14. **Definition** — The binomial coefficient $\dbinom{x}{n}$ for a number $x$ and integer $n$: $\operatorname{fa}{(x,n;1)}/\operatorname{fa}{(n,n;1)}$ for $n \geq 1$, $1$ for $n = 0$, and $0$ for $n \leq -1$.
15. **Theorem** — Properties of binomial coefficients: (1) $\dbinom{x}{n} = \dbinom{x}{n-1}\frac{x-(n-1)}{n}$, … up to (11): $\dbinom{m}{n} = \dbinom{m}{m-n}$; includes $\dbinom{-x}{n} = (-1)^n\dbinom{x+n-1}{n}$, integrality of $\dbinom{m}{n}$, $\dbinom{m}{n} = \frac{m!}{(m-n)!n!}$, hockey-stick sums.
16. **Theorem** — Binomial-type convolution for commuting matrices: $\operatorname{fa}{(x+y,m;h)} = \sum_{0 \leq i \leq m} \dbinom{m}{i} \operatorname{fa}{(x,m-i;h)} \operatorname{fa}{(y,i;h)}$.
17. **Theorem** (Zhū--Vandermonde 恒等式) — For numbers $x$, $y$ and nonnegative $m$: $\dbinom{x+y}{m} = \sum_{0 \leq i \leq m} \dbinom{x}{m-i}\dbinom{y}{i}$.
18. **Theorem** (\(2\)~项式展开) — Binomial expansion for commuting $s$-level matrices: $(x+y)^m = \sum_{0 \leq i \leq m} \dbinom{m}{i} x^{m-i} y^i$.
19. **Example** — Computing $(A+B)^2$ by the binomial formula works exactly when $AB = BA$: the difference from the expansion is $BA - AB$.
20. **Theorem** — In each column of the Yang Hui triangle, entries are nondecreasing: $\dbinom{m}{n} \leq \dbinom{m+1}{n}$.
21. **Theorem** — In each row of the triangle, entries first increase then decrease: for positive $m$, $n$, $\dbinom{m}{n-1} < \dbinom{m}{n}$ if $1 \leq n < (m+1)/2$, equality at $n = (m+1)/2$, decrease after, and $\dbinom{m}{n} = 0$ for $n > m$.
22. **Theorem** — The sum of all nonzero entries in row $m+1$ of the triangle is $2^m$.
23. **Theorem** — Alternating-sum identity $\sum_{0 \leq i < k} (-1)^i \dbinom{x}{i} = (-1)^{k-1}\dbinom{x-1}{k-1}$, hence the alternating row sums of the triangle.
24. **Example** — Proving the convolution identity $\sum_{0 \leq i \leq n} \dbinom{x+i}{i}\dbinom{y+n-i}{n-i} = \dbinom{x+y+n+1}{n}$.
25. **Example** — Computing $\sum_{0 \leq i < k} \frac{(-1)^i}{i+1}\dbinom{x}{i}$, with the special case giving $\frac{1}{n+1}$.
26. **Theorem** — For positive $n$: $\sum_{1 \leq i \leq n} \frac{(-1)^{i-1}}{i}\dbinom{n}{i} = \sum_{1 \leq \ell \leq n} \frac{1}{\ell}$.
27. **Theorem** — The sum of the squares of all nonzero entries in row $m+1$ is $\dbinom{2m}{m}$.
28. **Theorem** — For every positive integer $m$, $\dbinom{2m}{m}/2$ is a positive integer.
29. **Theorem** — For every nonnegative integer $m$, $\dbinom{2m}{m}/(m+1)$ is a positive integer.
30. **Theorem** — With $c_m = \dbinom{2m}{m}/(m+1)$ (Catalan numbers): $c_{m+1} = \sum_{0 \leq i \leq m} c_i c_{m-i}$.
31. **Theorem** — $4^m = \sum_{0 \leq i \leq m} \dbinom{2i}{i}\dbinom{2(m-i)}{m-i}$.
32. **Theorem** — Hockey-stick sums in the triangle: the first $k$ entries of column $n+1$ sum to $\dbinom{k}{n+1}$; the first $k$ nonzero entries sum to $\dbinom{n+k}{n+1}$.
33. **Theorem** — Diagonal sum starting at $\dbinom{m}{0}$: $\sum_{0 \leq j < k} \dbinom{m+j}{j} = \dbinom{m+k}{k-1}$.
34. **Theorem** — Fibonacci identity: the rising diagonal sum $\sum_{0 \leq i \leq m} \dbinom{i}{m-i}$ equals $\frac{1}{\sqrt{5}}\bigl((\frac{1+\sqrt{5}}{2})^{m+1} - (\frac{1-\sqrt{5}}{2})^{m+1}\bigr)$.
35. **Theorem** — $\dbinom{x}{k}\dbinom{k}{n} = \dbinom{x}{n}\dbinom{x-n}{k-n}$.
36. **Theorem** — Weighted descending diagonal sum: $\sum_{1 \leq i \leq m} \frac{m}{i}\dbinom{i}{m-i} = \bigl(\frac{1+\sqrt{5}}{2}\bigr)^m + \bigl(\frac{1-\sqrt{5}}{2}\bigr)^m$.
37. **Theorem** — Convolution $\sum_{0 \leq k \leq m} \dbinom{m}{k}\operatorname{fa}{(x,m-k;h)}\dbinom{k}{n}\operatorname{fa}{(y,k-n;h)} = \dbinom{m}{n}\operatorname{fa}{(x+y,m-n;h)}$.
38. **Theorem** — For the matrix $T(x;h;s)$ with $[T(x;h;s)]_{i,j} = \dbinom{i-1}{j-1}\operatorname{fa}{(x,i-j;h)}$: (1) it is lower triangular, (2) $\det T = 1$, (3) $T(x)T(y) = T(x+y)$, (4) $T(0) = I_s$.
39. **Theorem** — For $P$, $Q$ with $[P]_{i,j} = \dbinom{i-1}{j-1}$, $[Q]_{i,j} = (-1)^{i-j}\dbinom{i-1}{j-1}$: $PQ = QP = I$, $\det P = \det Q = 1$; with $D_{i,j} = (-1)^{j-1}I_{i,j}$, $D^2 = I$ and $Q = DPD$.
40. **Example** — For $P$ with $[P]_{i,j} = \dbinom{i-1}{j-1}$, computing $P P^{\mathrm{T}}$; its entries are binomial coefficients (illustrated for $s = 10$).
41. **Example** — The Pascal-type matrix $P(s;t_0)$ with $[P(s;t_0)]_{i,j} = \dbinom{i-1+t_0}{j-1}$; computing $\det P(s;t_0)$ via Vandermonde, and discussing integrality of entries according to whether $t_0$ is an integer.
42. **Theorem** — For the linear system with binomial coefficients $P(n+1;t_0)U = V$: (1) if all $v_i = 0$ then all $u_i = 0$; (2) if $t_0$ and all $v_i$ are integers, then all $u_i$ are integers.
43. **Theorem** — Newton expansion: any polynomial $f(x) = a_0 + \dots + a_n x^n$ can be written $f(x) = b_0\dbinom{x-x_0}{0} + \dots + b_n\dbinom{x-x_0}{n}$; the coefficients are unique.
44. **Theorem** — If $f(x) = \sum b_i \dbinom{x-x_0}{i}$ has degree $\leq n$ and $f(x_0+i_0+i)$ is an integer for $i = 0, \dots, n$, then $f(x_0+m)$ is an integer for every integer $m$ (in particular $f(\ell)$ is an integer for every integer $\ell$ when $x_0$ is an integer).
45. **Theorem** — Summation of Newton series: for $g(x) = \sum b_i \dbinom{x-x_0}{i+1}$, $g(x+1)-g(x) = f(x)$ and $\sum_{0 \leq i < m} f(i) = g(m)-g(0)$ (i.e. $g(m)$ when $x_0 = 0$).
46. **Definition** — The difference $\increment f(x) = f(x+1)-f(x)$ of a polynomial and the $k$-th difference $\increment^k f(x)$ ($\increment^0 f = f$, $\increment^k f = \increment(\increment^{k-1} f)$).
47. **Example** — Computing the successive differences of $f(x) = x^3$: $\increment f$, $\increment^2 f$, $\increment^3 f = 6$, $\increment^4 f = 0$, and $\increment^k f = 0$ for $k > 4$.
48. **Example** — Differences of binomial coefficients: $\increment\dbinom{x}{n} = \dbinom{x}{n-1}$, and generally $\increment^k\dbinom{x}{n} = \dbinom{x}{n-k}$.
49. **Example** — Differences of $f(x) = \sum b_i\dbinom{x}{i}$: generally $\increment^k f(x) = \sum_{k \leq i \leq n} b_i\dbinom{x}{i-k}$ for $k \leq n$, and $0$ for $k > n$.
50. **Theorem** — $\increment^k f(x) = \sum_{0 \leq i \leq k} (-1)^i \dbinom{k}{i} f(x+k-i)$.
51. **Theorem** — Newton's formula: if $f$ has degree $\leq n$, then $f(x) = f(0)\dbinom{x}{0} + \increment f(0)\dbinom{x}{1} + \dots + \increment^n f(0)\dbinom{x}{n}$.
52. **Example** — Computing $\sum_{0 \leq i < m} (a-i)(b-i)$ with $f(x) = (a-x)(b-x)$; in the case $a=b=n$ it gives $n(n+1)(2n+1)/6$.
53. **Theorem** — If $f(x) = \sum a_i x^i$ has degree $\leq n$ and vanishes at $n+1$ distinct points $x_0, \dots, x_n$, then all $a_i = 0$.
54. **Theorem** — If $f(x) = \sum a_i x^i$, $g(x) = \sum b_i x^i$ with $n \geq m \geq 0$ agree at $n+1$ distinct points, then $a_i = b_i$ for $0 \leq i \leq m$ and $a_i = 0$ for $m < i \leq n$.
55. **Theorem** — $\sum_{0 \leq i \leq m} (-1)^i \dbinom{x}{i}\dbinom{x}{m-i}$ equals $(-1)^{m/2}\dbinom{x}{m/2}$ when $m$ is even and $0$ when $m$ is odd; for $x = m$ this gives the alternating sum of squares of binomial coefficients.

Unnumbered remarks: no `remark*` environment occurs anywhere in this file (expository remarks are given as plain prose starting with 注意).

# The sharp threshold for threefold sumsets of four-element sets

**Theorem.** For a positive integer $q$, let $F_q(s)$ be the number of four-element subsets $A$ of $\{1,\ldots,q\}$ such that $3A=\{a+b+c:a,b,c\in A\}$ has cardinality $s$. Summands may repeat. For every $q\ge16$, each of $F_q(20),F_q(19),F_q(16)$ is strictly larger than every $F_q(s)$ with $s\notin\{20,19,16\}$. This fails at $q=15$. Thus $q_0(3,4)=16$.

This settles the $(h,k)=(3,4)$ case of the threshold question of Saad A. Awan, Steven J. Miller, Linh Nguyen, Steven Senger and Elvis Wong. They proved the eventual frequency ordering, proposed 16 as the sharp threshold, and reported a check through 50. The proof below needs just three interval lengths. Its other finite calculation examines 84 candidate shapes before discarding nonprimitive ones. [Original paper, §5.2, Question 1 (arXiv:2611.07303v2)](https://arxiv.org/html/2611.07303v2#S5.SS2)

## 1. Two collision planes force primitive diameter at most 9

Translate $A$ to $\{0,x,y,d\}$ with $0<x<y<d$. The 20 formal triple sums are indexed by multiplicities $u=(u_0,u_1,u_2,u_3)$ of total 3. Two sums agree when their difference $r=u-v$ satisfies $r_1 x+r_2 y+r_3 d=0$. This is a collision plane in $(x,y,d)$.

With no collision the sumset has size 20. Suppose all collision differences are parallel. Take a primitive integer generator $r$ of their common direction, write $r=r^+-r^-$ with disjoint nonnegative parts, and let $t$ be the sum of the entries in either part. These sums are equal since the entries of $r$ sum to zero. We have $t\le3$. Also $t\ne1$, because that would equate two distinct elements of $A$. Thus $t=2$ or $3$.

Only the differences $\pm r$ can occur, since $2t>3$. Each unordered colliding pair is uniquely $\{r^++w,r^-+w\}$ with $w$ a nonnegative four-vector of total $3-t$. These pairs are disjoint: three equal sums would give three distinct collinear multiplicity vectors and a difference of magnitude at least two primitive steps. There are four choices for $w$ if $t=2$, and one if $t=3$. Removing the duplicates gives size 16 or 19, respectively.

Consequently an **exceptional** size $s\notin\{20,19,16\}$ requires two independent collision differences. Dropping the zeroth coordinate preserves independence since it is determined by the other three. Write the resulting normals as $p=(a,b,c)$ and $p'=(a',b',c')$. Their cross product is a nonzero integer vector parallel to $(x,y,d)$. Its last coordinate is $ab'-a'b$, necessarily nonzero because $d>0$. If $(X,Y,D)=(x,y,d)/\gcd(x,y,d)$, the cross product is an integer multiple of this primitive vector. In particular $D\le |ab'-a'b|$.

To bound this determinant, note that $(a,b)$ is the difference of two points of the triangle with vertices $(0,0),(3,0),(0,3)$. Its difference hexagon has vertices

$$
(3,0),\ (3,-3),\ (0,-3),\ (-3,0),\ (-3,3),\ (0,3).
$$

The same holds for $(a',b')$. The absolute determinant of any two listed vertices is at most 9. Bilinearity and convex combinations give the same bound anywhere in the two hexagons. **Every exceptional shape therefore has $D\le9$.**

## 2. The exceptional shapes give a uniform upper bound

For each $3\le D\le9$ and $1\le X<Y<D$, retain the primitive triples and evaluate the 20 sums on $\{0,X,Y,D\}$. This examines $\sum_{D=3}^{9}\binom{D-1}{2}=\binom{9}{3}=84$ candidates. The table lists every exceptional size. In the middle column, for example, $7:2$ means two different primitive shapes of diameter 7.

| Size $s$ | Diameter: number of primitive shapes | Sum of $1/(2D)$ over these shapes |
|---:|:---|---:|
| 10 | 3:1 | $1/6$ |
| 12 | 4:2 | $1/4$ |
| 13 | 4:1 | $1/8$ |
| 14 | 5:5 | $1/2$ |
| 15 | 6:6 | $1/2$ |
| 17 | 6:2, 7:4 | $19/42$ |
| 18 | 7:2, 8:4, 9:10 | $239/252$ |

Fix a primitive shape of diameter $D$. Its positive integer dilates by $j$ have $q-jD$ translates in $\{1,\ldots,q\}$ when $jD<q$. Thus its contribution to the frequency of its size is

$$
W_D(q)=\sum_{j\ge1}(q-jD)_+,\qquad z_+=\max(z,0).
$$

Translation and positive dilation preserve sumset cardinality. Conversely, subtracting the minimum and dividing by the gcd determines the primitive shape uniquely. Hence $F_q(s)$ is exactly the sum of $W_D(q)$ over primitive shapes of size $s$, including for the three target sizes.

The function $t\mapsto(q-tD)_+$ is decreasing, so its sum over positive integers is at most its integral over $[0,\infty)$, namely $q^2/(2D)$. The table now gives, for every $q$ and every exceptional $s$,

$$
F_q(s)\ \le\ \frac{239}{252}\,q^2. \tag{1}
$$

## 3. A monotonicity lemma propagates one row to infinity

**Lemma.** For every fixed $s$, $F_q(s)/q^2$ is nondecreasing in positive integer $q$.

**Proof.** Extend $W_D(u)$ to real $u>0$ by the same formula. For $mD\le u\le(m+1)D$,

$$
W_D(u)=mu-\frac{D\,m(m+1)}2,\qquad
\frac{d}{du}\frac{W_D(u)}{u^2}
=\frac{m((m+1)D-u)}{u^3}\ \ge 0
$$

in the interior. The formula is continuous at multiples of $D$. Each primitive shape therefore contributes a nondecreasing normalized count. Summing proves the lemma, since only finitely many shapes contribute at any given interval length. $\square$

Directly enumerating all four-element subsets at each of the following three lengths gives the boundary data. All entries count subsets with their actual positions in the interval.

| $q$ | $F_q(20)$ | $F_q(19)$ | $F_q(16)$ | Largest exceptional frequency | Size attaining it |
|---:|---:|---:|---:|---:|---:|
| 15 | 92 | 418 | 449 | 106 | 18 |
| 16 | 166 | 596 | 581 | 124 | 18 |
| 17 | 278 | 804 | 743 | 146 | 18 |

For any target size $w\in\{20,19,16\}$, any exceptional size $s$ and every $q\ge17$, the lemma and (1) give

$$
\frac{F_q(w)}{q^2}\ \ge\ \frac{278}{289}
\ >\ \frac{239}{252}\ \ge\ \frac{F_q(s)}{q^2}.
$$

The strict comparison is exact: $278\cdot252-239\cdot289=985$. At 16 the smallest target count is 166 and the largest competitor is 124. At 15, size 18 beats size 20 by 106 to 92. This proves the theorem. $\square$

## Lean 4 formal verification

The theorem `SumsetThreshold.sharp_threshold` proves, for every natural number $Q$, that dominance holds at every $q\ge Q$ if and only if $16\le Q$. Here the frequency is the cardinality of a filter of the four-element subsets of $\{1,\ldots,q\}$. The three summands range independently over each subset. The boundary theorem certifies $F_{15}(20)=92$ and $F_{15}(18)=106$. [Theorem statements](SumsetThreshold.lean) · [Definitions](SumsetThreshold/FourSets.lean)

The formal proof follows the collision-plane and primitive-ray argument above. It proves a bijection from the ray parameters to the actual subsets. For the monotonicity step it proves the cross-multiplied inequality over natural numbers using the first difference of the ray weight. Lean's kernel evaluates the finite certificates. [Collision geometry](SumsetThreshold/Geometry.lean) · [Ray weights](SumsetThreshold/Weights.lean) · [Frequency bounds](SumsetThreshold/RayCounts.lean) · [Counting bijection](SumsetThreshold/Counting.lean)

With Elan installed, run these commands in the repository root. The project pins Lean 4.28.0 and the mathlib revision.

~~~sh
lake exe cache get Mathlib/Tactic.lean Mathlib/Data/Int/GCD.lean Mathlib/Data/Finset/Sort.lean Mathlib/Data/Finset/Powerset.lean Mathlib/Algebra/BigOperators/Group/Finset/Sigma.lean
lake --wfail build
lake env leanchecker -v SumsetThreshold
printf 'import SumsetThreshold\n#print axioms SumsetThreshold.sharp_threshold\n' | lake env lean --stdin
~~~

## Reproduce the finite calculations

Using Python 3.9 or newer, run the following commands from the repository root. Both scripts use only the standard library.

~~~sh
python3 verify.py
python3 check_planes.py
~~~

The first script generates the diameter table and counts all four-element subsets at 15, 16 and 17 directly. It checks the frequency totals against the binomial coefficients and compares the two rational bounds exactly. [Finite-table verifier](verify.py)

The second script starts from the differences of all pairs of the 20 linear forms. It constructs the 20 distinct planes meeting the open cone, determines their generic sizes (five planes give 16, fifteen give 19), and intersects every pair. Without imposing any diameter cutoff, it recovers exactly the same 37 exceptional primitive shapes as the first script. [Independent collision-plane check](check_planes.py)

This is an AI-assisted mathematical note with exact, reproducible finite checks.

## Citation

slowjamz66 (2026). *The sharp threshold for threefold sumsets of four-element sets*. Version 1.0.0. [GitHub release](https://github.com/slowjamz66/threefold-sumset-threshold/releases/tag/v1.0.0) · [Citation metadata](CITATION.cff) · [Original Lean proof](https://github.com/slowjamz66/threefold-sumset-threshold/commit/3aa6bce3c293240728aeb44251e50930eefc0125)

## License and attribution

The project's Lean sources, Python verifiers, and build configuration are available under the [MIT License](LICENSE). The proof text and tables in this README are licensed by slowjamz66 under [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt). When sharing or adapting the text, credit slowjamz66, link to the source and license, and indicate any changes.

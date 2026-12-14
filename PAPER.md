# Approximation by sums across transversal cuts

**Ainders Math Lab** — Anders Houlberg, with Joan, Astra, Anton & Gemini (`ainders.dk`)  
Version 1.1.0 (14 December 2026). The asymptotic arguments are paper proofs. The unrestricted law uses [EG] and [ATG], the subexponential-cap law is elementary, and the quantitative counting refinement uses [BE]. Forty-one public theorems are kernel-checked in Lean 4.34.1 with Mathlib `d13f23b723b8` (`-DwarningAsError=true`, 0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`): `CrownJewel3.lean` (19 theorems: geometric converse, Lebesgue integral, endpoints, and Sobolev exponent gaps), `Cancellation.lean` + `Harmonic.lean` + `Statement.lean` (18 theorems: real and complex matrix-rank partial-transpose clipped cancellation converse over any `RCLike` field), and `HarmonicPremises.lean` (4 theorems unconditionally discharging all four $N=2^{1024}$ scalar premises directly in Lean, yielding the finite matrix-rank upper bounds $f\le 0.7184155$ at $K\le 2^{128}$ and $f\le 0.7300795$ at $K\le 2^{136}$). The finite crossing construction uses an external factorization. Python checks the integer rank accounting and rational retained-mass lower bound ($f>0.730085$) at $N=2^{1024}$. The separate `stress.py` diagnostics include floating-point comparisons. No claim of end-to-end formalization of the asymptotic crossing/correlation theorems, established priority, a matching upper construction for the cancellation threshold, or a solved finite optimum is made.

## 1. Statements

Fix \(k\ge2\). Use real or complex Hilbert spaces, finite dimensions at each step and binary logarithms unless marked \(\ln\). Write
\[
  Y=\bigotimes_{j=1}^k\sum_{i=1}^{d_j}\sqrt{p_{ji}}\,|i\rangle_{j+}|i\rangle_{j-},
  \qquad p_{j1}\ge\cdots\ge p_{jd_j}\ge0,\quad\sum_i p_{ji}=1 .
\]
This covers any product of unit bipartite vectors by local isometries. Pad unequal local dimensions to equal sizes, retaining the entire ambient space on each side for upper bounds on fidelity. The lower constructions below produce truncations within the original spaces. In the unrestricted case project each summand back locally if needed. The capped lower construction uses just one cut in the original spaces. Use one representative of each sign pattern \(s\) modulo global negation. Its cut separates \(\{j s_j\}_j\) from the remaining terminals. Put \(L=2^{k-1}\). An approximant is \(X=\sum_s X_s\) with each summand of matrix rank at most \(R\) on its own cut. Zero summands are allowed. For \(X\ne0\) put
\[
  K=\frac{\sum_s\|X_s\|_F}{\|X\|_F},\qquad f(X)=\frac{|\langle X,Y\rangle|^2}{\|X\|_F^2}.
\]
Throughout, \(R\ge1\) is an integer and \(C\ge1\). The cap \(K\le C\) is imposed on a representation. Multiple summands on a cut may first be combined. This parameter measures cancellation across groups. It provides no guarantee on roundoff within an algorithm. Let \(F(R,C)\) be the supremum of \(f\) over allowed representations, with \(C=\infty\) denoting no cap. Optimal squared error after rescaling is \(1-F\), by projection onto each competitor line. We do not assume existence of a maximizer.

Draw \(I_j\) independently with laws \(p_{ji}\). Suppose \(n\to\infty\), \(\log R_n/n\to\rho\ge0\) finite, and \(A_n=(\log I_j/n)_j\Rightarrow A\) on the nonnegative orthant. The dimensions need no growth bound. The following limits hold also with total rank budget \(R_n\) instead of per-cut budget. Every achievability below pays the total, every converse allows the budget on each cut.

**Theorem 1.** With no cap, use \(p=2\). With any \(1\le C_n=2^{o(n)}\), use \(p=1\). In the respective models
\[
 \Pr(\|A\|_p<\rho)\ \le\ \liminf F(R_n,C_n)
 \ \le\ \limsup F(R_n,C_n)\ \le\ \Pr(\|A\|_p\le\rho).
 \tag{1}
\]
The \(p=1\) assertion has an elementary proof. The \(p=2\) assertion uses both crossing and correlation. A boundary atom can matter. If one wire is flat of dimension \(2^n\) and a second has dimension one, both cuts are the same matrix problem up to transposition. At \(R=2^n\) fidelity one is possible. At \(R=\lfloor2^{n-\sqrt n}\rfloor\) fidelity is at most \(2R/2^n\to0\) by matrix singular values, with identical limiting rate and distribution.

**Theorem 2.** If \(\limsup\log C_n/n\le b<\infty\), then
\[
 \limsup F(R_n,C_n)\ \le\
 \Pr\big(\|A\|_2\le\rho,\ \|A\|_1\le\rho+2b\big).
 \tag{2}
\]
This joint converse can be strictly stronger than taking the minimum of two probabilities. Achievability throughout this intersection for \(b>0\) is open here.

For two harmonic spectra of length \(N\) and \(R=N\), (1) gives limiting squared fidelities \(\pi/4\) and \(1/2\). By (2), attaining the former requires
\[
 \liminf_{N\to\infty}\log_N K\ \ge\ (\sqrt2-1)/2=0.20710678118\ldots .
 \tag{3}
\]
Section 6 gives a finite certificate at \(N=2^{1024}\). Section 7 proves the product Sobolev minimax exponents.

## 2. A flat converse, including a finite estimate

Let \(U\) be the unit product of flat wires of dimensions \(d_j\), \(m_j=\log d_j\), \(S=\sum_jm_j\), \(Q=(\sum_jm_j^2)^{1/2}\), \(g=Q-\log R\). For any unit competitor with \(g>0\),
\[
 |\langle X,U\rangle|^2\le L\,2^{-g^2/(S\Delta)},\qquad
 \Delta=\sqrt{2\pi}\,\mathbb E\max_{j\le k}|G_j|\le 2k
 \tag{4}
\]
for a standard Gaussian vector \(G\). Here \(S>0\). The elementary width bound follows by replacing the maximum by the sum.

Place the terminals at \(\pm e_j\). The shared-label correlation theorem in [ATG] gives, for positive squared cosine \(f\),
\[
  2S\le\sup_H H(X)+\Delta\log(1/f)
\]
over compatible ordinary spectral systems on the whole Euclidean flat. Unit scaling preserves spectral values by invertible local maps. Alphabet size one is allowed by the reduction following the theorem, and the zero-cosine case of (4) is immediate.

Fix such a system. On cut \(s\) place two auxiliary sites at \(\pm h z_s\), where \(z_s=\sum s_jm_j e_j/Q\) and \(h=g/S\in(0,1]\). A matrix factorization of \(X_s\) is implemented by a wire of dimension at most \(R\) between the two sites and wires of dimension \(d_j\) from each site to its respective terminals. Contract both local factors. The output at the sites is trivial. Coincident roles may be grouped, or take \(h\) approaching the endpoint from below. By restriction and tensor-product additivity,
\[
 H(X_s)\le 2h\log R+2\sum_jm_j\|s_j e_j-h z_s\|
 \le 2S-2hg+h^2 S=2S-g^2/S .
\]
The second inequality uses \(\sqrt{1+u}\le1+u/2\). Return to the fixed terminals before summing. The ordinary sum is a restriction of the direct sum there. Its value is at most the maximum plus \(\Delta\log L\). This estimate holds in every system, proving (4). In particular no restriction on the magnitudes of the \(X_s\) entered.

An optional refinement removes a logarithmic loss in the transition window. Assume \(f>0\) for the definition of \(M\) and the first inequality in (5); for \(f=0\) the fidelity bounds are immediate. Independently for each wire, apply a common random diagonal sign matrix and then a common uniform permutation to both ends. Take all sign entries independently uniform in \(\{-1,1\}\) and independent of the permutations. Each sample fixes \(U\), is isometric and preserves all cut ranks. Its expectation as an operator is the orthogonal projection onto \(\mathbb F U\). The signs kill inconsistent indices and the permutations average the remaining coefficients. With \(M=\lceil1/f\rceil\) independent samples applied to \(X\), their average has deterministic parallel component of squared norm \(f\) and expected orthogonal squared norm \((1-f)/M\le f\). Some nonzero average has squared cosine at least \(1/2\). Regrouping by cut charges at most \(MR\) on each cut. Applying (4) to the normalized average when \(g>\log M\), and using the trivial inequality otherwise, gives
\[
  g\le \log M+\sqrt{S\Delta\log(2L)},\qquad
  f\le 2^{1-g+\sqrt{S\Delta\log(2L)}} .
  \tag{5}
\]
This single-copy use of the signed average from [ATG] needs no product closure of the approximant class. The main limit results require only (4).

## 3. Projection and the simultaneous converse

Use bins \(B_j=[2^{m_j},2^{m_j+1})\) of ordered indices with integer \(m_j\ge0\), now writing \(S,Q\) for the corresponding bin sums and Euclidean lengths. Pad the final bin with zero coordinates, isometrically on both ends. In the converse embed the whole competitor, including directions orthogonal to the target support. Project both ends of each wire to the indicated bin. For a product of bins \(B\), this is a product \(P_B\) of local projections. They are pairwise orthogonal across \(B\). Thus
\[
 Y=\sum_B Y_B,\quad Y_B=P_BY,\quad X_B=P_BX,\qquad
 \sum_B\|X_B\|^2\le1
\]
for unit \(X\). Off-diagonal bin pairs can be absent from this sum. Each \(P_B X_s\) retains its own rank bound. No claim is made for a union of bins.

The normalized flat tensor \(U_B\) has dimensions \(2^{m_j}\). On the positive terminal of each wire multiply by \(\sqrt{2^{m_j}p_{ji}}\) in that bin, giving a product \(D_B\) of local contractions since \(2^{m_j}p_{ji}\le i p_{ji}\le1\). Then \(Y_B=D_BU_B\) including its true norm. Move \(D_B^*\) onto \(X_B\). If its image is zero the pairing vanishes. Otherwise apply the flat estimate after normalization and multiply back by its norm, at most \(\|X_B\|\). For any collection \(\mathcal E\) of bins with valid flat squared-cosine bounds \(u_B\), this proves
\[
 \left|\sum_{B\in\mathcal E}\langle X,Y_B\rangle\right|
 \le\left(\sum_{B\in\mathcal E}\min\{\Pr(B),u_B\}\right)^{1/2}.
 \tag{6}
\]
Here \(\Pr(B)=\|Y_B\|^2\). This is Cauchy–Schwarz on the *assembled* projected competitor. There is no division by small bin masses.

For fixed \(\eta>0\), bins with \(Q>(\rho+\eta)n\) contribute \(o(1)\) in (6), uniformly in \(X\). Indeed \(g\ge c_\eta Q\) eventually there, \(S\le\sqrt k Q\), and (4) gives \(u_B\le L2^{-c'_\eta Q}\). At most \((j+2)^k\) integer bins have \(j\le Q<j+1\). The resulting series tail tends to zero regardless of the ambient dimensions. Without a cap, bound the remaining pairing by the square root of the retained mass.

With a cap, first separate all bins with \(S>(\rho+2b+\eta)n\). Their *target sum* is diagonal up to reordering across every transversal cut. Each diagonal entry has magnitude at most \((\prod i_j)^{-1/2}\le2^{-S/2}\). The nuclear norm of \(X_s\) across its assigned cut is at most \(\sqrt R\|X_s\|_F\). Pair this target tail against the original summands. Its contribution is at most
\[
 C_n\sqrt{R_n}\,2^{-(\rho+2b+\eta)n/2}=o(1).
\]
On the remaining whole bins with \(Q>(\rho+\eta)n\) use (6). The rest contributes at most the square root of the mass in the intersection. This order matters. Projection need not preserve \(K\), and cutting a bin internally by an index-product mask can invalidate its local-multiplier representation.

The random vector of bin indices divided by \(n\) differs from \(A_n\) by at most \(\sqrt k/n\). Apply the closed-set inequality for weak convergence, square the amplitude estimate and let \(\eta\downarrow0\). This proves both upper bounds. For \(b=0\) one may omit (4)–(6) completely because the sum constraint implies the Euclidean constraint.

For the matching elementary lower bound when \(\log C_n=o(n)\), retain every bin with \(S<(\rho-\eta)n\). The truncated diagonal has rank at most the number of retained indices on a single cut. Each bin has at most \(2^S\) nonzero diagonal entries and there are at most \((1+\rho n)^k\) bins. This fits \(R_n\) eventually with \(K=1\). Its squared cosine equals the retained mass if positive and the zero lower bound is automatic otherwise. Use the open-set inequality and then \(\eta\downarrow0\). At \(\rho=0\) the strict lower bound is zero.

## 4. Uniform padding at every dimension and the lower bound

The pointwise \(o(n)\) in the crossing theorem alone need not cover a specified dimension \(2^{nt}\). Here are two remedies. The first suffices for (1), the second quantifies the overhead used below.

**Fixed positive slack.** For any fixed nonnegative rates \(a_1,\ldots,a_k\) and \(\varepsilon>0\), for all sufficiently large integers \(n\), any dimensions \(d_j\le 2^{na_j}\) admit an exact decomposition with total rank at most \(2^{n(\|a\|_2+\varepsilon)}\). For two wires use [EG] with shift zero and increase each input rate by a fixed small positive amount so the rate norm increases by less than \(\varepsilon/2\). The theorem's input dimensions now dominate both desired dimensions eventually, even at rate zero. Project both ends down. The sum of two ranks costs at most one extra bit.

For induction, decompose the first \(k-1\) wires with slack \(\varepsilon/4\). For each old cut a rank-\(d\) summand equals \((A\otimes B)E_d\), where \(E_d\) is the identity wire and the outputs of the two maps lie on the two old sides. Skip zero ranks. Cross this wire with wire \(k\) by the two-wire result at rates \(\|(a_j)_{j<k}\|_2+\varepsilon/4,a_k\), with slack \(\varepsilon/4\). Now apply \(A,B\). Both extended cuts keep the whole old side together. Thus these potentially many-terminal maps preserve each of the two new cut ranks. The rate norm increased by at most \(\varepsilon/4\) before the new slack. The fixed number of old cuts is absorbed by the remaining slack. The maps need not preserve any unrelated cut.

For the bins below \(Q<(\rho-\eta)n\), choose a mesh \(h>0\) with \(2h\sqrt k<\eta/3\), round every \(m_j/n\) up to multiples of \(h\) and add a further \(h\). Only finitely many tuples occur. The maximum of their thresholds for slack \(\eta/3\) works simultaneously. The number of selected bins is polynomial in \(n\), absorbed by the remaining margin. Multiply by \(D_B\), embed each result locally, then sum by cut. This constructs the exact restriction of the target to the chosen bins. If its mass is positive, its squared cosine equals that mass; otherwise the zero lower bound is trivial. The open-set argument of Section 3 completes (1). For real scales \(n\) one can use \(\lceil n\rceil\) throughout since its ratio to \(n\) tends to one.

**Quantitative variant.** For arbitrary dimensions, \(p_j=\log d_j\) and \(Q=\|p\|_2\), the construction gives
\[
  \log(\text{total rank})\le Q+O_k(\log(2+Q)).
  \tag{7}
\]
To see this directly, let \(D_2(M)\) count subsets of the positive odd integers with sum at most \(M\), including the empty set. This is \(D(M/2)\) in [EG]. For \(a=\tfrac12\int_0^\infty\ln(1+e^{-x})\,dx\) we claim
\[
 \ln D_2(M)=2\sqrt{aM}+O(\ln(2+M)).
 \tag{8}
\]
Here is a short justification of the precision. Take integer \(M\) large, \(\lambda=\sqrt{a/M}\), and independent Bernoulli occupations \(B_j\) on positive odd \(j\le M\) with means \(1/(e^{\lambda j}+1)\). Write \(W=\sum jB_j\), \(Z=\prod(1+e^{-\lambda j})\). The estimates
\[
 \ln Z=a/\lambda+O(1),\qquad \mathbb EW=a/\lambda^2+O(\lambda^{-1}),\qquad
 \sigma^2=\mathrm{Var}(W)\asymp\lambda^{-3},\qquad
 \sum_j\mathbb E|j(B_j-\mathbb EB_j)|^3=O(\lambda^{-4})
\]
follow from midpoint sums of mesh \(2\lambda\). For the first two use \(\ln(1+e^{-x})\) and \(x/(1+e^x)\), whose integrals agree by parts. The variance uses \(x^2e^x/(1+e^x)^2\) of positive integral. For the third moments bound by a constant times \(x^3e^{-x}\) after scaling. The integral errors before dividing by the mesh are bounded by the mesh times the integrals of the absolute derivatives. Tails beyond \(\lambda M\) decay exponentially up to polynomial factors.

The non-i.i.d. Berry–Esseen bound [BE] gives uniform distribution-function error \(O(\sqrt\lambda)\) after centering and dividing by \(\sigma\). For a sufficiently large **fixed** \(J\), the interval \(M-J/\lambda<W\le M\) therefore has probability \(\gtrsim\sqrt\lambda\). Indeed both standardized endpoints tend to zero, its standardized length is at least \(cJ\sqrt\lambda\) for an absolute \(c>0\), and the resulting normal mass dominates twice the error by taking \(J\) large before sending \(M\) to infinity. A configuration of weight \(w\) has probability \(e^{-\lambda w}/Z\). Hence \(D_2(M)\) lies between a constant times \(\sqrt\lambda Z e^{\lambda M-J}\) and \(Z e^{\lambda M}\). This proves (8).

Put \(c=2\sqrt a/\ln2\). For any real \(p\ge0\), one can thus choose an integer \(M_p\ge2\) with
\[
 D_2(M_p)-1\ge 2^p,\qquad c\sqrt{M_p}\le p+O(\log(2+p)).
\]
For example round \(((p+C\log(2+p))/c)^2\) upward for a sufficiently large constant \(C\), enlarging it for any bounded exceptional range. Use \(H=M_p/2,E=M_q/2,s=0\) in the finite factorization of [EG]. After projection to the desired dimensions, each cut costs at most \(\mathrm{poly}(M_p+1)D_2(M_p+M_q)\). Taking logs and using (8) and the triangle inequality in two dimensions gives \(\sqrt{p^2+q^2}+O(\log(2+p+q))\) for the log of the sum of ranks. Induct exactly as above. The Euclidean norm is 1-Lipschitz in the first argument with the other fixed. At each step the old logarithmic error, the new logarithmic error and a bounded number of selector bits add. This proves (7) for fixed \(k\).

## 5. Harmonic spectra, rigidity and cancellation

Let both spectra be \(p_i=1/(iH_N)\), \(H_N=\sum_{i=1}^N1/i\), from [VH]. Use \(n=\log N\). For \(0\le x\le1\), \(H_{\lfloor N^x\rfloor}/H_N=x+O(1/n)\) uniformly by integral comparison. Thus \(A\) is uniform on the unit square. At \(R=N^{1+o(1)}\) the disk and triangle in (1) have areas \(\pi/4\) and \(1/2\). There is no physical protocol or success-probability assertion.

For \(R=N\) the convergence on the unrestricted side can be bounded by
\[
 \pi/4-O(\log(2+n)/n)\ \le F(N,\infty)\le\pi/4+O(n^{-1/2}).
\]
Indeed (7) pays for every bin with \(Q\le n-C\log(2+n)\) including the polynomial bin count if \(C\) is large. In (5), \(S\le2n\) and \(\Delta\le4\), so for \(Q>n+4\sqrt n+6\log(2+n)\) the squared bound is at most \(2(2+n)^{-6}\). Apply (6) to all bins using their mass inside. For the mass estimates one may couple each \(\log I_j/n\) to a uniform variate by the quantile function. Uniform CDF error bounds the distance under this coupling by \(O(1/n)\), also after bin rounding. A radius perturbation of size \(\delta\) changes the area by \(O(\delta)\) near radius one.

For \(0\le b\le(\sqrt2-1)/2\) put \(t=1+2b\). The joint upper bound at exponent \(b\) is
\[
 \pi/4-\left[\arccos(t/\sqrt2)-\frac t2\sqrt{2-t^2}\right].
 \tag{9}
\]
The bracket is the circular segment beyond \(x+y=t\). Its chord has distance \(t/\sqrt2\) from the origin. For \(t\ge1\) the segment lies in the first quadrant. It has positive area until \(t=\sqrt2\). Apply (2) along any subsequence with a strictly smaller upper exponent than (3), which rules out convergence to \(\pi/4\). At the earlier exponent \((1-\sqrt{2-\pi/2})/2\) the upper bound is about \(0.7650732\). The earlier \(0.1724318\ldots\) necessity follows also by counting the triangle alone, omitting the disk. Equation (3) strengthens it. No matching upper construction for \(K\) has been proved.

In fact the limiting truncation is forced. Whenever \(\Pr(\|A\|_2=\rho)=0\) and the disk mass \(p>0\), write \(V_n=\sum_{Q\le\rho n}Y_B\). For unit competitors with \(f(X_n)\to p\), Section 3 bounds the pairing with bins above \((\rho+\eta)n\) by \(o(1)\), and the remaining annulus costs at most the square root of its mass. Send \(\eta\) down to zero. Then \(|\langle X_n,V_n\rangle|\to\sqrt p\) and \(\|V_n\|\to\sqrt p\). Up to phase the competitors converge in norm to \(V_n/\|V_n\|\) in their respective spaces. This gives another explanation of the obstruction in (9).

## 6. A finite separation with integer rank accounting

Here no limiting approximation or correlation theorem is needed. The construction uses the finite factorization identity in [EG] over characteristic zero. It gives a rank certificate by dimensions, without constructing the large matrices.

**One shell lemma.** Let \(A,B\ge2\) be integers. A first wire of dimension \(d\) and a second of dimension \(e\) admit an exact decomposition with each of the two cut ranks at most \(A D_2(A+B)\) provided
\[
  D_2(A)-1\ge d\,A\lfloor\sqrt A\rfloor,\qquad D_2(B)\ge e.
  \tag{10}
\]
We note first that the entire rank guarantee in (10) also follows directly from [Khoruzhii, Lemma 1, Eq. (6)](https://lemmata.iol.berlin/crossing-decomposition/) (an integral decomposition for integer \(H\ge1,E\ge0\) whenever \(D_2(2H)>2Hd\), with second dimension \(D_2(2E)\) and per-cut rank at most \(2HD_2(2H+2E)\)): for \(A\ge4\), setting \(E=\lceil B/2\rceil\) and \(H=\lfloor(A+B)/2\rfloor-E\) gives \(A-2\le2H\le A\), \(2E\ge B\), \(2(H+E)\le A+B\), and \(D_2(2H)\ge D_2(A-2)\ge D_2(A)/2>2Hd\) (by deleting the largest odd part of each set of sum \(A-1\) or \(A\)), yielding the same or smaller rank charge. In contrast, [Pokutta, Theorems 1–2](https://lemmata.iol.berlin/energy-shell-crossings/) treats two exact energy levels and balanced fusion, whose hypotheses and cost structure differ from the one-shell plus cumulative-alphabet regime used here.

As an alternative characteristic-zero derivation directly from the fixed block of [EG], the nonempty states of doubled energy at most \(A\) fall into at most \(A\lfloor\sqrt A\rfloor\) classes of fixed doubled energy and cardinality, since the first \(\ell\) odd integers sum to \(\ell^2\). Choose \(d\) distinct states in a single class. Use this same list at \(I,J\) in the fixed block of [EG] with \(H=A/2,E=B/2,s=0\). The two factorizations each have at most \((h+h')D(E+H)\le A D_2(A+B)\) coordinates. Here \(h=h'\) is the common ordinary energy. The output is \(C\otimes\mathrm{Id}_{D_2(B)}\).

To see why \(C\) is invertible on the chosen list, strip its row signs. Its entries are minors of \((\binom{i+j}{i})_{i,j}\). Truncate at the largest mode used, so this matrix is \(PP^\top\) for the invertible lower triangular Pascal matrix \(P\), by Vandermonde's identity. By Cauchy–Binet the matrix of all minors of the required size is the Gram matrix of rows of the corresponding compound of \(P\), which is invertible since the induced exterior power of \(P^{-1}\) is its inverse. Restricting to the same list of rows and columns gives a positive definite principal submatrix. The argument retains **all** minor columns in the Gram factor. Invert \(C\) at one terminal and project the other wire down to \(e\). This particular principal block need not be unimodular on a shell: the one-element list with mode \(1\) (odd weight \(3\)) has unsigned entry \(2\), singular modulo \(2\).

**Rectangle certificate.** Fix a positive integer \(m\), set \(N=2^m\), and ignore the last index \(N\) for this construction. For each \(a=0,\ldots,m-1\) select one rectangle
\[
  2^a\le i<2^{a+1},\qquad 1\le j<2^{b_a},\qquad 0\le b_a\le m .
\]
They are disjoint. A row is empty, uses one cut at cost \(2^a(2^{b_a}-1)\), or invokes (10) with \(d=2^{\min(a,b_a)}, e=2^{\max(a,b_a)}\) and projection to the desired dimensions. The two wires may be swapped because the allowed cuts are preserved. For a shell row the table supplies \(A,B,r\) with \(D_2(A+B)\le 2^r\). Charge \(2A\,2^r\) for **both** cuts. The harmonic coefficients are inserted by local diagonal maps and the pieces summed by cut.

The generator `rectangles.py` writes seven fields per row in `rectangles.tsv`. The verifier `verify.py` checks the rectangle rows. For the separate table `widths.tsv`, both `recount.py` and `verify.py` validate the three-field TSV schema, all 1,025 ordered rows \(i=0,\ldots,1024\), strict bounds \(0\le a_i\le b_i\le 325000\), \(b_i\ge1\), and the cryptographic digest binding `widths.tsv` to the verified \(D_2\) sequence before using the thresholds. The triangular recurrence in `recount.py` also checks each threshold against the recomputed counts. At \(m=1024\), 994 shell rows and the other rows together cost at most \(N\) in total. The check uses integer inequalities for the whole budget and every row. Each complete bin has harmonic probability at least \(\ln 2/H_N\ge1/(m+2)\) by integration. Each rectangle contains \(b_a\) cells. Thus the squared cosine of this very truncation is at least
\[
 \frac{\sum_a b_a}{(m+2)^2}
   =\frac{765108}{1052676}>0.7268 .
\]

**Competing upper bound.** Allow \(N=2^m\) (\(m\ge1\) integer) on each cut and \(K\le2^\ell\) for any real \(\ell\ge0\). Split the target at \(ij=2^{m+2\ell}\). On the strict tail its operator norm on either cut is at most \(2^{-m/2-\ell}/H_N\). Pairing against the original summands costs at most \(1/H_N\le 2/m\). The tail includes all complete cells with \(a+b>m+2\ell\) and \(0\le a,b<m\). Set
\[
  q=\lfloor 2\ell\rfloor,\qquad u=\max\{m-q-2,\,0\},\qquad J=\frac{u(u+1)}{2}.
\]
Then there are exactly \(J\) such complete cells (note \(J=(m-2\ell-1)(m-2\ell-2)/2\) whenever \(2\ell\in\mathbb Z\) and \(0\le 2\ell\le m-2\), and \(J=0\) for \(q\ge m-2\)). The head therefore gives
\[
 F(N,2^\ell)\le\min\!\left\{1,\;\left(\sqrt{1-J/(m+2)^2}+2/m\right)^2\right\} .
\]
At \(m=1024\) this is below \(0.7243\) for \(\ell=128\) (\(J=293{,}761\)), and below \(0.5062\) for \(\ell=0\) (\(J=522{,}753\)). The strict comparisons use an upward rational square-root enclosure. In particular a total budget \(N\) unrestricted beats even the larger allowance \(N\) on each cut subject to \(K\le N^{1/8}\). The same separation holds under either matching budget convention. The finite optimum remains undetermined at this dimension.

**Sharpened clipped upper bound and unconditional Lean 4.34.1 matrix-rank theorem.** The same 994-shell rectangle truncation at \(N=2^{1024}\) establishes separation at \(K\le 2^{136}\), a cap 256 times as large as \(2^{128}\). Lean 4.34.1 proves both matrix-rank partial-transpose upper bounds over any `RCLike` field (\(\mathbb R\) or \(\mathbb C\)).

1. *Matrix-rank clipped cancellation (`Cancellation.lean`, `Harmonic.lean`, `Statement.lean`, 18 theorems).* For any matrix \(V\) of rank \(r\) over \(\mathbb R\) or \(\mathbb C\), orthonormalizing its column span and applying Cauchy–Schwarz gives \(\sum_i |V_{ii}|\le\sqrt r\,\|V\|_F\). Applying this in each summand's own transversal ordering (which permutes off-diagonal entries while fixing the matched diagonal pointwise) to \(X=\sum_s M_s\) with \(\|X\|_F=1\), own-cut ranks \(\le R\), and \(\sum_s\|M_s\|_F\le C\) yields \(\sum_i |X_{ii}|\le \sqrt R\,C\) and hence, for every threshold \(t\ge 0\),
\[
  |\langle w, X\rangle|\le \left(\sum_i (|w_i|-t)_+^2\right)^{1/2} + t\sqrt R\,C.
\]
Setting \(R=N=2^{1024}\), \(C=2^\ell\), \(T=NC^2=2^{1024+2\ell}\), \(t=1/(H_N\sqrt T)\), and \(D(\ell)=\sum_{i,j=1}^N [u_{ij}^2-(u_{ij}-1/\sqrt T)_+^2]\) with \(u_{ij}=1/\sqrt{ij}\) yields \(\sqrt f\le \sqrt{1-D(\ell)/H_N^2}+1/H_N\).

2. *Unconditional Lean discharge of all four \(N=2^{1024}\) scalar premises (`HarmonicPremises.lean`, 4 theorems).* Using elementary 1D derivative telescoping (`HasDerivAt`, `antitoneOn_of_deriv_nonpos`) and finite `Finset.Ico` sums (zero 2D measure theory, zero external tables), Lean 4.34.1 directly proves \(710.359\le H_{2^{1024}}\le 710.3601\), \(D(128)\ge 143294\), and \(D(136)\ge 137418\). Combining these with `Transversal.checked_target` yields `HarmonicPremises.unconditional_finite_harmonic_2pow1024`. For every `RCLike` field \(\mathbb k\) and all \(A,B\in\mathbb k^{N^2\times N^2}\), with both axes indexed by \(\{1,\ldots,N\}^2\), \(N=2^{1024}\), and \(B^\Gamma_{(i,j),(k,l)}=B_{(i,l),(k,j)}\), the hypotheses \(\operatorname{rank}(A)\le 2^{1024}\), \(\operatorname{rank}(B^{\Gamma})\le 2^{1024}\), and \(\|A+B\|_F=1\) imply the following bounds on \(f=f(A+B)\).
\[
  \|A\|_F+\|B\|_F\le 2^{128}\implies f\le 0.7184155,\qquad
  \|A\|_F+\|B\|_F\le 2^{136}\implies f\le 0.7300795.
\]
Both implications have all four target scalar estimates discharged.

3. *Tighter exact rational lower bound on the same truncation (`harmonic.py`, `arithmetic.txt`).* Put \(S=10^{15}\), \(G=0.69314718\), and \(G'=0.69314719\). Ten terms of the series for \(2\operatorname{atanh}(1/3)\), with the next term multiplied by \(9/8\) as a tail bound, give \(G<\ln 2<G'\). Use lower weights
\[
  w_a=S^{-1}\sum_{i=2^a}^{2^{a+1}-1}\lfloor S/i\rfloor\quad(0\le a<12),\qquad w_a=G\quad(12\le a<1024).
\]
Integral comparison gives the latter weights and \(H_N\le\sum_{a<12}w_a+4095/S+1012G'+2^{-12}\), including the final index \(N\). Thus \(f\ge\sum_a w_a\sum_{0\le j<b_a}w_j/(710.3601)^2\). This raises the certified lower bound on the retained squared mass of the same 994-shell rectangle truncation (total unrestricted rank charge \(<0.723235\,N\le N\)) to \(f>0.730085\), strictly exceeding the Lean-proved \(K\le 2^{136}\) cap \(0.7300795\) by more than \(5.5\times 10^{-6}\). `harmonic.py` also cross-checks both \(D(128)\) and \(D(136)\) via exact rational integral and discrete bin bounds and rejects 9/9 negative tamper controls.

The `integral` and `discrete` entries in `arithmetic.txt` enclose auxiliary lower bounds for \(D(\ell)\). For the first, set \(B=(1024-2\ell)\ln2\). The derivative and telescoping argument in `HarmonicPremises.lean` gives \(D(\ell)\ge B^2/2+3B+7-16/2^\ell\), so using \(G\) in place of \(\ln2\) and replacing the last two terms by 6 is conservative at both caps.

For the second, put \(x=\ln(N/i)\), \(y=\ln(N/j)\). Each loss term is \((2v-v^2)/(ij)\) with \(v=\min(1,\exp((B-x-y)/2))\). Partition each axis into intervals \([kh,(k+1)h)\) with \(h=1/2048\). Write \(b=\lfloor(1024-2\ell)G/h\rfloor\) and \(J=32/h\). The check \((b+J)h<(1024-80)G\) ensures that each used interval corresponds to integers in \((L,U]\) with \(L\ge 2^{80}\). Their reciprocal sum is at least \(\ln((\lfloor U\rfloor+1)/(\lfloor L\rfloor+1))\ge h-2^{-80}\). For cell indices \(k,l\ge0\), the \(b(b-1)/2\) cells with \(k+l+2\le b\) have \(v=1\). On the \(b+j-1\) cells with \(k+l+2=b+j\), \(1\le j\le J\), use \(v\ge e^{-jh/2}\ge(1-h/2)^j\). Rounding the latter product down after each step preserves a lower bound since \(2v-v^2\) increases on \([0,1]\). All omitted terms are nonnegative.

**A directly checked small example.** At \(N=2\) write the target entry in order \((i,k,j,l)\) as \(\sqrt{p_i p_j}\,\delta_{ik}\delta_{jl}\). Subtract and add \(\sqrt{p_i p_j}\,\delta_{il}\delta_{jk}\). The difference has rank one on \((i,j)|(k,l)\) by the two-dimensional antisymmetric projector, and the added tensor has rank one on \((i,l)|(k,j)\). Their norms are \(\sqrt{8/9}\) and 1, so \(K=1+\sqrt{8/9}\). At the same total rank 2 a single cut gives squared fidelity \(2/3\) by the two largest products of the probabilities \(2/3,1/3\). This is the elementary swap decomposition.

**Replaying the state counts.** Set \(P(x)=\prod_{j\ge1}(1-x^j)\) and \(G(x)=\prod_{j\ge1,\ j\text{ odd}}(1+x^j)\). The cumulative coefficients of \(G\) are \(D_2\). The first recurrence uses \(G(x)P(x^2)=P(-x)\) with Euler's pentagonal expansion [E]. The second uses
\[
 G(x)\sum_{j\ge0}(-x)^{j(j+1)/2}=P(x^2).
\]
Indeed Jacobi's triple product [J] at \(q=y,z=-y\) pairs equal terms at indices \(j\) and \(-1-j\). Dividing by 2 gives \(\sum_{j\ge0} y^{j(j+1)/2}=P(y)\prod_{i\ge1}(1+y^i)^2=P(y^2)^2/P(y)\). Set \(y=-x\). Both calculations use the pentagonal expansion for a numerator, but their denominators and recurrences differ. Direct subset counting checks the first 4,097 cumulative coefficients separately.

`widths.tsv` stores the first energy reaching and the first energy strictly exceeding \(2^r\). The latter must be **strictly greater** than the intermediate energy to certify the upper bound. A negative test hits this endpoint exactly. At \(m=128,256,512\) the same lower certificate does not exceed this particular upper estimate for \(K\le N^{1/8}\). No conclusion follows from those overlapping bounds.

## 7. Product Sobolev minimax theorem

Take normalized Haar measure on \(\mathbb T^{2k}\) and products \(\prod_j f_j(x_j,y_j)\) of \(L^2(\mathbb T^2)\) kernels. Put the **whole product** in the unit ball with Fourier squared-norm weight
\[
  1+\sum_j \|(\xi_j,\eta_j)\|_2^{2s_j},\qquad s_j>0 .
\]
Let \(e_r(C_r)\) be the supremum of the infimal \(L^2\) distance to sums of at most \(r\) products across transversal cuts. Each term is an \(L^2\) function of the selected side times an \(L^2\) function of the complementary side. Group by cut before measuring \(K\) and include zero as an approximant. Write \(B_p=\|(1/s_j)_j\|_p\). Then
\[
  e_r(\infty)=r^{-1/B_2+o(1)},\qquad
  e_r(C_r)=r^{-1/B_1+o(1)}\quad(1\le C_r=r^{o(1)}).
  \tag{11}
\]

**Upper bounds.** Project each coordinate to frequencies of absolute value at most \(M_j=\lfloor T^{1/s_j}\rfloor\). Every omitted Fourier coefficient has weight at least \(T^2\), so the error is at most \(T^{-1}\). The coordinate projection is a product and the retained tensor remains a product of matrices of orders \(2M_j+1\). Each matrix is a local linear image of one identity wire, without a norm restriction. For real functions one may use the real sine-cosine basis, since the frequency weight is unchanged by independent sign flips. Equation (7) gives total rank at most \(T^{B_2}(\log T)^{O(1)}\) for sufficiently large \(T\). Taking \(T=r^{1/B_2}/(\log r)^D\) with \(D\) large enough proves the corresponding upper bound. Alternatively, the fixed-slack argument gives \(T^{B_2+\varepsilon}\) and the same logarithmic exponent. One cut alone costs at most \(\prod(2M_j+1)\le3^k T^{B_1}\) for \(T\ge1\) and has \(K=1\) for a nonzero truncation. This proves the capped upper bound.

**Lower bounds.** Use the product \(U_T\) of normalized identities of orders \(M_j\) on frequencies \(1,\ldots,M_j\) per coordinate, or cosine modes for the real model. Scale this product by \(c/T\), \(c=(1+\sum 2^{s_j})^{-1/2}\). All its coefficients have weight at most \(1+\sum 2^{s_j}T^2\), so the example is in the ball for \(T\ge1\). A zero projection of a competitor pairs to zero. Otherwise projecting to the example's finite coordinate spaces cannot increase rank on the assigned cuts and can only increase the absolute cosine. Here \(S=B_1\log T+O(1)\), \(Q=B_2\log T+O(1)\). For \(0<\varepsilon<B_2\), take \(T=r^{1/(B_2-\varepsilon)}\). Then (4) makes the best squared cosine tend to zero. Hence the error is at least \((1-o(1))c/T\).

In the capped model avoid projecting the competitor. \(U_T\) as an operator across each cut has norm \(1/\sqrt{\prod M_j}\), even on the full spaces. The nuclear norm argument bounds the cosine by \(C_r\sqrt{r/\prod M_j}\). At \(T=r^{1/(B_1-\varepsilon)}\) this tends to zero for \(0<\varepsilon<B_1\). Let \(\varepsilon\) decrease to zero in each logarithmic bound. This proves (11). If \(C_r\) is uniformly bounded, taking \(T\) a sufficiently large constant times \(r^{1/B_1}\) even gives \(e_r(C_r)=\Theta(r^{-1/B_1})\).

For \(k=2,\ s_1=s_2=s\), the displayed weight is equivalent up to fixed constants to \((1+\|\xi\|_2^2)^s\) on all four frequencies, by finite-dimensional norm comparison. Taking pairs \(13,24\) leaves \(12|34,14|23\) as the transversal cuts. This is the product class in [LS]. Thus the unrestricted logarithmic exponent is \(-s/\sqrt2\) and the capped one is \(-s/2\). For the square flat example of orders \(2^n,2^n\) and \(\log r=\rho n+o(n)\), the gap in (4) is \(g=Q-\log r=(\sqrt2-\rho)n+o(n)\). Its linear coefficient is positive precisely for \(\rho<\sqrt2\). Taking \(n=\lceil(\log r)/\rho\rceil\) with \(0<\rho<\sqrt2\) gives \(e_r(\infty)\gtrsim_{s,\rho}r^{-s/\rho}\). Such a lower bound for \(\rho>\sqrt2\) would contradict the unrestricted upper rate. At equality this argument gives no constant-factor lower bound. The difference of the capped and unrestricted logarithmic exponents in (11) is \(s(1/\sqrt2-1/2)>0\). The target family does not include arbitrary sums of products. There is no constant-factor optimality assertion for the unrestricted model.

## Inputs and scope

- [EG] [Euclidean geometry in the asymptotic spectrum of tensors, shifted crossing](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L21-L38), the [fixed-block factorization and counting](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/crossing-appendix.tex#L93-L175) and `hilbert.tex` lines 138–180 for the flat two-wire placement.
- [ATG] [Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2373-L2459), including the singleton reduction, modular flats at lines 1279–1281, ordinary systems at 1441–1456 and diagonal width at 819–830. Both papers are used as theorem inputs. Their foundations were not independently reproved.
- [VH] [van Dam and Hayden](https://arxiv.org/abs/quant-ph/0201041) for the harmonic states. [LS] [Latent Seminar, A lower bound on a Sobolev ball](https://lowrank.github.io/latent-seminar/2026-Fall/on-using-Euclidean-tensor-geometry-for-lower-bounds#a-lower-bound-on-a-sobolev-ball) supplies the Sobolev problem, the isotropic product-class flat lower example, and the local multiplier transfer method; Section 7 here supplies the matching uniform upper bound across all products, the capped exponent \(-s/2\), and the general anisotropic fixed-\(k\) extension. [Khoruzhii](https://lemmata.iol.berlin/crossing-decomposition/) (Lemma 1, Eq. 6) supplies an integral one-shell crossing bound implying the rank guarantee in (10), and [Pokutta](https://lemmata.iol.berlin/energy-shell-crossings/) (Theorems 1–2) treats two-level balanced energy-shell fusion.
- [BE] [Berry–Esseen for independent nonidentical summands](https://www.math.uci.edu/~rvershyn/papers/berry-esseen.pdf), Theorem 0.1, used only for the quantitative variant. [E] [Euler's pentagonal number theorem](https://dlmf.nist.gov/27.14.E4) and [J] [Jacobi's triple product](https://dlmf.nist.gov/17.8.E1) for the finite recurrences.
- **Verification & formalization scope:** The bundle recomputes 325,001 cumulative counts twice, with `states.py` (Euler pentagonal) and `recount.py` (Jacobi triangular). Both methods use the pentagonal identity. The SHA-256 digest of the sequence of 136-byte big-endian unsigned integers is `156bf0f24e949c852e8ab4de6a3cce63af3010aed9bc5823417a6e92a3879835`. The certificate checks (`recount.py`, `verify.py`, `harmonic.py`) validate all 1,025 width thresholds with strict nonnegativity/range guards and cryptographic digest binding before lookup, verify the exact rational separation at \(m=1024\) (both the original \(>0.7268\) vs \(<0.7243\) at \(K\le 2^{128}\) and the sharpened \(>0.730085\) vs \(\le 0.7300795\) at \(K\le 2^{136}\)), and reject all 20 negative tamper controls (3 in `recount.py`, 8 in `verify.py` and 9 in `harmonic.py`). In Lean 4.34.1 + Mathlib `d13f23b723b8` (`-DwarningAsError=true`, 0 `sorry`, exclusively `[propext, Classical.choice, Quot.sound]`), 41 public theorems are kernel-checked across five modules: `CrownJewel3.lean` (19 theorems: critical threshold \(b^*=(\sqrt2-1)/2\in(0.207106,0.207107)\), exact Lebesgue interval integral matching (9), endpoints \(1/2\) and \(\pi/4\), strict sub-\(\pi/4\) loss for every \(0\le b<b^*\), the two \(m=1024,\ell=128\) scalar bounds, and the two-wire Sobolev exponent gaps); `Cancellation.lean`, `Harmonic.lean`, and `Statement.lean` (18 theorems: real and complex matrix-rank partial-transpose clipped cancellation converse over any `RCLike` field); and `HarmonicPremises.lean` (4 theorems unconditionally discharging all four \(N=2^{1024}\) scalar premises directly in Lean, yielding the matrix-rank theorem `unconditional_finite_harmonic_2pow1024`). The flat converse uses [ATG]. Uniform padding uses [EG] and the quantitative count invokes [BE]. The finite construction uses [EG] or Khoruzhii’s Lemma 1. Bin projection, rigidity and shell inversion are paper arguments. Python checks the finite rank charges and a lower bound on retained mass. No claim of end-to-end formalization of the asymptotic theorems, established priority, a matching construction for the cancellation threshold, or a solved finite optimum is made.

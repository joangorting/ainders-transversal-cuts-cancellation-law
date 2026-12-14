# Approximation by sums across transversal cuts

**Ainders Math Lab** — Anders Houlberg, with Joan, Astra, Anton & Gemini ([ainders.dk](https://ainders.dk))  
Release: `v1.1.0` (14 December 2026; upgrades `v1.0.0`, DOI `10.5281/zenodo.25206032`)

## Overview

For tensor products of $k \ge 2$ bipartite pure states approximated by sums across all $2^{k-1}$ transversal cuts with per-cut or total rank budget $R_n = 2^{n\rho + o(n)}$ and cancellation ratio $K = \sum_s \|X_s\|_F / \|\sum_s X_s\|_F$:

1. **Distribution laws (Theorem 1)**. Suppose the vector of normalized log Schmidt indices converges in law to $A$. Take $p=2$ without a cap and $p=1$ for caps $1\le C_n=2^{o(n)}$. If $\Pr(\|A\|_p=\rho)=0$, optimal squared fidelity tends to $\Pr(\|A\|_p\le\rho)$. At a boundary atom, (1) gives separate lower and upper bounds.
2. **Harmonic spectra & joint cancellation obstruction (Theorem 2 & Section 5):** For two van Dam–Hayden harmonic states of dimension $N$ at rank $R = N$, optimal limiting squared fidelity drops from $\pi/4$ (unrestricted) to $1/2$ (subpolynomial cancellation). Under $K \le N^{b+o(1)}$, the limsup of squared fidelity is bounded by the unit-square area of $\{x^2 + y^2 \le 1,\; x + y \le 1 + 2b\}$, yielding the closed-form area formula (Eq. 9) and forcing $K \ge N^{(\sqrt{2}-1)/2 - o(1)}$ (`0.20710678...`) to attain $\pi/4$.
3. **Certified finite-$N$ separation ($N = 2^{1024}$, Section 6):** Total unrestricted rank $\le N$ (actual charge $< 0.723235\,N$) achieves squared fidelity $> 0.730085$ (`> 0.7268` under the coarse bin bound), strictly exceeding the clipped upper bounds $\le 0.7184155$ at $K \le 2^{128}$ and $\le 0.7300795$ at $K \le 2^{136}$ (a cap 256 times as large as in `v1.0.0`), even when allowing rank $N$ on each cut. Both finite matrix-rank partial-transpose upper bounds are now proved unconditionally in Lean 4.34.1 over any `RCLike` field ($\mathbb R$ or $\mathbb C$) with zero undischarged scalar premises.
4. **Product Sobolev minimax exponents (Section 7):** For products of $k$ kernels in the anisotropic Sobolev ball with $B_p = \|(1/s_j)_j\|_p$, $e_r(\infty) = r^{-1/B_2 + o(1)}$ and, for $1\le C_r=r^{o(1)}$, $e_r(C_r) = r^{-1/B_1 + o(1)}$ (in particular $-s/\sqrt{2}$ vs $-s/2$ for the Fall 2026 Latent Seminar isotropic product class).

## Verification & Formalization Scope

- **Python certificate checks** use integer and rational arithmetic (`recount.py`, `verify.py`, `harmonic.py`). The separate `stress.py` diagnostics include floating-point comparisons. All scripts use only the standard library and are `PYTHONOPTIMIZE=1` (`-O`) safe. The suite cross-checks all 325,001 odd-subset counts $D_2(M)$ via Jacobi triangular recurrence against `states.txt` (digest `156bf0f24e949c852e8ab4de6a3cce63af3010aed9bc5823417a6e92a3879835`), enforces strict schema/range bounds ($0 \le a_i \le b_i \le 325000$, $b_i \ge 1$) and cryptographic SHA-256 binding on `widths.tsv` and `rectangles.tsv`, certifies the sharpened finite separation ($> 0.730085$ vs $\le 0.7184155$ at $K \le 2^{128}$ and $\le 0.7300795$ at $K \le 2^{136}$, matching `arithmetic.txt` byte-for-byte), and rejects 20/20 negative tamper controls (3 in `recount.py`, 8 in `verify.py` and 9 in `harmonic.py`).
- **Lean 4.34.1 formalization (41 public theorems across 5 modules):** Kernel-checked with Lean `v4.34.1` + Mathlib `d13f23b723b8` (`-DwarningAsError=true`, 0 `sorry`, 0 warnings, exclusively `[propext, Classical.choice, Quot.sound]`):
  - `CrownJewel3.lean` (19 theorems, `lean_check.stdout`): critical threshold $b^* = (\sqrt{2}-1)/2 \in (0.207106, 0.207107)$, exact Lebesgue interval integral matching Eq. (9), endpoints $1/2$ and $\pi/4$, strict sub-$\pi/4$ gap for every $0 \le b < b^*$, $m=1024, \ell=128$ scalar bounds, and Sobolev exponent gaps.
  - `Cancellation.lean`, `Harmonic.lean`, `Statement.lean` (18 theorems, `lean_transversal.stdout`): real and complex matrix-rank partial-transpose clipped cancellation converse over any `RCLike` field, including general finite transversal families (`clipped_transversal`), the two-cut partial transpose (`two_cuts`), and the harmonic target theorem `checked_target` with variable wire dimension, fixed rank bounds and four scalar premises.
  - `HarmonicPremises.lean` (4 theorems, `lean_premises.stdout`): unconditional 1D derivative-telescoping proofs of $710.359 \le H_{2^{1024}} \le 710.3601$, $D(128) \ge 143294$, and $D(136) \ge 137418$, discharging all four scalar premises of `checked_target` to yield the finite matrix-rank theorem with no remaining target estimates `unconditional_finite_harmonic_2pow1024`.
- **Verification boundary.** The flat converse uses [ATG], uniform padding uses [EG], and the quantitative count invokes [BE] as cited in `PAPER.md`. The finite crossing construction uses [EG] or Khoruzhii’s Lemma 1. Bin projection, rigidity and shell inversion remain paper proofs. Python verifies finite rank charges and a lower bound on retained mass.

## Quick Replay

Run in the bundle directory with Python 3.9 or later, Bash and shasum. The script regenerates both tables in a temporary directory, runs the arithmetic checks and inspects the counts, distinct lines and format of three saved Lean receipts. It does not invoke Lean or compare theorem names with source. Source verification requires Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```bash
bash verify_all.sh
```

# Approximation by sums across transversal cuts

**Ainders Math Lab** — Anders Houlberg, with Joan, Astra, Anton & Gemini ([ainders.dk](https://ainders.dk))  
Release: `v1.0.0` (14 December 2026)

## Overview

For tensor products of $k \ge 2$ bipartite pure states approximated by sums across all $2^{k-1}$ transversal cuts with per-cut or total rank budget $R_n = 2^{n\rho + o(n)}$ and cancellation ratio $K = \sum_s \|X_s\|_F / \|\sum_s X_s\|_F$:

1. **Distribution laws (Theorem 1)**. Suppose the vector of normalized log Schmidt indices converges in law to $A$. Take $p=2$ without a cap and $p=1$ for caps $1\le C_n=2^{o(n)}$. If $\Pr(\|A\|_p=\rho)=0$, optimal squared fidelity tends to $\Pr(\|A\|_p\le\rho)$. At a boundary atom, (1) gives separate lower and upper bounds.
2. **Harmonic spectra & joint cancellation obstruction (Theorem 2 & Section 5):** For two van Dam–Hayden harmonic states of dimension $N$ at rank $R = N$, optimal limiting squared fidelity drops from $\pi/4$ (unrestricted) to $1/2$ (subpolynomial cancellation). Under $K \le N^{b+o(1)}$, the limsup of squared fidelity is bounded by the unit-square area of $\{x^2 + y^2 \le 1,\; x + y \le 1 + 2b\}$, yielding the closed-form area formula (Eq. 9) and forcing $K \ge N^{(\sqrt{2}-1)/2 - o(1)}$ (`0.20710678...`) to attain $\pi/4$.
3. **Certified finite-$N$ separation ($N = 2^{1024}$, Section 6):** Total unrestricted rank $\le N$ achieves squared fidelity $> 0.7268$, strictly exceeding the upper bound $< 0.7243$ even when allowing rank $N$ on each cut subject to $K \le N^{1/8}$.
4. **Product Sobolev minimax exponents (Section 7):** For products of $k$ kernels in the anisotropic Sobolev ball with $B_p = \|(1/s_j)_j\|_p$, $e_r(\infty) = r^{-1/B_2 + o(1)}$ and, for $1\le C_r=r^{o(1)}$, $e_r(C_r) = r^{-1/B_1 + o(1)}$ (in particular $-s/\sqrt{2}$ vs $-s/2$ for the Fall 2026 Latent Seminar isotropic product class).

## Verification & Formalization Scope

- **Hardened Python exact-arithmetic verification (`recount.py`, `verify.py`, `stress.py`):** Zero third-party dependencies, `PYTHONOPTIMIZE=1` (`-O`) safe. Cross-checks all 325,001 odd-subset counts $D_2(M)$ via Jacobi triangular recurrence against `states.txt` (digest `156bf0f24e949c852e8ab4de6a3cce63af3010aed9bc5823417a6e92a3879835`), enforces strict schema/range bounds ($0 \le a_i \le b_i \le 325000$, $b_i \ge 1$) and cryptographic SHA-256 binding on `widths.tsv` before lookup, verifies all 1,920 rectangle rows and exact rational separation at $m = 1024$, and rejects 11/11 in-memory tamper controls (including negative-index wraparound and in-range forged capacities).
- **Lean 4.34.1 geometric converse core (`CrownJewel3.lean`, 19/19 theorems):** Kernel-checked with Lean `v4.34.1` + Mathlib `d13f23b723b8`, 0 `sorry`, 0 warnings, exclusively `[propext, Classical.choice, Quot.sound]`. Verifies the critical threshold $b^* = (\sqrt{2}-1)/2 \in (0.207106, 0.207107)$, the exact Lebesgue interval integral $\int_0^1 \min(\sqrt{1-x^2}, 1+2b-x)\,dx$ matching Eq. (9), exact endpoints $1/2$ and $\pi/4$, strict sub-$\pi/4$ gap for every $0 \le b < b^*$, the $m=1024, \ell=128$ scalar bounds, and the Sobolev exponent gaps.
- **Boundary:** The flat converse, bin projection, uniform padding / Berry–Esseen count, rigidity, and shell inversion remain analytic paper proofs conditional on OpenAI's Euclidean Geometry and Arithmetic Tensor Geometry preprints.

## Quick Replay

Run in the bundle directory with Python 3.9 or later, Bash and shasum. The script regenerates both tables in a temporary directory, runs the arithmetic checks and inspects the saved Lean receipt. Compiling the Lean source requires a separate Lean 4.34.1 environment with Mathlib.

```bash
bash verify_all.sh
```

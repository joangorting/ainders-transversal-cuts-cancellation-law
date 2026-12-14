/-
  HarmonicPremises.lean — Unconditional Lean 4.34.1 Discharge of ALL FOUR Target Scalar
  Premises (`H` enclosure and `D 128`, `D 136` lower bounds) at `N = 2^1024` for Paper 2
  (`Approximation by sums across transversal cuts`).

  Imports `Statement.lean` (`Transversal.checked_target`) and discharges all four scalar
  hypotheses unconditionally using ONLY elementary 1D derivatives (`HasDerivAt`,
  `antitoneOn_of_deriv_nonpos`) and finite telescoping sums — ZERO 2D measure theory,
  ZERO external tables, ZERO `sorry`, ZERO warnings (`-DwarningAsError=true`),
  exclusively `[propext, Classical.choice, Quot.sound]`.

  Main exported theorems:
  1. `harmonic_2pow1024_bounds`:
       `710359 / 1000 ≤ Transversal.harmonic (2 ^ 1024) ∧ Transversal.harmonic (2 ^ 1024) ≤ 7103601 / 10000`
  2. `deficit_2pow1024_128_ge`:
       `143294 ≤ Transversal.deficit (2 ^ 1024) 128`
  3. `deficit_2pow1024_136_ge`:
       `137418 ≤ Transversal.deficit (2 ^ 1024) 136`
  4. `unconditional_finite_harmonic_2pow1024`:
       For EVERY `RCLike 𝕜` (`ℝ` or `ℂ`) and EVERY `A B : Matrix (Fin (2^1024) × Fin (2^1024)) ... 𝕜`
       with `A.rank ≤ 2^1024`, `(partialTranspose B).rank ≤ 2^1024`, and `‖A + B‖_F = 1`:
         `(‖A‖_F + ‖B‖_F ≤ 2^128 → f ≤ 7184155 / 10000000) ∧`
         `(‖A‖_F + ‖B‖_F ≤ 2^136 → f ≤ 7300795 / 10000000)`
       with ZERO undischarged scalar premises!
-/

import Statement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace HarmonicPremises

open Real Transversal

/-! ## Section 1: Elementary 1D Derivative-Telescoping Lemmas -/

private lemma hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * √x)) x := by
  have h := Real.hasDerivAt_rpow_const (x := x) (p := (1 / 2 : ℝ)) (Or.inl hx.ne')
  have heq : Real.sqrt = fun y => y ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
  rw [heq]
  convert h using 1
  dsimp only
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le]
  field_simp

/-- If `f` is antitone on `[a, b]` and `F` has derivative `f` on `(a, b)` and is continuous
on `[a, b]`, then `F b - F a ≤ (b - a) * f a`. -/
private lemma antideriv_sub_le_mul_left {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AntitoneOn f (Set.Icc a b))
    (hcont : ContinuousOn F (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x) :
    F b - F a ≤ (b - a) * f a := by
  let g : ℝ → ℝ := fun x => F x - (x - a) * f a
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hcont.sub ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc a b)) := by
    rw [interior_Icc]
    intro x hx
    exact ((hderiv x hx).fun_sub
      (((hasDerivAt_id x).sub_const a).mul_const (f a))).differentiableAt.differentiableWithinAt
  have hg_nonpos : ∀ x ∈ interior (Set.Icc a b), deriv g x ≤ 0 := by
    rw [interior_Icc]
    intro x hx
    have hd : HasDerivAt g (f x - 1 * f a) x :=
      (hderiv x hx).fun_sub (((hasDerivAt_id x).sub_const a).mul_const (f a))
    rw [hd.deriv, one_mul]
    have hle : f x ≤ f a := hf (Set.left_mem_Icc.mpr hab) (Set.Ioo_subset_Icc_self hx) hx.1.le
    linarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont hg_diff hg_nonpos
  have hgb : g b ≤ g a := hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp only [g] at hgb
  linarith

/-- Same telescoping step with unit step `b = a + 1`, allowing a single interior split point `c`. -/
private lemma antideriv_unit_step_split {f F : ℝ → ℝ} {a c : ℝ}
    (hf : AntitoneOn f (Set.Icc a (a + 1)))
    (hcont : ContinuousOn F (Set.Icc a (a + 1)))
    (hderiv : ∀ x ∈ Set.Ioo a (a + 1), x ≠ c → HasDerivAt F (f x) x) :
    F (a + 1) - F a ≤ f a := by
  by_cases hc : c ∈ Set.Ioo a (a + 1)
  · have h1 : F c - F a ≤ (c - a) * f a :=
      antideriv_sub_le_mul_left hc.1.le
        (hf.mono (Set.Icc_subset_Icc_right hc.2.le))
        (hcont.mono (Set.Icc_subset_Icc_right hc.2.le))
        (fun x hx => hderiv x ⟨hx.1, hx.2.trans hc.2⟩ hx.2.ne)
    have h2 : F (a + 1) - F c ≤ (a + 1 - c) * f c :=
      antideriv_sub_le_mul_left hc.2.le
        (hf.mono (Set.Icc_subset_Icc_left hc.1.le))
        (hcont.mono (Set.Icc_subset_Icc_left hc.1.le))
        (fun x hx => hderiv x ⟨hc.1.trans hx.1, hx.2⟩ hx.1.ne')
    have hfc : f c ≤ f a := hf (Set.left_mem_Icc.mpr (by linarith)) (Set.Ioo_subset_Icc_self hc) hc.1.le
    have hpos : 0 ≤ a + 1 - c := by linarith [hc.2]
    nlinarith
  · have h := antideriv_sub_le_mul_left (by linarith : a ≤ a + 1) hf hcont
      (fun x hx => hderiv x hx (fun hxc => hc (hxc ▸ hx)))
    linarith

/-- Finite telescoping sum for `Ico m n`: `F n - F m ≤ ∑ k ∈ Ico m n, f k`. -/
private lemma antideriv_sum_Ico {f F : ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hstep : ∀ k : ℕ, m ≤ k → k < n → F (k + 1 : ℝ) - F (k : ℝ) ≤ f (k : ℝ)) :
    F (n : ℝ) - F (m : ℝ) ≤ ∑ k ∈ Finset.Ico m n, f (k : ℝ) := by
  have htel : ∑ k ∈ Finset.Ico m n, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) = F (n : ℝ) - F (m : ℝ) :=
    Finset.sum_Ico_sub (fun k : ℕ => F (k : ℝ)) hmn
  rw [← htel]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_Ico] at hk
  simpa only [Nat.cast_add, Nat.cast_one] using hstep k hk.1 hk.2

/-! ## Section 2: Unconditional Harmonic Number Bounds at `N = 2^1024` -/

private lemma hasDerivAt_log_one_add_div_one_sub {x : ℝ} (h1px : 0 < 1 + x) (h1mx : 0 < 1 - x) :
    HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hnum : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
  have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hq := hnum.fun_div hden h1mx.ne'
  have hlog := hq.log (div_pos h1px h1mx).ne'
  convert hlog using 1
  field_simp [h1px.ne', h1mx.ne', h1x2.ne']
  ring

private lemma log_div_le_two_mul_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t / (1 - t ^ 2) := by
  let g : ℝ → ℝ := fun x => 2 * x / (1 - x ^ 2) - Real.log ((1 + x) / (1 - x))
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (4 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun y : ℝ => 2 * y / (1 - y ^ 2))
        ((2 * (1 - x ^ 2) - 2 * x * (-(2 * x))) / (1 - x ^ 2) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
      exact hnum.fun_div hden h1x2.ne'
    have hd2 := hasDerivAt_log_one_add_div_one_sub h1px h1mx
    have hsub := hd1.fun_sub hd2
    convert hsub using 1
    field_simp [h1x2.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x (interior_subset hx)).deriv]
        positivity)
  have hg0 : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  dsimp only [g] at hg0
  norm_num at hg0
  linarith

private lemma two_mul_le_log_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let h : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt h (2 * x ^ 2 / (1 - x ^ 2)) x := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
    have hd1 := hasDerivAt_log_one_add_div_one_sub h1px h1mx
    have hd2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hsub := hd1.fun_sub hd2
    convert hsub using 1
    field_simp [h1x2.ne']
    ring
  have hmono : MonotoneOn h (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv x (interior_subset hx)).deriv]
        have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [(interior_subset hx).1, (interior_subset hx).2]
        positivity)
  have hh0 : h 0 ≤ h t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  dsimp only [h] at hh0
  norm_num at hh0
  linarith

private lemma log_step_le_avg {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℝ) / k) ≤ (1 / (k : ℝ) + 1 / (k + 1 : ℝ)) / 2 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set t : ℝ := 1 / (2 * (k : ℝ) + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one (by linarith)]
    linarith
  have h := log_div_le_two_mul_div ht0 ht1
  have h1 : (1 + t) / (1 - t) = ((k : ℝ) + 1) / k := by
    dsimp only [t]; field_simp; ring
  have h2 : 2 * t / (1 - t ^ 2) = (1 / (k : ℝ) + 1 / ((k : ℝ) + 1)) / 2 := by
    have hden : 1 - t ^ 2 = (4 * (k : ℝ) * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 1) ^ 2 := by
      dsimp only [t]; field_simp; ring
    rw [hden]
    dsimp only [t]
    field_simp
    ring
  rw [h1, h2] at h
  exact h

private lemma inv_le_log_mid {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) ≤ Real.log ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  set t : ℝ := 1 / (2 * (k : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one (by linarith)]
    linarith
  have h := two_mul_le_log_div ht0 ht1
  have h1 : (1 + t) / (1 - t) = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1) := by
    dsimp only [t]; field_simp
  have h2 : 2 * t = 1 / (k : ℝ) := by
    dsimp only [t]; field_simp
  rw [h1, h2] at h
  exact h

private lemma harmonic_eq_Ico (n : ℕ) :
    harmonic n = ∑ k ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / (k : ℝ) := by
  unfold harmonic weight
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) n]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring_nf

private lemma harmonic_16_val : harmonic 16 = 2436559 / 720720 := by
  rw [harmonic_eq_Ico]
  norm_num [Finset.sum_Ico_succ_top]

/-- Generic enclosure for `harmonic N` whenever `17 ≤ N` (keeps `N` opaque to tactics). -/
private lemma harmonic_enclosure_general {N : ℕ} (h17N : 17 ≤ N) :
    harmonic 16 + (Real.log (N : ℝ) - Real.log 16) - 1 / 32 ≤ harmonic N ∧
    harmonic N ≤ harmonic 16 + (Real.log (2 * (N : ℝ) + 1) - Real.log 33) := by
  have h16N : 16 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsplit : harmonic N = harmonic 16 + ∑ k ∈ Finset.Ico 17 (N + 1), (1 : ℝ) / (k : ℝ) := by
    rw [harmonic_eq_Ico N, harmonic_eq_Ico 16,
      ← Finset.sum_Ico_consecutive (f := fun k : ℕ => (1 : ℝ) / (k : ℝ))
        (by omega : 1 ≤ 17) (by omega : 17 ≤ N + 1)]
  constructor
  · have htel : ∑ k ∈ Finset.Ico 16 N, Real.log (((k : ℝ) + 1) / (k : ℝ)) =
        Real.log (N : ℝ) - Real.log 16 := by
      have h1 : ∀ k ∈ Finset.Ico 16 N,
          Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [Real.log_div hk1 hk0, Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_Ico_sub (fun k : ℕ => Real.log (k : ℝ)) h16N]
      norm_num
    have hsum_le : Real.log (N : ℝ) - Real.log 16 ≤
        ∑ k ∈ Finset.Ico 16 N, ((1 : ℝ) / (k : ℝ) + (1 : ℝ) / ((k : ℝ) + 1)) / 2 := by
      rw [← htel]
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact log_step_le_avg (by omega)
    have hsum_id :
        ∑ k ∈ Finset.Ico 16 N, ((1 : ℝ) / (k : ℝ) + (1 : ℝ) / ((k : ℝ) + 1)) / 2 =
        (∑ k ∈ Finset.Ico 17 (N + 1), (1 : ℝ) / (k : ℝ)) + (1 / 16 - 1 / (N : ℝ)) / 2 := by
      have hshift : ∑ k ∈ Finset.Ico 16 N, (1 : ℝ) / ((k : ℝ) + 1) =
          ∑ k ∈ Finset.Ico 17 (N + 1), (1 : ℝ) / (k : ℝ) := by
        rw [← Finset.sum_Ico_add' (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) 16 N 1]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; rfl
      have hfirst : ∑ k ∈ Finset.Ico 16 N, (1 : ℝ) / (k : ℝ) =
          (∑ k ∈ Finset.Ico 17 (N + 1), (1 : ℝ) / (k : ℝ)) + (1 / 16 - 1 / (N : ℝ)) := by
        have hA := Finset.sum_Ico_consecutive (f := fun k : ℕ => (1 : ℝ) / (k : ℝ))
          (by omega : 16 ≤ 17) h17N
        have hB := Finset.sum_Ico_consecutive (f := fun k : ℕ => (1 : ℝ) / (k : ℝ))
          h17N (by omega : N ≤ N + 1)
        simp only [Finset.sum_Ico_succ_top (le_refl 16), Finset.Ico_self, Finset.sum_empty, zero_add,
          Finset.sum_Ico_succ_top (le_refl N), Nat.cast_ofNat] at hA hB
        linarith
      rw [← Finset.sum_div, Finset.sum_add_distrib, hshift, hfirst]
      ring
    have hinvN : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith
  · have htel : ∑ k ∈ Finset.Ico 17 (N + 1),
        Real.log ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) =
        Real.log (2 * (N : ℝ) + 1) - Real.log 33 := by
      have h1 : ∀ k ∈ Finset.Ico 17 (N + 1),
          Real.log ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) - 1)) =
          Real.log (2 * ((k + 1 : ℕ) : ℝ) - 1) - Real.log (2 * (k : ℝ) - 1) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hpos1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
          have : (17 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          linarith
        rw [Real.log_div hpos1.ne' hpos2.ne']
        congr 2
        push_cast; ring
      rw [Finset.sum_congr rfl h1,
        Finset.sum_Ico_sub (fun k : ℕ => Real.log (2 * (k : ℝ) - 1)) (by omega : 17 ≤ N + 1)]
      push_cast
      have h33 : (2 : ℝ) * 17 - 1 = 33 := by norm_num
      have htop : (2 : ℝ) * ((N : ℝ) + 1) - 1 = 2 * (N : ℝ) + 1 := by ring
      rw [h33, htop]
    have hsum_le : ∑ k ∈ Finset.Ico 17 (N + 1), (1 : ℝ) / (k : ℝ) ≤
        Real.log (2 * (N : ℝ) + 1) - Real.log 33 := by
      rw [← htel]
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact inv_le_log_mid (by omega)
    linarith

private lemma pow2_le_pow2 {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right Nat.zero_lt_two h

/--
**Theorem 1 (Unconditional Harmonic Number Enclosure at `N = 2^1024`):**
`710359 / 1000 ≤ Transversal.harmonic (2 ^ 1024) ≤ 7103601 / 10000`.
-/
theorem harmonic_2pow1024_bounds :
    710359 / 1000 ≤ harmonic (2 ^ 1024) ∧ harmonic (2 ^ 1024) ≤ 7103601 / 10000 := by
  have h17N : 17 ≤ 2 ^ 1024 :=
    Nat.le_trans (show 17 ≤ 2 ^ 5 by decide) (pow2_le_pow2 (show 5 ≤ 1024 by decide))
  obtain ⟨hlo, hhi⟩ := harmonic_enclosure_general h17N
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hH16 : harmonic 16 = 2436559 / 720720 := harmonic_16_val
  have hNcast : ((2 ^ 1024 : ℕ) : ℝ) = (2 : ℝ) ^ (1024 : ℕ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · have hlogN : Real.log ((2 ^ 1024 : ℕ) : ℝ) - Real.log 16 = 1020 * Real.log 2 := by
      have h2 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [hNcast, h2, Real.log_pow, Real.log_pow]
      ring
    linarith
  · have hpos : (0 : ℝ) < 2 * ((2 ^ 1024 : ℕ) : ℝ) := by rw [hNcast]; positivity
    have hlog_top : Real.log (2 * ((2 ^ 1024 : ℕ) : ℝ) + 1) ≤
        1025 * Real.log 2 + 1 / (2 * ((2 ^ 1024 : ℕ) : ℝ)) := by
      have hmul : 2 * ((2 ^ 1024 : ℕ) : ℝ) + 1 =
          (2 * ((2 ^ 1024 : ℕ) : ℝ)) * (1 + 1 / (2 * ((2 ^ 1024 : ℕ) : ℝ))) := by
        field_simp [hpos.ne']
      rw [hmul, Real.log_mul hpos.ne' (by positivity)]
      have hlog1 : Real.log (1 + 1 / (2 * ((2 ^ 1024 : ℕ) : ℝ))) ≤
          1 / (2 * ((2 ^ 1024 : ℕ) : ℝ)) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h2N : Real.log (2 * ((2 ^ 1024 : ℕ) : ℝ)) = 1025 * Real.log 2 := by
        rw [hNcast, ← pow_succ', Real.log_pow]
        push_cast; rfl
      linarith
    have hlog33 : 5 * Real.log 2 + 2 / 65 ≤ Real.log 33 := by
      have h33 : (33 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * (33 / 32) := by norm_num
      rw [h33, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      have hstep := two_mul_le_log_div (t := 1 / 65) (by norm_num) (by norm_num)
      have hq : (1 + (1 : ℝ) / 65) / (1 - (1 : ℝ) / 65) = 33 / 32 := by norm_num
      rw [hq] at hstep
      linarith
    have hsmall : 1 / (2 * ((2 ^ 1024 : ℕ) : ℝ)) ≤ 1 / 1000000 := by
      have hbig : (1000000 : ℝ) ≤ 2 * ((2 ^ 1024 : ℕ) : ℝ) := by
        have hnat : 1000000 ≤ 2 ^ 1024 :=
          Nat.le_trans (show 1000000 ≤ 2 ^ 20 by decide) (pow2_le_pow2 (show 20 ≤ 1024 by decide))
        have hreal : (1000000 : ℝ) ≤ ((2 ^ 1024 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [hreal]
      exact one_div_le_one_div_of_le (by norm_num) hbig
    linarith

/-! ## Section 3: Unconditional Deficit Lower Bounds at `N = 2^1024` (`l = 128, 136`) -/

/-- Exact scalar loss kernel `ϕ(v) = 1/v - max(1/√v - 1/sT, 0)^2` (nonnegative & antitone on `v > 0`). -/
private def phiK (sT v : ℝ) : ℝ :=
  1 / v - (max (1 / √v - 1 / sT) 0) ^ 2

private lemma phiK_eq_lo {sT v : ℝ} (hsT : 0 < sT) (hv : 0 < v) (hle : v ≤ sT ^ 2) :
    phiK sT v = 2 / (√v * sT) - 1 / sT ^ 2 := by
  have hsq : √v ≤ sT := by
    have : √v ≤ √(sT ^ 2) := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq hsT.le] at this
  have hge : 1 / sT ≤ 1 / √v := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hv) hsq
  unfold phiK
  rw [max_eq_left (sub_nonneg.mpr hge)]
  have hsqv : (√v) ^ 2 = v := Real.sq_sqrt hv.le
  field_simp [hv.ne', hsT.ne', (Real.sqrt_pos.mpr hv).ne']
  nlinarith [hsqv]

private lemma phiK_eq_hi {sT v : ℝ} (hsT : 0 < sT) (hge : sT ^ 2 ≤ v) :
    phiK sT v = 1 / v := by
  have hsq : sT ≤ √v := by
    have : √(sT ^ 2) ≤ √v := Real.sqrt_le_sqrt hge
    rwa [Real.sqrt_sq hsT.le] at this
  have hle : 1 / √v ≤ 1 / sT := one_div_le_one_div_of_le hsT hsq
  unfold phiK
  rw [max_eq_right (sub_nonpos.mpr hle)]
  ring

private lemma phiK_nonneg {sT v : ℝ} (hsT : 0 < sT) (hv : 0 < v) : 0 ≤ phiK sT v := by
  rcases le_total v (sT ^ 2) with hle | hge
  · rw [phiK_eq_lo hsT hv hle]
    have hsq : √v ≤ sT := by
      have := Real.sqrt_le_sqrt hle; rwa [Real.sqrt_sq hsT.le] at this
    have h1 : 1 / sT ^ 2 ≤ 1 / (√v * sT) :=
      one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr hv) hsT) (by nlinarith)
    have h2 : 2 / (√v * sT) = 2 * (1 / (√v * sT)) := by ring
    have h3 : (0 : ℝ) ≤ 1 / sT ^ 2 := by positivity
    linarith
  · rw [phiK_eq_hi hsT hge]; positivity

private lemma phiK_antitone {sT : ℝ} (hsT : 0 < sT) :
    AntitoneOn (phiK sT) (Set.Ioi 0) := by
  intro u hu v hv huv
  have hu' : 0 < u := hu
  have hv' : 0 < v := hv
  rcases le_total u (sT ^ 2) with huT | hTu <;> rcases le_total v (sT ^ 2) with hvT | hTv
  · rw [phiK_eq_lo hsT hu' huT, phiK_eq_lo hsT hv' hvT]
    have hsqrt : √u ≤ √v := Real.sqrt_le_sqrt huv
    have hmul : √u * sT ≤ √v * sT := mul_le_mul_of_nonneg_right hsqrt hsT.le
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (mul_pos (Real.sqrt_pos.mpr hu') hsT) hmul
    linarith
  · rw [phiK_eq_lo hsT hu' huT, phiK_eq_hi hsT hTv]
    have h1 : 1 / v ≤ 1 / sT ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hsT) hTv
    have hsqrt : √u ≤ sT := by
      have := Real.sqrt_le_sqrt huT; rwa [Real.sqrt_sq hsT.le] at this
    have h2 : 1 / sT ^ 2 ≤ 1 / (√u * sT) :=
      one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr hu') hsT) (by nlinarith)
    have h3 : 2 / (√u * sT) = 2 * (1 / (√u * sT)) := by ring
    linarith
  · have heq : u = v := by linarith
    subst heq
    exact le_refl _
  · rw [phiK_eq_hi hsT hTu, phiK_eq_hi hsT hTv]
    exact one_div_le_one_div_of_le hu' huv

/-- Exact 1D inner antiderivative `G(sT, x, y)` satisfying `∂_y G = phiK sT (x * y)`. -/
private def innerG (sT x y : ℝ) : ℝ :=
  if x * y ≤ sT ^ 2 then
    4 * √y / (√x * sT) - y / sT ^ 2
  else
    (3 + Real.log (x * y) - Real.log (sT ^ 2)) / x

private lemma innerG_continuousOn {sT x : ℝ} (hsT : 0 < sT) (hx : 0 < x) :
    ContinuousOn (innerG sT x) (Set.Ioi 0) := by
  let f1 : ℝ → ℝ := fun y => 4 * √y / (√x * sT) - y / sT ^ 2
  let f2 : ℝ → ℝ := fun y => (3 + Real.log (x * y) - Real.log (sT ^ 2)) / x
  have hmatch : f1 (sT ^ 2 / x) = f2 (sT ^ 2 / x) := by
    dsimp only [f1, f2]
    have hxne : x ≠ 0 := hx.ne'
    have hsq : √(sT ^ 2 / x) = sT / √x := by
      rw [Real.sqrt_div (sq_nonneg sT), Real.sqrt_sq hsT.le]
    rw [hsq, mul_div_cancel₀ _ hxne, add_sub_cancel_right]
    have hsqx : √x * √x = x := Real.mul_self_sqrt hx.le
    field_simp [hsT.ne', (Real.sqrt_pos.mpr hx).ne', hxne]
    nlinarith [hsqx]
  have hf1 : ContinuousOn f1 (Set.Ioi 0) := by
    fun_prop
  have hf2 : ContinuousOn f2 (Set.Ioi 0) := by
    intro y hy
    have hxy : x * y ≠ 0 := (mul_pos hx hy).ne'
    exact ((((continuousAt_const.add ((continuousAt_const.mul continuousAt_id).log hxy)).sub
      continuousAt_const).div_const x)).continuousWithinAt
  have heq : Set.EqOn (innerG sT x) (fun y => if y ≤ sT ^ 2 / x then f1 y else f2 y) (Set.Ioi 0) := by
    intro y _
    unfold innerG
    have hiff : x * y ≤ sT ^ 2 ↔ y ≤ sT ^ 2 / x := by
      rw [le_div_iff₀' hx]
    simp only [hiff, f1, f2]
  rw [continuousOn_congr heq]
  intro y hy
  have hcont : ContinuousAt (fun z => if z ≤ sT ^ 2 / x then f1 z else f2 z) y := by
    rcases lt_trichotomy y (sT ^ 2 / x) with hlt | rfl | hgt
    · exact (hf1.continuousAt (Ioi_mem_nhds hy)).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Iio (sT ^ 2 / x), Iio_mem_nhds hlt,
          fun z (hz : z < sT ^ 2 / x) => by simp [le_of_lt hz]⟩)
    · have h1 := hf1.continuousAt (Ioi_mem_nhds hy)
      have h2 := hf2.continuousAt (Ioi_mem_nhds hy)
      rw [Metric.continuousAt_iff] at h1 h2 ⊢
      intro ε hε
      obtain ⟨δ1, hδ1, H1⟩ := h1 ε hε
      obtain ⟨δ2, hδ2, H2⟩ := h2 ε hε
      refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun z hz => ?_⟩
      by_cases hle : z ≤ sT ^ 2 / x
      · simp only [hle, ↓reduceIte, le_refl]
        exact H1 (lt_of_lt_of_le hz (min_le_left _ _))
      · simp only [hle, ↓reduceIte, le_refl, hmatch]
        exact H2 (lt_of_lt_of_le hz (min_le_right _ _))
    · exact (hf2.continuousAt (Ioi_mem_nhds hy)).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi (sT ^ 2 / x), Ioi_mem_nhds hgt,
          fun z (hz : sT ^ 2 / x < z) => by simp [not_le.mpr hz]⟩)
  exact hcont.continuousWithinAt

private lemma innerG_hasDerivAt {sT x y : ℝ} (hsT : 0 < sT) (hx : 0 < x) (hy : 0 < y)
    (hne : y ≠ sT ^ 2 / x) :
    HasDerivAt (innerG sT x) (phiK sT (x * y)) y := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hxy : x * y < sT ^ 2 := (lt_div_iff₀' hx).mp hlt
    have heq : innerG sT x =ᶠ[nhds y] (fun z => 4 * √z / (√x * sT) - z / sT ^ 2) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      unfold innerG
      have hz' : x * z ≤ sT ^ 2 := le_of_lt ((lt_div_iff₀' hx).mp hz)
      simp [hz']
    rw [phiK_eq_lo hsT (mul_pos hx hy) hxy.le]
    have hd1 : HasDerivAt (fun z : ℝ => 4 * √z / (√x * sT))
        (4 * (1 / (2 * √y)) / (√x * sT)) y :=
      ((hasDerivAt_sqrt_pos hy).const_mul 4).div_const (√x * sT)
    have hd2 : HasDerivAt (fun z : ℝ => z / sT ^ 2) (1 / sT ^ 2) y :=
      (hasDerivAt_id y).div_const (sT ^ 2)
    have hsub := (hd1.fun_sub hd2).congr_of_eventuallyEq heq
    convert hsub using 1
    rw [Real.sqrt_mul hx.le]
    field_simp [(Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr hy).ne', hsT.ne']
    ring
  · have hxy : sT ^ 2 < x * y := (div_lt_iff₀' hx).mp hgt
    have heq : innerG sT x =ᶠ[nhds y] (fun z => (3 + Real.log (x * z) - Real.log (sT ^ 2)) / x) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      unfold innerG
      have hz' : ¬ x * z ≤ sT ^ 2 := not_le.mpr ((div_lt_iff₀' hx).mp hz)
      simp [hz']
    rw [phiK_eq_hi hsT hxy.le]
    have hdlog : HasDerivAt (fun z : ℝ => Real.log (x * z)) (x / (x * y)) y := by
      have hm : HasDerivAt (fun z : ℝ => x * z) x y := by
        simpa using (hasDerivAt_id y).const_mul x
      exact hm.log (mul_pos hx hy).ne'
    have hnum : HasDerivAt (fun z : ℝ => 3 + Real.log (x * z) - Real.log (sT ^ 2))
        (x / (x * y)) y := by
      have h1 := ((hasDerivAt_const y (3 : ℝ)).fun_add hdlog).fun_sub
        (hasDerivAt_const y (Real.log (sT ^ 2)))
      simpa only [zero_add, sub_zero] using h1
    have hd := (hnum.div_const x).congr_of_eventuallyEq heq
    convert hd using 1
    field_simp [hx.ne', hy.ne']

/-- Inner telescoping bound: for every `x > 0`, `innerG sT x N - innerG sT x 1 ≤ ∑_{j=1}^N phiK sT (x * j)`. -/
private lemma innerG_le_sum {sT x : ℝ} (hsT : 0 < sT) (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    innerG sT x (N : ℝ) - innerG sT x 1 ≤
      ∑ j ∈ Finset.Ico 1 (N + 1), phiK sT (x * (j : ℝ)) := by
  have hIco : innerG sT x (N : ℝ) - innerG sT x 1 ≤
      ∑ j ∈ Finset.Ico 1 N, phiK sT (x * (j : ℝ)) := by
    have h := antideriv_sum_Ico (f := fun y => phiK sT (x * y)) (F := innerG sT x) hN (by
      intro k hk1 _
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      exact antideriv_unit_step_split
        (f := fun y => phiK sT (x * y)) (F := innerG sT x) (a := (k : ℝ)) (c := sT ^ 2 / x)
        (fun u hu v hv huv =>
          phiK_antitone hsT (mul_pos hx (lt_of_lt_of_le hkpos hu.1))
            (mul_pos hx (lt_of_lt_of_le hkpos hv.1)) (mul_le_mul_of_nonneg_left huv hx.le))
        ((innerG_continuousOn hsT hx).mono (fun y hy => lt_of_lt_of_le hkpos hy.1))
        (fun y hy hne => innerG_hasDerivAt hsT hx (lt_trans hkpos hy.1) hne))
    simpa only [Nat.cast_one] using h
  have hnonneg : 0 ≤ phiK sT (x * (N : ℝ)) :=
    phiK_nonneg hsT (mul_pos hx (by exact_mod_cast hN))
  have hcons := Finset.sum_Ico_consecutive (f := fun j : ℕ => phiK sT (x * (j : ℝ))) hN (Nat.le_succ N)
  simp only [Finset.sum_Ico_succ_top (le_refl N), Finset.Ico_self, Finset.sum_empty, zero_add] at hcons
  linarith

/-- Outer 1D integrand `psi(sT, N, x) = innerG sT x N - innerG sT x 1`. -/
private def psi (sT N x : ℝ) : ℝ := innerG sT x N - innerG sT x 1

private lemma psi_eq_lo {sT N x : ℝ} (hN : 1 ≤ N) (hxN : x * N ≤ sT ^ 2) (hx : 0 ≤ x) :
    psi sT N x = 4 * (√N - 1) / (√x * sT) - (N - 1) / sT ^ 2 := by
  have hx1 : x ≤ sT ^ 2 := by nlinarith
  unfold psi innerG
  simp only [hxN, mul_one, hx1, ↓reduceIte, Real.sqrt_one]
  ring

private lemma psi_eq_hi {sT N x : ℝ} (hx : 0 < x) (hN : 0 < N)
    (hx1 : x ≤ sT ^ 2) (hxN : sT ^ 2 ≤ x * N) (hsT : 0 < sT) :
    psi sT N x = (3 + Real.log N - Real.log (sT ^ 2) + Real.log x) / x -
      4 / (√x * sT) + 1 / sT ^ 2 := by
  unfold psi innerG
  simp only [mul_one, hx1, ↓reduceIte, Real.sqrt_one]
  rcases eq_or_lt_of_le hxN with heq | hlt
  · simp only [heq.symm, le_refl, ↓reduceIte]
    have hlog : Real.log N - Real.log (sT ^ 2) + Real.log x = 0 := by
      have hm : Real.log (x * N) = Real.log x + Real.log N := Real.log_mul hx.ne' hN.ne'
      rw [← heq] at hm
      linarith
    have hsq : √N = sT / √x := by
      have h1 : √(x * N) = √(sT ^ 2) := by rw [heq]
      rw [Real.sqrt_mul hx.le, Real.sqrt_sq hsT.le] at h1
      exact eq_div_of_mul_eq (Real.sqrt_pos.mpr hx).ne' (by linarith)
    have hsqx : √x * √x = x := Real.mul_self_sqrt hx.le
    rw [hsq, show 3 + Real.log N - Real.log (sT ^ 2) + Real.log x = 3 by linarith]
    field_simp [hx.ne', hsT.ne', (Real.sqrt_pos.mpr hx).ne']
    have h2 : sT ^ 2 = x * N := heq
    nlinarith [hsqx, h2]
  · have hnot : ¬ x * N ≤ sT ^ 2 := not_le.mpr hlt
    simp only [hnot, ↓reduceIte, Real.log_mul hx.ne' hN.ne']
    ring

/-- Outer antiderivative on `[1, M]` (`M = T / N`): `H1'(x) = psi sT N x`. -/
private def outerH1 (sT N x : ℝ) : ℝ :=
  8 * (√N - 1) * √x / sT - (N - 1) * x / sT ^ 2

/-- Outer antiderivative on `[M, N]` (`M = T / N`): `H2'(x) = psi sT N x`. -/
private def outerH2 (sT N x : ℝ) : ℝ :=
  (3 + Real.log N - Real.log (sT ^ 2)) * Real.log x + (1 / 2 : ℝ) * (Real.log x) ^ 2 -
    8 * √x / sT + x / sT ^ 2

private lemma psi_lo_antitone {sT N : ℝ} (hsT : 0 < sT) (hN : 1 ≤ N) :
    AntitoneOn (fun x => 4 * (√N - 1) / (√x * sT) - (N - 1) / sT ^ 2) (Set.Ioi 0) := by
  intro u hu v hv huv
  have h1 : 0 ≤ 4 * (√N - 1) := by
    have : (1 : ℝ) ≤ √N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
    linarith
  have hsq : √u * sT ≤ √v * sT := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt huv) hsT.le
  have hdiv := div_le_div_of_nonneg_left h1 (mul_pos (Real.sqrt_pos.mpr hu) hsT) hsq
  linarith

private lemma psi_hi_antitone {sT N : ℝ} (hsT : 0 < sT) (hN : 1 ≤ N) (hNsT : N ≤ sT ^ 2) :
    AntitoneOn
      (fun x => (3 + Real.log N - Real.log (sT ^ 2) + Real.log x) / x - 4 / (√x * sT) + 1 / sT ^ 2)
      (Set.Icc (sT ^ 2 / N) N) := by
  let g : ℝ → ℝ := fun x =>
    (3 + Real.log N - Real.log (sT ^ 2) + Real.log x) / x - 4 / (√x * sT) + 1 / sT ^ 2
  have hNpos : 0 < N := by linarith
  have hMpos : 0 < sT ^ 2 / N := div_pos (sq_pos_of_pos hsT) hNpos
  have hderiv : ∀ x ∈ Set.Icc (sT ^ 2 / N) N,
      HasDerivAt g
        ((-(2 + Real.log (x * N / sT ^ 2))) / x ^ 2 + 2 / (x * √x * sT)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hMpos hx.1
    have hsqx : √x * √x = x := Real.mul_self_sqrt hxpos.le
    have hsqx_pos : 0 < √x := Real.sqrt_pos.mpr hxpos
    have hd1 : HasDerivAt (fun y : ℝ => (3 + Real.log N - Real.log (sT ^ 2) + Real.log y) / y)
        (((1 / x) * x - (3 + Real.log N - Real.log (sT ^ 2) + Real.log x) * 1) / x ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ => 3 + Real.log N - Real.log (sT ^ 2) + Real.log y)
          (1 / x) x := by
        simpa only [zero_add, one_div] using
          (hasDerivAt_const x (3 + Real.log N - Real.log (sT ^ 2))).fun_add (Real.hasDerivAt_log hxpos.ne')
      exact hnum.fun_div (hasDerivAt_id x) hxpos.ne'
    have hd2 : HasDerivAt (fun y : ℝ => 4 / (√y * sT))
        ((0 * (√x * sT) - 4 * ((1 / (2 * √x)) * sT)) / (√x * sT) ^ 2) x := by
      have hden : HasDerivAt (fun y : ℝ => √y * sT) ((1 / (2 * √x)) * sT) x :=
        (hasDerivAt_sqrt_pos hxpos).mul_const sT
      exact (hasDerivAt_const x (4 : ℝ)).fun_div hden (mul_pos hsqx_pos hsT).ne'
    have hd3 := (hd1.fun_sub hd2).fun_add (hasDerivAt_const x (1 / sT ^ 2))
    convert hd3 using 1
    have hlog_eq : Real.log (x * N / sT ^ 2) = Real.log x + Real.log N - Real.log (sT ^ 2) := by
      rw [Real.log_div (mul_pos hxpos hNpos).ne' (sq_pos_of_pos hsT).ne',
        Real.log_mul hxpos.ne' hNpos.ne']
    rw [hlog_eq]
    field_simp [hxpos.ne', hsqx_pos.ne', hsT.ne']
    nlinarith [hsqx]
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hderiv x hx').deriv]
    have hxpos : 0 < x := lt_of_lt_of_le hMpos hx'.1
    have hsqx_pos : 0 < √x := Real.sqrt_pos.mpr hxpos
    have hge1 : 1 ≤ x * N / sT ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hsT)]
      have := (div_le_iff₀ hNpos).mp hx'.1
      linarith
    have hlog_nn : 0 ≤ Real.log (x * N / sT ^ 2) := Real.log_nonneg hge1
    have hsqx_le_sT : √x ≤ sT := by
      have h1 : x ≤ sT ^ 2 := hx'.2.trans hNsT
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hsT.le] at h2
    have hx_le : x ≤ √x * sT := by
      have hsqx : √x * √x = x := Real.mul_self_sqrt hxpos.le
      nlinarith [hsqx, hsqx_le_sT, hsqx_pos]
    have h2div : 2 / (x * √x * sT) ≤ 2 / x ^ 2 := by
      have hmul : x ^ 2 ≤ x * √x * sT := by nlinarith [hx_le, hxpos]
      exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (sq_pos_of_pos hxpos) hmul
    have hneg : 2 / x ^ 2 ≤ (2 + Real.log (x * N / sT ^ 2)) / x ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg x)
    rw [neg_div]
    linarith

private lemma deficit_eq_sum_phiK_exact (N l : ℕ) :
    deficit N l = ∑ i ∈ Finset.Ico 1 (N + 1), ∑ j ∈ Finset.Ico 1 (N + 1),
      phiK ((2 : ℝ) ^ (512 + l)) ((i : ℝ) * (j : ℝ)) := by
  unfold deficit coeff weight
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (i j : ℕ),
      (√(1 / ((i : ℝ) + 1) * (1 / ((j : ℝ) + 1)))) ^ 2 -
        (max (√(1 / ((i : ℝ) + 1) * (1 / ((j : ℝ) + 1))) - 1 / (2 : ℝ) ^ (512 + l)) 0) ^ 2 =
      phiK ((2 : ℝ) ^ (512 + l)) (((i : ℝ) + 1) * ((j : ℝ) + 1)) := by
    intro i j
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : (1 / ((i : ℝ) + 1) * (1 / ((j : ℝ) + 1))) = 1 / (((i : ℝ) + 1) * ((j : ℝ) + 1)) := by
      field_simp
    have hsq : √(1 / ((i : ℝ) + 1) * (1 / ((j : ℝ) + 1))) = 1 / √(((i : ℝ) + 1) * ((j : ℝ) + 1)) := by
      rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hsq2 : (√(1 / ((i : ℝ) + 1) * (1 / ((j : ℝ) + 1)))) ^ 2 =
        1 / (((i : ℝ) + 1) * ((j : ℝ) + 1)) := by
      rw [Real.sq_sqrt (by positivity), h1]
    unfold phiK
    rw [hsq2, hsq]
  have h1 : ∑ x : Fin N, ∑ y : Fin N,
      ((√(1 / ((x.val : ℝ) + 1) * (1 / ((y.val : ℝ) + 1)))) ^ 2 -
        (max (√(1 / ((x.val : ℝ) + 1) * (1 / ((y.val : ℝ) + 1))) - 1 / (2 : ℝ) ^ (512 + l)) 0) ^ 2) =
      ∑ x : Fin N, ∑ y : Fin N,
        phiK ((2 : ℝ) ^ (512 + l)) (((x.val : ℝ) + 1) * ((y.val : ℝ) + 1)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x.val y.val
  dsimp only
  rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ y : Fin N,
    phiK ((2 : ℝ) ^ (512 + l)) (((i : ℝ) + 1) * ((y.val : ℝ) + 1))) N]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    phiK ((2 : ℝ) ^ (512 + l)) (((i : ℝ) + 1) * ((j : ℝ) + 1))) N]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  simp only [add_comm (1 : ℝ)]

/-- Core general lower bound on the double `phiK` sum for any `1 ≤ l < m`, `N = 2^(2*m)`, `sT = 2^(m+l)`.
Keeping `m` symbolic prevents tactics from ever expanding `2^1024`. -/
private lemma double_sum_phiK_pow2_ge {m l : ℕ} (hlm : l < m) :
    let N : ℕ := 2 ^ (2 * m)
    let sT : ℝ := (2 : ℝ) ^ (m + l)
    let B : ℝ := (2 * (m : ℝ) - 2 * (l : ℝ)) * Real.log 2
    B ^ 2 / 2 + 3 * B + 7 - 16 / (2 : ℝ) ^ l ≤
      ∑ i ∈ Finset.Ico 1 (N + 1), ∑ j ∈ Finset.Ico 1 (N + 1),
        phiK sT ((i : ℝ) * (j : ℝ)) := by
  intro N sT B
  set M : ℕ := 2 ^ (2 * l)
  have hsT : 0 < sT := by positivity
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  have hMN : M ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNRpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsT2 : sT ^ 2 = (M : ℝ) * (N : ℝ) := by
    dsimp only [sT, M, N]
    push_cast
    rw [← pow_mul, ← pow_add]
    congr 1; omega
  have hM_eq : (M : ℝ) = sT ^ 2 / (N : ℝ) := by
    rw [hsT2, mul_div_cancel_right₀ _ hNRpos.ne']
  have hNsT : (N : ℝ) ≤ sT ^ 2 := by
    rw [hsT2]; nlinarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1]
  -- Step 1: reduce double sum to outer sum of `psi sT N i` over `Ico 1 N`
  have hinner : ∑ i ∈ Finset.Ico 1 N, psi sT (N : ℝ) (i : ℝ) ≤
      ∑ i ∈ Finset.Ico 1 (N + 1), ∑ j ∈ Finset.Ico 1 (N + 1), phiK sT ((i : ℝ) * (j : ℝ)) := by
    have hle1 : ∑ i ∈ Finset.Ico 1 N, psi sT (N : ℝ) (i : ℝ) ≤
        ∑ i ∈ Finset.Ico 1 N, ∑ j ∈ Finset.Ico 1 (N + 1), phiK sT ((i : ℝ) * (j : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact innerG_le_sum hsT (by exact_mod_cast hi.1) hN1
    have htail : 0 ≤ ∑ j ∈ Finset.Ico 1 (N + 1), phiK sT ((N : ℝ) * (j : ℝ)) := by
      apply Finset.sum_nonneg
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact phiK_nonneg hsT (mul_pos hNRpos (by exact_mod_cast hj.1))
    have hcons := Finset.sum_Ico_consecutive
      (f := fun i : ℕ => ∑ j ∈ Finset.Ico 1 (N + 1), phiK sT ((i : ℝ) * (j : ℝ))) hN1 (Nat.le_succ N)
    simp only [Finset.sum_Ico_succ_top (le_refl N), Finset.Ico_self, Finset.sum_empty, zero_add] at hcons
    linarith
  -- Step 2: split outer sum at exact integer `M = 2^(2*l)`
  have hsplit : ∑ i ∈ Finset.Ico 1 N, psi sT (N : ℝ) (i : ℝ) =
      (∑ i ∈ Finset.Ico 1 M, psi sT (N : ℝ) (i : ℝ)) +
      (∑ i ∈ Finset.Ico M N, psi sT (N : ℝ) (i : ℝ)) :=
    (Finset.sum_Ico_consecutive _ hM1 hMN).symm
  -- Step 3: lower bound `[1, M)` via `outerH1`
  have hpart1 : outerH1 sT (N : ℝ) (M : ℝ) - outerH1 sT (N : ℝ) 1 ≤
      ∑ i ∈ Finset.Ico 1 M, psi sT (N : ℝ) (i : ℝ) := by
    have h := antideriv_sum_Ico (f := fun x => psi sT (N : ℝ) x) (F := outerH1 sT (N : ℝ)) hM1 (by
      intro k hk1 hkM
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hk1M : ((k : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hkM
      have hpsi_eq : Set.EqOn (psi sT (N : ℝ))
          (fun x => 4 * (√(N : ℝ) - 1) / (√x * sT) - ((N : ℝ) - 1) / sT ^ 2)
          (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hkpos hx.1
        have hxN : x * (N : ℝ) ≤ sT ^ 2 := by rw [hsT2]; nlinarith [hx.2, hk1M, hNRpos]
        exact psi_eq_lo hNR hxN hxpos.le
      have hstep := antideriv_sub_le_mul_left (a := (k : ℝ)) (b := (k : ℝ) + 1) (by linarith)
        (f := fun x => 4 * (√(N : ℝ) - 1) / (√x * sT) - ((N : ℝ) - 1) / sT ^ 2)
        (F := outerH1 sT (N : ℝ))
        ((psi_lo_antitone hsT hNR).mono (fun x hx => lt_of_lt_of_le hkpos hx.1))
        (by unfold outerH1; fun_prop)
        (by
          intro x hx
          have hxpos : 0 < x := lt_trans hkpos hx.1
          have hsqx_pos : 0 < √x := Real.sqrt_pos.mpr hxpos
          have hd1 : HasDerivAt (fun y : ℝ => 8 * (√(N : ℝ) - 1) * √y / sT)
              (8 * (√(N : ℝ) - 1) * (1 / (2 * √x)) / sT) x :=
            ((hasDerivAt_sqrt_pos hxpos).const_mul (8 * (√(N : ℝ) - 1))).div_const sT
          have hd2 : HasDerivAt (fun y : ℝ => ((N : ℝ) - 1) * y / sT ^ 2)
              (((N : ℝ) - 1) / sT ^ 2) x := by
            have h1 := ((hasDerivAt_id' x).const_mul ((N : ℝ) - 1)).div_const (sT ^ 2)
            simpa only [mul_one] using h1
          have hsub : HasDerivAt (outerH1 sT (N : ℝ))
              (8 * (√(N : ℝ) - 1) * (1 / (2 * √x)) / sT - ((N : ℝ) - 1) / sT ^ 2) x :=
            hd1.fun_sub hd2
          convert hsub using 1
          field_simp [hsqx_pos.ne', hsT.ne']
          ring)
      rw [hpsi_eq (Set.left_mem_Icc.mpr (by linarith))]
      linarith)
    simpa only [Nat.cast_one] using h
  -- Step 4: lower bound `[M, N)` via `outerH2`
  have hpart2 : outerH2 sT (N : ℝ) (N : ℝ) - outerH2 sT (N : ℝ) (M : ℝ) ≤
      ∑ i ∈ Finset.Ico M N, psi sT (N : ℝ) (i : ℝ) := by
    apply antideriv_sum_Ico (f := fun x => psi sT (N : ℝ) x) (F := outerH2 sT (N : ℝ)) hMN
    intro k hkM hkN
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (show 0 < M by omega) hkM)
    have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkM
    have hk1N : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hkN
    have hpsi_eq : Set.EqOn (psi sT (N : ℝ))
        (fun x => (3 + Real.log (N : ℝ) - Real.log (sT ^ 2) + Real.log x) / x -
          4 / (√x * sT) + 1 / sT ^ 2)
        (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hkpos hx.1
      have hx1 : x ≤ sT ^ 2 := by linarith [hx.2, hk1N, hNsT]
      have hxN : sT ^ 2 ≤ x * (N : ℝ) := by rw [hsT2]; nlinarith [hx.1, hMk, hNRpos]
      exact psi_eq_hi hxpos hNRpos hx1 hxN hsT
    have hstep := antideriv_sub_le_mul_left (a := (k : ℝ)) (b := (k : ℝ) + 1) (by linarith)
      (f := fun x => (3 + Real.log (N : ℝ) - Real.log (sT ^ 2) + Real.log x) / x -
        4 / (√x * sT) + 1 / sT ^ 2)
      (F := outerH2 sT (N : ℝ))
      ((psi_hi_antitone hsT hNR hNsT).mono (by
        intro x hx; rw [← hM_eq]; exact ⟨le_trans hMk hx.1, le_trans hx.2 hk1N⟩))
      (by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hkpos hx.1
        unfold outerH2
        exact (((((continuousAt_const.mul (Real.continuousAt_log hxpos.ne')).add
          (continuousAt_const.mul ((Real.continuousAt_log hxpos.ne').pow 2))).sub
          ((continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).div_const sT)).add
          (continuousAt_id.div_const (sT ^ 2)))).continuousWithinAt)
      (by
        intro x hx
        have hxpos : 0 < x := lt_trans hkpos hx.1
        have hsqx_pos : 0 < √x := Real.sqrt_pos.mpr hxpos
        have hd1 : HasDerivAt (fun y : ℝ => (3 + Real.log (N : ℝ) - Real.log (sT ^ 2)) * Real.log y)
            ((3 + Real.log (N : ℝ) - Real.log (sT ^ 2)) / x) x := by
          have h1 := (Real.hasDerivAt_log hxpos.ne').const_mul (3 + Real.log (N : ℝ) - Real.log (sT ^ 2))
          simpa only [div_eq_mul_inv] using h1
        have hd2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (Real.log y) ^ 2) (Real.log x / x) x := by
          have hpow := (Real.hasDerivAt_log hxpos.ne').pow 2
          have hmul := hpow.const_mul (1 / 2 : ℝ)
          convert hmul using 1; field_simp [hxpos.ne']; ring
        have hd3 : HasDerivAt (fun y : ℝ => 8 * √y / sT) (4 / (√x * sT)) x := by
          have hs := ((hasDerivAt_sqrt_pos hxpos).const_mul (8 : ℝ)).div_const sT
          convert hs using 1; field_simp [hsqx_pos.ne', hsT.ne']; ring
        have hd4 : HasDerivAt (fun y : ℝ => y / sT ^ 2) (1 / sT ^ 2) x :=
          (hasDerivAt_id x).div_const (sT ^ 2)
        have htot : HasDerivAt (outerH2 sT (N : ℝ))
            ((3 + Real.log (N : ℝ) - Real.log (sT ^ 2)) / x + Real.log x / x -
              4 / (√x * sT) + 1 / sT ^ 2) x :=
          ((hd1.fun_add hd2).fun_sub hd3).fun_add hd4
        convert htot using 1; ring)
    rw [hpsi_eq (Set.left_mem_Icc.mpr (by linarith))]
    linarith
  -- Step 5: simplify `outerH1 M - outerH1 1 + outerH2 N - outerH2 M`
  have hsqrtN : √(N : ℝ) = (2 : ℝ) ^ m := by
    have h : (N : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
      dsimp only [N]; push_cast; rw [← pow_mul, mul_comm]
    rw [h, Real.sqrt_sq (by positivity)]
  have hsqrtM : √(M : ℝ) = (2 : ℝ) ^ l := by
    have h : (M : ℝ) = ((2 : ℝ) ^ l) ^ 2 := by
      dsimp only [M]; push_cast; rw [← pow_mul, mul_comm]
    rw [h, Real.sqrt_sq (by positivity)]
  have hlogN : Real.log (N : ℝ) = 2 * (m : ℝ) * Real.log 2 := by
    dsimp only [N]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogM : Real.log (M : ℝ) = 2 * (l : ℝ) * Real.log 2 := by
    dsimp only [M]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogsT2 : Real.log (sT ^ 2) = (2 * (m : ℝ) + 2 * (l : ℝ)) * Real.log 2 := by
    dsimp only [sT]; rw [← pow_mul, Real.log_pow]; push_cast; ring
  have hH2_val :
      outerH2 sT (N : ℝ) (N : ℝ) - outerH2 sT (N : ℝ) (M : ℝ) =
        B ^ 2 / 2 + 3 * B - 8 / (2 : ℝ) ^ l + 8 / (2 : ℝ) ^ m +
          1 / (2 : ℝ) ^ (2 * l) - 1 / (2 : ℝ) ^ (2 * m) := by
    unfold outerH2
    rw [hsqrtN, hsqrtM, hlogN, hlogM, hlogsT2]
    have hs1 : (2 : ℝ) ^ m / sT = 1 / (2 : ℝ) ^ l := by
      dsimp only [sT]; rw [pow_add]; field_simp
    have hs2 : (2 : ℝ) ^ l / sT = 1 / (2 : ℝ) ^ m := by
      dsimp only [sT]; rw [pow_add]; field_simp
    have hs3 : (N : ℝ) / sT ^ 2 = 1 / (2 : ℝ) ^ (2 * l) := by
      dsimp only [N, sT]; push_cast
      rw [← pow_mul, show (m + l) * 2 = 2 * m + 2 * l by omega, pow_add]
      field_simp
    have hs4 : (M : ℝ) / sT ^ 2 = 1 / (2 : ℝ) ^ (2 * m) := by
      dsimp only [M, sT]; push_cast
      rw [← pow_mul, show (m + l) * 2 = 2 * m + 2 * l by omega, pow_add]
      field_simp
    have hdiv1 : 8 * (2 : ℝ) ^ m / sT = 8 / (2 : ℝ) ^ l := by
      rw [mul_div_assoc, hs1]; ring
    have hdiv2 : 8 * (2 : ℝ) ^ l / sT = 8 / (2 : ℝ) ^ m := by
      rw [mul_div_assoc, hs2]; ring
    rw [hdiv1, hdiv2, hs3, hs4]
    dsimp only [B]
    ring
  have hH1_val :
      outerH1 sT (N : ℝ) (M : ℝ) - outerH1 sT (N : ℝ) 1 ≥
        7 - 8 / (2 : ℝ) ^ l - 8 / (2 : ℝ) ^ m := by
    unfold outerH1
    rw [hsqrtN, hsqrtM, Real.sqrt_one, mul_one]
    have h1 : (2 : ℝ) ^ m * (2 : ℝ) ^ l / sT = 1 := by
      dsimp only [sT]; rw [pow_add]; field_simp
    have h2 : (2 : ℝ) ^ m / sT = 1 / (2 : ℝ) ^ l := by
      dsimp only [sT]; rw [pow_add]; field_simp
    have h3 : (2 : ℝ) ^ l / sT = 1 / (2 : ℝ) ^ m := by
      dsimp only [sT]; rw [pow_add]; field_simp
    have h4 : (N : ℝ) * (M : ℝ) / sT ^ 2 = 1 := by
      rw [mul_comm, ← hsT2]; exact div_self (sq_pos_of_pos hsT).ne'
    have hnn1 : 0 ≤ 8 / sT := by positivity
    have hnn2 : 0 ≤ ((N : ℝ) + (M : ℝ) - 1) / sT ^ 2 := by
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := by positivity
      exact div_nonneg (by linarith) (sq_nonneg sT)
    have hrew :
        (8 * ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ l / sT - ((N : ℝ) - 1) * (M : ℝ) / sT ^ 2) -
        (8 * ((2 : ℝ) ^ m - 1) / sT - ((N : ℝ) - 1) * 1 / sT ^ 2) =
        8 * ((2 : ℝ) ^ m * (2 : ℝ) ^ l / sT) - 8 * ((2 : ℝ) ^ l / sT)
        - 8 * ((2 : ℝ) ^ m / sT) + 8 / sT
        - ((N : ℝ) * (M : ℝ) / sT ^ 2) + ((N : ℝ) + (M : ℝ) - 1) / sT ^ 2 := by ring
    rw [hrew, h1, h2, h3, h4]
    simp only [mul_one_div, mul_one]
    linarith
  have hpos_diff : 0 ≤ 1 / (2 : ℝ) ^ (2 * l) - 1 / (2 : ℝ) ^ (2 * m) := by
    have hpow : (2 : ℝ) ^ (2 * l) ≤ (2 : ℝ) ^ (2 * m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * l)) hpow
    linarith
  have h16 : (16 : ℝ) / (2 : ℝ) ^ l = 8 / (2 : ℝ) ^ l + 8 / (2 : ℝ) ^ l := by ring
  linarith

private lemma deficit_2pow1024_formula {l : ℕ} (hl2 : l < 512) :
    let B : ℝ := (1024 - 2 * (l : ℝ)) * Real.log 2
    B ^ 2 / 2 + 3 * B + 7 - 16 / (2 : ℝ) ^ l ≤ deficit (2 ^ 1024) l := by
  intro B
  have h := double_sum_phiK_pow2_ge (m := 512) (l := l) hl2
  rw [deficit_eq_sum_phiK_exact]
  simpa only [show 2 * 512 = 1024 by decide, Nat.cast_ofNat,
    show (2 : ℝ) * 512 = 1024 by norm_num] using h

/-- **Theorem 2 (Unconditional Deficit Lower Bound at `N = 2^1024, l = 128`).** -/
theorem deficit_2pow1024_128_ge : 143294 ≤ deficit (2 ^ 1024) 128 := by
  have h := deficit_2pow1024_formula (l := 128) (by decide)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h128 : (16 : ℝ) / (2 : ℝ) ^ (128 : ℕ) ≤ 1 / 1000 := by
    have : (16000 : ℝ) ≤ (2 : ℝ) ^ (128 : ℕ) := by norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set B : ℝ := (1024 - 2 * (128 : ℝ)) * Real.log 2
  have hB : (532.337 : ℝ) ≤ B := by dsimp only [B]; linarith
  have hB2 : (532.337 : ℝ) ^ 2 ≤ B ^ 2 := by nlinarith
  nlinarith

/-- **Theorem 3 (Unconditional Deficit Lower Bound at `N = 2^1024, l = 136`).** -/
theorem deficit_2pow1024_136_ge : 137418 ≤ deficit (2 ^ 1024) 136 := by
  have h := deficit_2pow1024_formula (l := 136) (by decide)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h136 : (16 : ℝ) / (2 : ℝ) ^ (136 : ℕ) ≤ 1 / 1000 := by
    have : (16000 : ℝ) ≤ (2 : ℝ) ^ (136 : ℕ) := by norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set B : ℝ := (1024 - 2 * (136 : ℝ)) * Real.log 2
  have hB : (521.246 : ℝ) ≤ B := by dsimp only [B]; linarith
  have hB2 : (521.246 : ℝ) ^ 2 ≤ B ^ 2 := by nlinarith
  nlinarith

/--
**Theorem 4 (Unconditional Finite `N = 2^1024` Matrix-Rank Partial-Transpose Upper Bounds):**
Discharges ALL FOUR scalar target premises of `Transversal.checked_target` directly in Lean 4.34.1!
For ANY `RCLike 𝕜` (`ℝ` or `ℂ`) and matrices `A, B` over `𝕜` with rows and columns each indexed
by `Fin N × Fin N` (size `N² × N²`, where `N = 2^1024`),
with `A.rank ≤ 2^1024`, `(partialTranspose B).rank ≤ 2^1024`, and `‖A + B‖_F = 1`,
the squared overlap `f` with the unit harmonic target satisfies both implications.
- `‖A‖_F + ‖B‖_F ≤ 2^128 → f ≤ 0.7184155`
- `‖A‖_F + ‖B‖_F ≤ 2^136 → f ≤ 0.7300795`
with ZERO undischarged scalar premises.
-/
theorem unconditional_finite_harmonic_2pow1024 {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin (2 ^ 1024) × Fin (2 ^ 1024)) (Fin (2 ^ 1024) × Fin (2 ^ 1024)) 𝕜) :
    let H := ∑ i : Fin (2 ^ 1024), (1 : ℝ) / (i.val + 1 : ℝ)
    let u := fun p : Fin (2 ^ 1024) × Fin (2 ^ 1024) =>
      √((1 / (p.1.val + 1 : ℝ)) * (1 / (p.2.val + 1 : ℝ)))
    let magnitude := fun X : Matrix (Fin (2 ^ 1024) × Fin (2 ^ 1024)) (Fin (2 ^ 1024) × Fin (2 ^ 1024)) 𝕜 =>
      √(∑ j, ∑ i, ‖X i j‖ ^ 2)
    let f := ‖∑ p, star (↑(u p / H) : 𝕜) * (A + B) p p‖ ^ 2
    A.rank ≤ 2 ^ 1024 →
    (Matrix.of fun p q : Fin (2 ^ 1024) × Fin (2 ^ 1024) => B (p.1, q.2) (q.1, p.2)).rank ≤ 2 ^ 1024 →
    magnitude (A + B) = 1 →
    (magnitude A + magnitude B ≤ (2 : ℝ) ^ 128 → f ≤ 7184155 / 10000000) ∧
    (magnitude A + magnitude B ≤ (2 : ℝ) ^ 136 → f ≤ 7300795 / 10000000) := by
  intro H u magnitude f hA hB hunit
  have hH := harmonic_2pow1024_bounds
  exact Transversal.checked_target (2 ^ 1024) A B hA hB hunit hH.1 hH.2
    deficit_2pow1024_128_ge deficit_2pow1024_136_ge

#print axioms harmonic_2pow1024_bounds
#print axioms deficit_2pow1024_128_ge
#print axioms deficit_2pow1024_136_ge
#print axioms unconditional_finite_harmonic_2pow1024

end HarmonicPremises

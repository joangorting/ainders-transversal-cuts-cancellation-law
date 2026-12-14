/-
  CrownJewel3.lean — Formal verification of the geometric converse core,
  exact unit-square area integral, critical cancellation threshold `b* = (√2 - 1)/2`,
  two finite-N scalar inequalities, and two-wire Sobolev exponent comparisons for
  "Approximation by sums across transversal cuts (π/4 vs 1/2)".

  Toolchain: Lean 4 v4.34.1 + Mathlib v4.34.1 (isolated harness).
  Zero `sorry`, standard axioms only (`#print axioms` checked at end of file).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrownJewel3

open MeasureTheory intervalIntegral Set

/-! ## Section 1: Critical Cancellation Threshold `b* = (√2 - 1)/2` & Region Geometry -/

/-- The critical cancellation exponent `b* = (√2 - 1) / 2 ≈ 0.20710678...`. -/
noncomputable def bStar : ℝ := (Real.sqrt 2 - 1) / 2

/-- Tight rational enclosure `0.207106 < b* < 0.207107`. -/
theorem bStar_bounds : (207106 : ℝ) / 1000000 < bStar ∧ bStar < 207107 / 1000000 := by
  unfold bStar
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- Sharp `ℓ_1` bound on the Euclidean unit disk: `x^2 + y^2 ≤ 1 → x + y ≤ √2`. -/
theorem quarter_disk_l1_bound {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    x + y ≤ Real.sqrt 2 := by
  have hsq : (x + y) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x - y)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Exact iff characterization of `b* = (√2 - 1) / 2`:
    the half-plane `x + y ≤ 1 + 2b` contains the entire unit quarter-disk
    `{(x, y) ≥ 0 : x^2 + y^2 ≤ 1}` if and only if `b ≥ b*`. -/
theorem quarter_disk_contained_iff (b : ℝ) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 + y ^ 2 ≤ 1 → x + y ≤ 1 + 2 * b) ↔ bStar ≤ b := by
  unfold bStar
  constructor
  · intro hall
    have hinv_pos : 0 ≤ 1 / Real.sqrt 2 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hcirc : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 ≤ 1 := by
      have : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 2 / Real.sqrt 2 ^ 2 := by ring
      rw [this, hsq2]
      norm_num
    have hpt := hall (1 / Real.sqrt 2) (1 / Real.sqrt 2) hinv_pos hinv_pos hcirc
    have hsum : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
      field_simp [hne]
      linarith
    linarith
  · intro hb x y _ _ hcirc
    have hle := quarter_disk_l1_bound hcirc
    linarith

/-- The unit triangle `{x ≥ 0, y ≥ 0, x + y ≤ 1}` is contained in the unit quarter-disk. -/
theorem triangle_subset_quarter_disk {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) :
    x ^ 2 + y ^ 2 ≤ 1 := by
  nlinarith

/-- Quantitative `1/2` vs `π/4` gap: `1/2 < π/4` and `π/4 - 1/2 > 0.285`. -/
theorem pi_div_four_gt_half :
    (1 : ℝ) / 2 < Real.pi / 4 ∧ (285 : ℝ) / 1000 < Real.pi / 4 - 1 / 2 := by
  have hpi := Real.pi_gt_d4
  constructor <;> linarith

/-! ## Section 2: Exact Closed-Form Area of `R(b) = {x^2 + y^2 ≤ 1, x + y ≤ 1 + 2b}` in `[0,1]^2` -/

/-- Exact vertical slice height of `R(b)` at `x ∈ [0, 1]`. -/
noncomputable def sliceHeight (b x : ℝ) : ℝ :=
  min (Real.sqrt (1 - x ^ 2)) (1 + 2 * b - x)

/-- Exact closed-form area formula (Eq. 9 of the paper):
    `π/4 - [arccos((1 + 2b)/√2) - ((1 + 2b)/2) * √(2 - (1 + 2b)^2)]`. -/
noncomputable def jointConverseArea (b : ℝ) : ℝ :=
  Real.pi / 4 -
    (Real.arccos ((1 + 2 * b) / Real.sqrt 2) -
      ((1 + 2 * b) / 2) * Real.sqrt (2 - (1 + 2 * b) ^ 2))

/-- For `0 ≤ b` and `x ∈ [0, 1]`, the slice height `sliceHeight b x` characterizes
    exactly the vertical cross-section of `R(b)` inside `[0, 1]^2`. -/
theorem sliceHeight_mem_iff {b x y : ℝ} (hb : 0 ≤ b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) :
    y ≤ sliceHeight b x ↔ y ≤ 1 ∧ x ^ 2 + y ^ 2 ≤ 1 ∧ x + y ≤ 1 + 2 * b := by
  have _ := hb
  unfold sliceHeight
  rw [le_min_iff]
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith
  constructor
  · rintro ⟨hsq, hlin⟩
    have hcirc : y ^ 2 ≤ 1 - x ^ 2 := by
      calc y ^ 2 ≤ Real.sqrt (1 - x ^ 2) ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - x ^ 2)]
        _ = 1 - x ^ 2 := Real.sq_sqrt h1x
    have hy1 : y ≤ 1 := by nlinarith
    exact ⟨hy1, by linarith, by linarith⟩
  · rintro ⟨_, hcirc, hlin⟩
    refine ⟨?_, by linarith⟩
    rw [Real.le_sqrt hy0 h1x]
    linarith

/-- Helper antiderivative `F(x) = (x * √(1 - x^2) + arcsin x) / 2` for `√(1 - x^2)`. -/
private noncomputable def circleAntideriv (x : ℝ) : ℝ :=
  (x * Real.sqrt (1 - x ^ 2) + Real.arcsin x) / 2

private lemma continuousOn_circleAntideriv : ContinuousOn circleAntideriv (Icc (-1) 1) := by
  unfold circleAntideriv
  fun_prop

private lemma hasDerivAt_circleAntideriv {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt circleAntideriv (Real.sqrt (1 - x ^ 2)) x := by
  unfold circleAntideriv
  have hpos : 0 < 1 - x ^ 2 := by nlinarith
  have hne : 1 - x ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt hsq_pos
  have hsq_sq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  have hd_inner : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * x) x := by
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    convert h1.sub h2 using 1
    ring
  have hd_sqrt : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
    hd_inner.sqrt hne
  have hd_prod : HasDerivAt (fun u : ℝ => u * Real.sqrt (1 - u ^ 2))
      (1 * Real.sqrt (1 - x ^ 2) + x * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    (hasDerivAt_id x).mul hd_sqrt
  have hd_asin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x :=
    Real.hasDerivAt_arcsin (by linarith) (by linarith)
  have hd_all := (hd_prod.add hd_asin).div_const 2
  convert hd_all using 1
  field_simp [hsq_ne]
  nlinarith [hsq_sq]

/-- Fundamental integral of `√(1 - x^2)` on any subinterval `[u, v] ⊆ [0, 1]`. -/
theorem integral_sqrt_one_sub_sq_subinterval {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    ∫ x in u..v, Real.sqrt (1 - x ^ 2) = circleAntideriv v - circleAntideriv u := by
  have hcont : ContinuousOn circleAntideriv (Icc u v) :=
    continuousOn_circleAntideriv.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hderiv : ∀ x ∈ Ioo u v, HasDerivAt circleAntideriv (Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    exact hasDerivAt_circleAntideriv (by linarith [hx.1]) (by linarith [hx.2])
  have hint : IntervalIntegrable (fun x : ℝ => Real.sqrt (1 - x ^ 2)) volume u v :=
    (by fun_prop : Continuous fun x : ℝ => Real.sqrt (1 - x ^ 2)).intervalIntegrable u v
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hcont hderiv hint

/-- Exact unit quarter-disk area: `∫_0^1 √(1 - x^2) dx = π / 4`. -/
theorem quarter_disk_integral_eq_pi_div_four :
    ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) = Real.pi / 4 := by
  rw [integral_sqrt_one_sub_sq_subinterval (by norm_num) (by norm_num) (by norm_num)]
  unfold circleAntideriv
  simp [Real.arcsin_one, Real.arcsin_zero]
  ring

/-- Exact unit triangle area: `∫_0^1 (1 - x) dx = 1 / 2`. -/
theorem triangle_integral_eq_half :
    ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
  have hcont : ContinuousOn (fun x : ℝ => x - x ^ 2 / 2) (Icc 0 1) := by fun_prop
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u - u ^ 2 / 2) (1 - x) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * x ^ (2 - 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const 2
    convert h1.sub h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => 1 - x) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => 1 - x).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint]
  norm_num

/--
Main integral theorem (Eq. 9 of the paper):
for EVERY `0 ≤ b ≤ b* = (√2 - 1)/2`, the integral of the vertical slice heights of
`R(b) = {(x, y) ∈ [0, 1]^2 : x^2 + y^2 ≤ 1 ∧ x + y ≤ 1 + 2b}` equals
`jointConverseArea b = π/4 - [arccos((1 + 2b)/√2) - ((1 + 2b)/2) √(2 - (1 + 2b)^2)]`.
-/
theorem slice_integral_eq_jointConverseArea {b : ℝ} (hb0 : 0 ≤ b) (hbb : b ≤ bStar) :
    ∫ x in (0 : ℝ)..1, sliceHeight b x = jointConverseArea b := by
  set t : ℝ := 1 + 2 * b
  have ht1 : 1 ≤ t := by simp only [t]; linarith
  have ht2 : t ≤ Real.sqrt 2 := by simp only [t, bStar] at hbb ⊢; linarith
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht_sq_le : t ^ 2 ≤ 2 := by nlinarith
  have h2t2_nonneg : 0 ≤ 2 - t ^ 2 := by linarith
  set r : ℝ := Real.sqrt (2 - t ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 2 - t ^ 2 := Real.sq_sqrt h2t2_nonneg
  -- Intersection points x_m ≤ x_p in [0, 1]
  set xm : ℝ := (t - r) / 2
  set xp : ℝ := (t + r) / 2
  have hxm_nonneg : 0 ≤ xm := by
    have : r ≤ t := by nlinarith
    simp only [xm]; linarith
  have hxm_le_xp : xm ≤ xp := by simp only [xm, xp]; linarith
  have hxp_le_one : xp ≤ 1 := by
    have : r ≤ 2 - t := by nlinarith [sq_nonneg (t - 1)]
    simp only [xp]; linarith
  -- Continuity & integrability of sliceHeight, √(1-x^2), and (t - x)
  have hc_slice : Continuous (sliceHeight b) := by
    unfold sliceHeight; fun_prop
  have hc_circ : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) := by fun_prop
  have hc_lin : Continuous (fun x : ℝ => t - x) := by fun_prop
  -- Split ∫_0^1 sliceHeight = ∫_0^xm + ∫_xm^xp + ∫_xp^1
  have hsplit1 : (∫ x in (0 : ℝ)..xm, sliceHeight b x) + (∫ x in xm..xp, sliceHeight b x) =
      ∫ x in (0 : ℝ)..xp, sliceHeight b x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc_slice.intervalIntegrable 0 xm) (hc_slice.intervalIntegrable xm xp)
  have hsplit2 : (∫ x in (0 : ℝ)..xp, sliceHeight b x) + (∫ x in xp..1, sliceHeight b x) =
      ∫ x in (0 : ℝ)..1, sliceHeight b x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc_slice.intervalIntegrable 0 xp) (hc_slice.intervalIntegrable xp 1)
  -- Identify sliceHeight on each of the three pieces
  have hpiece1 : ∫ x in (0 : ℝ)..xm, sliceHeight b x = ∫ x in (0 : ℝ)..xm, Real.sqrt (1 - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hxm_nonneg] at hx
    unfold sliceHeight
    apply min_eq_left
    have htx : 0 ≤ t - x := by linarith [hx.2]
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hquad : 1 - x ^ 2 ≤ (t - x) ^ 2 := by
      have : (t - x) ^ 2 - (1 - x ^ 2) = 2 * (xm - x) * (xp - x) := by
        simp only [xm, xp]; nlinarith [hr_sq]
      have h1 : 0 ≤ xm - x := by linarith [hx.2]
      have h2 : 0 ≤ xp - x := by linarith [hx.2]
      nlinarith
    rw [Real.sqrt_le_iff]
    exact ⟨htx, hquad⟩
  have hpiece3 : ∫ x in xp..1, sliceHeight b x = ∫ x in xp..1, Real.sqrt (1 - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hxp_le_one] at hx
    unfold sliceHeight
    apply min_eq_left
    have htx : 0 ≤ t - x := by linarith [hx.2]
    have hquad : 1 - x ^ 2 ≤ (t - x) ^ 2 := by
      have : (t - x) ^ 2 - (1 - x ^ 2) = 2 * (x - xm) * (x - xp) := by
        simp only [xm, xp]; nlinarith [hr_sq]
      have h1 : 0 ≤ x - xm := by linarith [hx.1]
      have h2 : 0 ≤ x - xp := by linarith [hx.1]
      nlinarith
    rw [Real.sqrt_le_iff]
    exact ⟨htx, hquad⟩
  have hpiece2 : ∫ x in xm..xp, sliceHeight b x = ∫ x in xm..xp, (t - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hxm_le_xp] at hx
    unfold sliceHeight
    apply min_eq_right
    have htx : 0 ≤ t - x := by linarith [hx.2]
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hquad : (t - x) ^ 2 ≤ 1 - x ^ 2 := by
      have : (1 - x ^ 2) - (t - x) ^ 2 = 2 * (x - xm) * (xp - x) := by
        simp only [xm, xp]; nlinarith [hr_sq]
      have h1 : 0 ≤ x - xm := by linarith [hx.1]
      have h2 : 0 ≤ xp - x := by linarith [hx.2]
      nlinarith
    rw [Real.le_sqrt htx h1x]
    exact hquad
  -- Split ∫_0^1 √(1-x^2) similarly
  have hcirc_split1 : (∫ x in (0 : ℝ)..xm, Real.sqrt (1 - x ^ 2)) +
      (∫ x in xm..xp, Real.sqrt (1 - x ^ 2)) = ∫ x in (0 : ℝ)..xp, Real.sqrt (1 - x ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc_circ.intervalIntegrable 0 xm) (hc_circ.intervalIntegrable xm xp)
  have hcirc_split2 : (∫ x in (0 : ℝ)..xp, Real.sqrt (1 - x ^ 2)) +
      (∫ x in xp..1, Real.sqrt (1 - x ^ 2)) = ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc_circ.intervalIntegrable 0 xp) (hc_circ.intervalIntegrable xp 1)
  -- Evaluate ∫_xm^xp (t - x) dx = (t / 2) * r
  have hlin_eval : ∫ x in xm..xp, (t - x) = (t / 2) * r := by
    have hcont : ContinuousOn (fun x : ℝ => t * x - x ^ 2 / 2) (Icc xm xp) := by fun_prop
    have hderiv : ∀ x ∈ Ioo xm xp, HasDerivAt (fun u : ℝ => t * u - u ^ 2 / 2) (t - x) x := by
      intro x _
      have h1 : HasDerivAt (fun u : ℝ => t * u) (t * 1) x := (hasDerivAt_id x).const_mul t
      have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) (2 * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      convert h1.sub h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxm_le_xp hcont hderiv
      (hc_lin.intervalIntegrable xm xp)]
    simp only [xm, xp]
    ring
  -- Evaluate ∫_xm^xp √(1 - x^2) dx = arccos (t / √2) via trig parametrization
  set θ : ℝ := Real.arccos (t / Real.sqrt 2)
  have ht_div_le1 : t / Real.sqrt 2 ≤ 1 := (div_le_one hs2_pos).mpr ht2
  have ht_div_ge : 1 / Real.sqrt 2 ≤ t / Real.sqrt 2 :=
    div_le_div_of_nonneg_right ht1 (le_of_lt hs2_pos)
  have hcos_θ : Real.cos θ = t / Real.sqrt 2 :=
    Real.cos_arccos (by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) ht_div_le1
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le_pi4 : θ ≤ Real.pi / 4 := by
    have hcos_pi4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
      rw [Real.cos_pi_div_four]
      field_simp [ne_of_gt hs2_pos]
      linarith [hs2_sq]
    have hpi4_eq : Real.arccos (1 / Real.sqrt 2) = Real.pi / 4 := by
      rw [← hcos_pi4, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [← hpi4_eq]
    exact Real.arccos_le_arccos ht_div_ge
  have hsin_θ : Real.sin θ = r / Real.sqrt 2 := by
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg (by linarith [Real.pi_pos])
    have hsq : Real.sin θ ^ 2 = (r / Real.sqrt 2) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hcos_θ] at this
      have : Real.sin θ ^ 2 = 1 - (t / Real.sqrt 2) ^ 2 := by linarith
      rw [this, div_pow, div_pow, hs2_sq, hr_sq]
      ring
    have hr_div_nn : 0 ≤ r / Real.sqrt 2 := by positivity
    nlinarith only [hsq, hsin_nn, hr_div_nn]
  have hxm_sin : xm = Real.sin (Real.pi / 4 - θ) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hcos_θ, hsin_θ]
    simp only [xm]
    field_simp [ne_of_gt hs2_pos]
  have hxp_sin : xp = Real.sin (Real.pi / 4 + θ) := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, hcos_θ, hsin_θ]
    simp only [xp]
    field_simp [ne_of_gt hs2_pos]
  have hsq_xm : Real.sqrt (1 - xm ^ 2) = xp := by
    have h1 : 1 - xm ^ 2 = xp ^ 2 := by
      simp only [xm, xp]; nlinarith only [hr_sq]
    rw [h1, Real.sqrt_sq (le_trans hxm_nonneg hxm_le_xp)]
  have hsq_xp : Real.sqrt (1 - xp ^ 2) = xm := by
    have h1 : 1 - xp ^ 2 = xm ^ 2 := by
      simp only [xm, xp]; nlinarith only [hr_sq]
    rw [h1, Real.sqrt_sq hxm_nonneg]
  have hasin_xm : Real.arcsin xm = Real.pi / 4 - θ := by
    rw [hxm_sin]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hasin_xp : Real.arcsin xp = Real.pi / 4 + θ := by
    rw [hxp_sin]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcirc_mid : ∫ x in xm..xp, Real.sqrt (1 - x ^ 2) = θ := by
    rw [integral_sqrt_one_sub_sq_subinterval hxm_nonneg hxm_le_xp hxp_le_one]
    unfold circleAntideriv
    rw [hsq_xp, hsq_xm, hasin_xp, hasin_xm]
    ring
  -- Assemble all pieces!
  have hqd := quarter_disk_integral_eq_pi_div_four
  unfold jointConverseArea
  linarith

/-- Above the critical threshold `b ≥ b*`, the slice integral equals the full quarter-disk `π/4`. -/
theorem slice_integral_ge_bStar {b : ℝ} (hb : bStar ≤ b) :
    ∫ x in (0 : ℝ)..1, sliceHeight b x = Real.pi / 4 := by
  have heq : ∫ x in (0 : ℝ)..1, sliceHeight b x = ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    unfold sliceHeight
    apply min_eq_left
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hcirc : x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt h1x]; linarith
    have hle := (quarter_disk_contained_iff b).mpr hb x (Real.sqrt (1 - x ^ 2))
      hx.1 (Real.sqrt_nonneg _) hcirc
    linarith
  rw [heq, quarter_disk_integral_eq_pi_div_four]

/-! ## Section 3: Exact Endpoints (`1/2` and `π/4`) & Strict Gap Below `b*` -/

/-- Exact endpoint at `b = 0` (subpolynomial cancellation): `jointConverseArea 0 = 1/2`. -/
theorem jointConverseArea_zero : jointConverseArea 0 = 1 / 2 := by
  unfold jointConverseArea
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]
    field_simp [ne_of_gt hs2_pos]
    linarith [hs2_sq]
  have harc : Real.arccos ((1 + 2 * (0 : ℝ)) / Real.sqrt 2) = Real.pi / 4 := by
    have : (1 + 2 * (0 : ℝ)) / Real.sqrt 2 = 1 / Real.sqrt 2 := by ring
    rw [this, ← hcos, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [harc]
  norm_num

/-- Exact endpoint at `b = b* = (√2 - 1)/2`: `jointConverseArea b* = π/4`. -/
theorem jointConverseArea_bStar : jointConverseArea bStar = Real.pi / 4 := by
  unfold jointConverseArea bStar
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : 1 + 2 * ((Real.sqrt 2 - 1) / 2) = Real.sqrt 2 := by ring
  rw [ht, div_self hs2_ne, Real.arccos_one, hs2_sq]
  norm_num

/-- Strict positivity of the circular segment area `θ - sin θ * cos θ > 0` for `0 < θ ≤ π/4`. -/
theorem circular_cap_pos {θ : ℝ} (hθ0 : 0 < θ) :
    0 < θ - Real.sin θ * Real.cos θ := by
  have h2θ : 0 < 2 * θ := by linarith
  have hsin := Real.sin_lt h2θ
  rw [Real.sin_two_mul] at hsin
  linarith

/--
Strict cancellation obstruction below `b* = (√2 - 1)/2`:
for EVERY `0 ≤ b < b*`, the joint converse area is STRICTLY less than `π / 4`
(the paper combines this with its analytic converse to obtain the necessity for `K`).
-/
theorem jointConverseArea_lt_pi_div_four {b : ℝ} (hb0 : 0 ≤ b) (hblt : b < bStar) :
    jointConverseArea b < Real.pi / 4 := by
  set t : ℝ := 1 + 2 * b
  have ht1 : 1 ≤ t := by simp only [t]; linarith
  have htlt : t < Real.sqrt 2 := by simp only [t, bStar] at hblt ⊢; linarith
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht_div_lt1 : t / Real.sqrt 2 < 1 := (div_lt_one hs2_pos).mpr htlt
  have ht_div_ge : -1 ≤ t / Real.sqrt 2 := by
    have : 0 < t / Real.sqrt 2 := by positivity
    linarith
  set θ : ℝ := Real.arccos (t / Real.sqrt 2)
  have hθ_pos : 0 < θ := by
    rw [show (0 : ℝ) = Real.arccos 1 from Real.arccos_one.symm]
    exact Real.arccos_lt_arccos ht_div_ge ht_div_lt1 (le_refl 1)
  have hcos : Real.cos θ = t / Real.sqrt 2 := Real.cos_arccos ht_div_ge (le_of_lt ht_div_lt1)
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) hθ_le_pi
  have h2t2_nn : 0 ≤ 2 - t ^ 2 := by nlinarith
  have hsin : Real.sin θ = Real.sqrt (2 - t ^ 2) / Real.sqrt 2 := by
    have hsq : Real.sin θ ^ 2 = (Real.sqrt (2 - t ^ 2) / Real.sqrt 2) ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hcos] at this
      have : Real.sin θ ^ 2 = 1 - (t / Real.sqrt 2) ^ 2 := by linarith
      rw [this, div_pow, div_pow, hs2_sq, Real.sq_sqrt h2t2_nn]
      ring
    have hr_nn : 0 ≤ Real.sqrt (2 - t ^ 2) / Real.sqrt 2 := by positivity
    nlinarith only [hsq, hsin_nn, hr_nn]
  have hprod : Real.sin θ * Real.cos θ = (t / 2) * Real.sqrt (2 - t ^ 2) := by
    rw [hsin, hcos]
    field_simp [ne_of_gt hs2_pos]
    rw [hs2_sq]
    ring
  have hcap := circular_cap_pos hθ_pos
  unfold jointConverseArea
  dsimp only [t, θ] at hcap hprod ⊢
  linarith

/-- End-to-end integral consequence: for every `0 ≤ b < b*`, `∫_0^1 sliceHeight b x < π / 4`. -/
theorem slice_integral_lt_pi_div_four {b : ℝ} (hb0 : 0 ≤ b) (hblt : b < bStar) :
    ∫ x in (0 : ℝ)..1, sliceHeight b x < Real.pi / 4 := by
  rw [slice_integral_eq_jointConverseArea hb0 (le_of_lt hblt)]
  exact jointConverseArea_lt_pi_div_four hb0 hblt

/-! ## Section 4: Finite-`N` (`m = 1024`) Separation & Sobolev Minimax Exponent Gap -/

/--
Section 6 finite-`N` (`N = 2^1024`, `ℓ = 128`, `K ≤ N^(1/8)`) separation check:
- Unrestricted lower bound `765108 / 1052676 > 0.7268`,
- Capped upper bound `(√(1 - 293761 / 1026^2) + 2 / 1024)^2 < 0.7243`,
hence strictly separated with margin `> 0.0025`.
-/
theorem finite_N_1024_separation :
    (7268 : ℝ) / 10000 < 765108 / 1052676 ∧
    (Real.sqrt (1 - (293761 : ℝ) / 1026 ^ 2) + 2 / 1024) ^ 2 < 7243 / 10000 := by
  constructor
  · norm_num
  · -- Upper bound √(1 - 293761 / 1026^2) < 8491 / 10000 via exact squaring!
    have harg : (0 : ℝ) ≤ 1 - (293761 : ℝ) / 1026 ^ 2 := by norm_num
    have hsq_le : 1 - (293761 : ℝ) / 1026 ^ 2 < (8491 / 10000 : ℝ) ^ 2 := by norm_num
    have hrt : Real.sqrt (1 - (293761 : ℝ) / 1026 ^ 2) < 8491 / 10000 := by
      have hs0 : 0 ≤ Real.sqrt (1 - (293761 : ℝ) / 1026 ^ 2) := Real.sqrt_nonneg _
      have hssq : Real.sqrt (1 - (293761 : ℝ) / 1026 ^ 2) ^ 2 = 1 - (293761 : ℝ) / 1026 ^ 2 :=
        Real.sq_sqrt harg
      nlinarith
    have hsum_nn : 0 ≤ Real.sqrt (1 - (293761 : ℝ) / 1026 ^ 2) + 2 / 1024 := by positivity
    nlinarith

/-- Section 7 isotropic Sobolev minimax exponent separation (`k = 2, s₁ = s₂ = s > 0`):
    unrestricted exponent `-s / √2` is strictly smaller than capped exponent `-s / 2`,
    so `r^(-s/√2) < r^(-s/2)` for every `r > 1, s > 0`. -/
theorem sobolev_isotropic_exponent_gap {r s : ℝ} (hr : 1 < r) (hs : 0 < s) :
    -s / Real.sqrt 2 < -s / 2 ∧ r ^ (-s / Real.sqrt 2) < r ^ (-s / 2) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hdiv : s / 2 < s / Real.sqrt 2 :=
    div_lt_div_of_pos_left hs hs2_pos hs2_lt2
  have hexp : -s / Real.sqrt 2 < -s / 2 := by
    rw [neg_div, neg_div]
    linarith
  exact ⟨hexp, Real.rpow_lt_rpow_of_exponent_lt hr hexp⟩

/-- Section 7 general anisotropic Sobolev exponent gap (`k = 2`, arbitrary `s₁, s₂ > 0`):
    `B₂ = √(s₁⁻² + s₂⁻²) < s₁⁻¹ + s₂⁻¹ = B₁`, so `-1 / B₂ < -1 / B₁`. -/
theorem sobolev_anisotropic_exponent_gap {s₁ s₂ : ℝ} (hs1 : 0 < s₁) (hs2 : 0 < s₂) :
    let B₂ := Real.sqrt ((1 / s₁) ^ 2 + (1 / s₂) ^ 2)
    let B₁ := 1 / s₁ + 1 / s₂
    B₂ < B₁ ∧ -(1 / B₂) < -(1 / B₁) := by
  dsimp only
  set w₁ := 1 / s₁
  set w₂ := 1 / s₂
  have hw1 : 0 < w₁ := by positivity
  have hw2 : 0 < w₂ := by positivity
  have hB2_pos : 0 < Real.sqrt (w₁ ^ 2 + w₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hB2_sq : Real.sqrt (w₁ ^ 2 + w₂ ^ 2) ^ 2 = w₁ ^ 2 + w₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : Real.sqrt (w₁ ^ 2 + w₂ ^ 2) < w₁ + w₂ := by nlinarith
  have hinv : 1 / (w₁ + w₂) < 1 / Real.sqrt (w₁ ^ 2 + w₂ ^ 2) :=
    one_div_lt_one_div_of_lt hB2_pos hlt
  exact ⟨hlt, by linarith⟩

end CrownJewel3

#print axioms CrownJewel3.bStar_bounds
#print axioms CrownJewel3.quarter_disk_l1_bound
#print axioms CrownJewel3.quarter_disk_contained_iff
#print axioms CrownJewel3.triangle_subset_quarter_disk
#print axioms CrownJewel3.pi_div_four_gt_half
#print axioms CrownJewel3.sliceHeight_mem_iff
#print axioms CrownJewel3.integral_sqrt_one_sub_sq_subinterval
#print axioms CrownJewel3.quarter_disk_integral_eq_pi_div_four
#print axioms CrownJewel3.triangle_integral_eq_half
#print axioms CrownJewel3.slice_integral_eq_jointConverseArea
#print axioms CrownJewel3.slice_integral_ge_bStar
#print axioms CrownJewel3.jointConverseArea_zero
#print axioms CrownJewel3.jointConverseArea_bStar
#print axioms CrownJewel3.circular_cap_pos
#print axioms CrownJewel3.jointConverseArea_lt_pi_div_four
#print axioms CrownJewel3.slice_integral_lt_pi_div_four
#print axioms CrownJewel3.finite_N_1024_separation
#print axioms CrownJewel3.sobolev_isotropic_exponent_gap
#print axioms CrownJewel3.sobolev_anisotropic_exponent_gap

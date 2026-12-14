import Cancellation
import Mathlib.Tactic.FieldSimp

/-! The four scalar premises bound one harmonic number from both sides
and two deficits from below. They depend only on the target. -/
namespace Transversal
open Real
noncomputable section

abbrev Pair (n : ℕ) := Fin n × Fin n

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

def weight (i : Fin n) : ℝ := 1 / ((i.val : ℝ) + 1)
def harmonic (n : ℕ) : ℝ := ∑ i : Fin n, weight i
def coeff (p : Pair n) : ℝ := √(weight p.1 * weight p.2)
def target (𝕜 : Type*) [RCLike 𝕜] (p : Pair n) : 𝕜 := ↑(coeff p / harmonic n)
def deficit (n l : ℕ) : ℝ :=
  ∑ p : Pair n, (coeff p ^ 2 - (max (coeff p - 1 / 2 ^ (512 + l)) 0) ^ 2)

theorem coeff_sq_sum (n : ℕ) :
    ∑ p : Pair n, coeff p ^ 2 = harmonic n ^ 2 := by
  rw [Fintype.sum_prod_type, harmonic, pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    Real.sq_sqrt (by unfold weight; positivity : 0 ≤ weight i * weight j)

theorem target_norm_sq (𝕜 : Type*) [RCLike 𝕜] (h : 0 < harmonic n) :
    ∑ p : Pair n, ‖target 𝕜 p‖ ^ 2 = 1 := by
  simp only [target, RCLike.norm_ofReal, sq_abs, div_pow, ← Finset.sum_div, coeff_sq_sum]
  exact div_self (by positivity)

theorem loss_deficit (𝕜 : Type*) [RCLike 𝕜] (h : 0 < harmonic n) (l : ℕ) :
    loss (target 𝕜 (n := n)) (cutoff (harmonic n) l) (harmonic n) = deficit n l := by
  rw [loss, mul_sub, mul_one, Finset.mul_sum, deficit, Finset.sum_sub_distrib, coeff_sq_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_pow, mul_max_of_nonneg _ _ h.le, mul_zero, mul_sub, target,
    RCLike.norm_ofReal, abs_of_nonneg (div_nonneg (show 0 ≤ coeff p from Real.sqrt_nonneg _) h.le), cutoff]
  rw [mul_div_cancel₀ _ h.ne']
  have ht : harmonic n * (1 / (harmonic n * 2 ^ (512 + l))) = 1 / 2 ^ (512 + l) := by
    field_simp
  rw [ht]

/-- Joint finite bound with explicit harmonic coefficients and partial transpose.
The scalar assumptions refer only to the target. -/
theorem finite_harmonic (A B : Matrix (Pair n) (Pair n) 𝕜)
    (hA : A.rank ≤ 2 ^ 1024) (hB : (view pt B).rank ≤ 2 ^ 1024)
    (hunit : fro (A + B) = 1)
    (hH : 710359 / 1000 ≤ harmonic n) (hU : harmonic n ≤ 7103601 / 10000)
    (hd : 143294 ≤ deficit n 128) (he : 137418 ≤ deficit n 136) :
    let f := ‖∑ p, star (target 𝕜 p) * (A+B) p p‖ ^ 2
    (fro A + fro B ≤ (2 : ℝ) ^ 128 → f ≤ 7184155 / 10000000) ∧
    (fro A + fro B ≤ (2 : ℝ) ^ 136 → f ≤ 7300795 / 10000000) := by
  have hp : 0 < harmonic n := by linarith
  constructor
  · intro hc
    exact cap128 A B hA hB hunit (target 𝕜) hc hH hU (by rw [loss_deficit 𝕜 hp]; exact hd)
  · intro hc
    exact cap136 A B hA hB hunit (target 𝕜) hc hH hU (by rw [loss_deficit 𝕜 hp]; exact he)

#print axioms coeff_sq_sum
#print axioms target_norm_sq
#print axioms loss_deficit
#print axioms finite_harmonic

end
end Transversal

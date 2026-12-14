import Harmonic

/-! Independent spelling of both cut ranks, the normalized target and the four
scalar premises. Variables remain symbolic to avoid enumerating large types. -/
namespace Transversal
open Real Matrix
noncomputable section

theorem checked_target {𝕜 : Type*} [RCLike 𝕜] (n : ℕ)
    (A B : Matrix (Fin n × Fin n) (Fin n × Fin n) 𝕜) :
    let H := ∑ i : Fin n, (1 : ℝ) / (i.val + 1 : ℝ)
    let u := fun p : Fin n × Fin n =>
      √((1 / (p.1.val + 1 : ℝ)) * (1 / (p.2.val + 1 : ℝ)))
    let D := fun l : ℕ =>
      ∑ p, (u p ^ 2 - (max (u p - 1 / 2 ^ (512 + l)) 0) ^ 2)
    let magnitude := fun X : Matrix (Fin n × Fin n) (Fin n × Fin n) 𝕜 =>
      √(∑ j, ∑ i, ‖X i j‖ ^ 2)
    let f := ‖∑ p, star (↑(u p / H) : 𝕜) * (A+B) p p‖ ^ 2
    A.rank ≤ 2 ^ 1024 →
    (Matrix.of fun p q : Fin n × Fin n => B (p.1,q.2) (q.1,p.2)).rank ≤ 2 ^ 1024 →
    magnitude (A+B) = 1 →
    710359 / 1000 ≤ H → H ≤ 7103601 / 10000 →
    143294 ≤ D 128 → 137418 ≤ D 136 →
    (magnitude A + magnitude B ≤ (2 : ℝ) ^ 128 → f ≤ 7184155 / 10000000) ∧
    (magnitude A + magnitude B ≤ (2 : ℝ) ^ 136 → f ≤ 7300795 / 10000000) :=
  finite_harmonic A B

#print axioms checked_target
end
end Transversal

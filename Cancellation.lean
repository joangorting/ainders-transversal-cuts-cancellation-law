import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite cancellation converse over the real or complex numbers.
The diagonal estimate is proved directly from the column space. -/

namespace Transversal
open Matrix Module Real
noncomputable section

variable {𝕜 ι σ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype σ]

def fro (M : Matrix ι ι 𝕜) : ℝ := √(∑ j, ∑ i, ‖M i j‖ ^ 2)

theorem diagonal_le (M : Matrix ι ι 𝕜) :
    ∑ i, ‖M i i‖ ≤ √(M.rank : ℝ) * fro M := by
  classical
  let e := PiLp.basisFun 2 𝕜 ι
  let T := Matrix.toLin e e M
  let V := LinearMap.range T
  have hr : M.rank = finrank 𝕜 V := M.rank_eq_finrank_range_toLin e e
  let c : ι → V := fun i => ⟨T (e i), e i, rfl⟩
  have hc (i j : ι) : (c i).val j = M j i := by
    change EuclideanSpace.proj j (Matrix.toLin e e M (e i)) = _
    rw [Matrix.toLin_self, map_sum]
    have hp (x : ι) : EuclideanSpace.proj j (e x) = if j = x then 1 else 0 := by
      change (e x) j = _
      rw [show e x = PiLp.single 2 x (1 : 𝕜) from PiLp.basisFun_apply _ _ _ _, PiLp.single_apply]
    simp [hp]
  let b := stdOrthonormalBasis 𝕜 V
  let J := Fin (finrank 𝕜 V)
  let a : ι × J → ℝ := fun p => ‖(b p.2).val p.1‖
  let u : ι × J → ℝ := fun p => ‖b.repr (c p.1) p.2‖
  have ha : ∑ p, a p ^ 2 = (M.rank : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, hr]
    simp only [a, ← EuclideanSpace.norm_sq_eq, Submodule.norm_coe, b.orthonormal.norm_eq_one]
    simp [J]
  have hu : ∑ p, u p ^ 2 = ∑ i, ∑ j, ‖M j i‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
    rw [← Submodule.norm_coe (c i), EuclideanSpace.norm_sq_eq]
    simp_rw [hc]
  have point (i : ι) : ‖M i i‖ ≤ ∑ j : J, a (i,j) * u (i,j) := by
    have eq : ∑ j : J, b.repr (c i) j * (b j).val i = M i i := by
      have hh := congrArg (fun x : V => EuclideanSpace.proj i x.val) (b.sum_repr (c i))
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul] at hh
      exact hh.trans (hc i i)
    rw [← eq]
    refine (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ => (norm_mul _ _).trans (mul_comm _ _)
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a u
  rw [ha, hu, Fintype.sum_prod_type] at h
  exact (Finset.sum_le_sum fun i _ => point i).trans h

/-- A change of flattening, with the old coordinate at p moved to perm.symm p. -/
def view (perm : Equiv.Perm (ι × ι)) (M : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j => M (perm (i, j)).1 (perm (i, j)).2

theorem fro_view (perm : Equiv.Perm (ι × ι)) (M : Matrix ι ι 𝕜) :
    fro (view perm M) = fro M := by
  let f : ι × ι → ℝ := fun p => ‖M p.1 p.2‖ ^ 2
  have h := Equiv.sum_comp perm f
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  unfold fro
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => ‖M i j‖ ^ 2)]
  exact congrArg Real.sqrt h

/-- All cuts may be different. The assembled matrix uses one common ordering. -/
theorem assembled_l1 (M : σ → Matrix ι ι 𝕜) (perm : σ → Equiv.Perm (ι × ι))
    (hfix : ∀ s i, perm s (i,i) = (i,i)) {R : ℕ} {C : ℝ}
    (hr : ∀ s, (view (perm s) (M s)).rank ≤ R) (hcap : ∑ s, fro (M s) ≤ C) :
    ∑ i, ‖(∑ s, M s) i i‖ ≤ √(R : ℝ) * C := by
  calc
    _ ≤ ∑ i, ∑ s, ‖M s i i‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.sum_apply]
      exact norm_sum_le _ _
    _ = ∑ s, ∑ i, ‖view (perm s) (M s) i i‖ := by
      rw [Finset.sum_comm]
      simp only [view, Matrix.of_apply, hfix]
    _ ≤ ∑ s, √(R : ℝ) * fro (M s) := by
      refine Finset.sum_le_sum fun s _ => (diagonal_le _).trans ?_
      rw [fro_view]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hr s))) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hcap (Real.sqrt_nonneg _)

theorem diagonal_l2 (X : Matrix ι ι 𝕜) :
    √(∑ i, ‖X i i‖ ^ 2) ≤ fro X := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun j _ => ?_
  exact Finset.single_le_sum (f := fun i => ‖X i j‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)

/-- Upper bound on the absolute correlation with the diagonal target w.
The parameter t is a free clipping threshold. -/
theorem clipped (M : σ → Matrix ι ι 𝕜) (perm : σ → Equiv.Perm (ι × ι))
    (hfix : ∀ s i, perm s (i,i) = (i,i)) {R : ℕ} {C : ℝ}
    (hr : ∀ s, (view (perm s) (M s)).rank ≤ R) (hcap : ∑ s, fro (M s) ≤ C)
    (hunit : fro (∑ s, M s) = 1) (w : ι → 𝕜) {t : ℝ} (ht : 0 ≤ t) :
    ‖∑ i, star (w i) * (∑ s, M s) i i‖ ≤
      √(∑ i, (max (‖w i‖ - t) 0) ^ 2) + t * (√(R : ℝ) * C) := by
  let X := ∑ s, M s
  let a := fun i => max (‖w i‖ - t) 0
  let z := fun i => ‖X i i‖
  have hl := assembled_l1 M perm hfix hr hcap
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a z
  have hcs' : ∑ i, a i * z i ≤ √(∑ i, a i ^ 2) := by
    refine hcs.trans ?_
    have h2 : √(∑ i, z i ^ 2) ≤ 1 := (diagonal_l2 X).trans_eq hunit
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h2
  calc
    _ ≤ ∑ i, ‖star (w i) * X i i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (a i * z i + t * z i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_star, ← add_mul]
      exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (le_max_left _ _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add hcs' (mul_le_mul_of_nonneg_left hl ht)

/-- For any number of wires, exchange the ends exactly on the marked wires. -/
def flipWires {κ : Type*} (d : κ → Type*) (s : κ → Bool) :
    Equiv.Perm ((∀ j, d j) × (∀ j, d j)) where
  toFun p := (fun j => if s j then p.2 j else p.1 j,
              fun j => if s j then p.1 j else p.2 j)
  invFun p := (fun j => if s j then p.2 j else p.1 j,
              fun j => if s j then p.1 j else p.2 j)
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : s j = true <;> simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : s j = true <;> simp [h]

theorem clipped_transversal {κ : Type*} [Fintype κ] {d : κ → Type*} [∀ j, Fintype (d j)]
    [DecidableEq κ] (M : σ → Matrix (∀ j, d j) (∀ j, d j) 𝕜)
    (s : σ → κ → Bool) {R : ℕ} {C : ℝ}
    (hr : ∀ a, (view (flipWires d (s a)) (M a)).rank ≤ R)
    (hcap : ∑ a, fro (M a) ≤ C) (hunit : fro (∑ a, M a) = 1)
    (w : (∀ j, d j) → 𝕜) {t : ℝ} (ht : 0 ≤ t) :
    ‖∑ i, star (w i) * (∑ a, M a) i i‖ ≤
      √(∑ i, (max (‖w i‖ - t) 0) ^ 2) + t * (√(R : ℝ) * C) := by
  apply clipped M (fun a => flipWires d (s a)) _ hr hcap hunit w ht
  intro a i
  simp [flipWires]

/-- On a product of two index sets the second transversal flattening
is exactly partial transpose. -/
def pt {α β : Type*} : Equiv.Perm ((α × β) × (α × β)) where
  toFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable {α β : Type*} [Fintype α] [Fintype β]

theorem two_cuts (A B : Matrix (α × β) (α × β) 𝕜) {R : ℕ} {C : ℝ}
    (hA : A.rank ≤ R) (hB : (view pt B).rank ≤ R)
    (hcap : fro A + fro B ≤ C) (hunit : fro (A + B) = 1)
    (w : α × β → 𝕜) {t : ℝ} (ht : 0 ≤ t) :
    ‖∑ i, star (w i) * (A+B) i i‖ ≤
      √(∑ i, (max (‖w i‖ - t) 0) ^ 2) + t * (√(R : ℝ) * C) := by
  let M := fun b : Bool => if b then A else B
  let f : Bool → Equiv.Perm ((α × β) × (α × β)) :=
    fun b => if b then Equiv.refl _ else pt
  have he : (∑ a, M a) = A + B := by simp [M]
  have hf : ∀ a i, f a (i,i) = (i,i) := by intro a i; cases a <;> rfl
  have hr : ∀ a, (view (f a) (M a)).rank ≤ R := by
    intro a
    cases a
    · exact hB
    · exact hA
  have hc : ∑ a, fro (M a) ≤ C := by simpa [Fintype.sum_bool, M] using hcap
  have h := clipped M f hf hr hc (he.symm ▸ hunit) w ht
  rwa [he] at h

/-- The soft threshold loses at least the mass of the tail,
including the coefficient exactly equal to t. -/
theorem clipped_le_head (w : ι → 𝕜) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, (max (‖w i‖ - t) 0) ^ 2 ≤ ∑ i, if t < ‖w i‖ then ‖w i‖ ^ 2 else 0 := by
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ ht) (norm_nonneg _)) _
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    simp

/-- Loss is measured on the target alone, in the unscaled harmonic units. -/
def loss (w : ι → 𝕜) (t H : ℝ) :=
  H ^ 2 * (1 - ∑ i, (max (‖w i‖ - t) 0) ^ 2)

theorem loss_bound (A B : Matrix (α × β) (α × β) 𝕜) {R : ℕ} {C : ℝ}
    (hA : A.rank ≤ R) (hB : (view pt B).rank ≤ R)
    (hcap : fro A + fro B ≤ C) (hunit : fro (A + B) = 1)
    (w : α × β → 𝕜) {t H D U : ℝ} (ht : 0 ≤ t) (hH : 0 < H) (hU : H ≤ U)
    (hD : 0 ≤ D) (hloss : D ≤ loss w t H) :
    ‖∑ i, star (w i) * (A+B) i i‖ ≤
      √(1 - D / U ^ 2) + t * (√(R : ℝ) * C) := by
  refine (two_cuts A B hA hB hcap hunit w ht).trans (add_le_add_left ?_ _)
  apply Real.sqrt_le_sqrt
  rw [le_sub_comm]
  apply le_trans (div_le_div_of_nonneg_left hD (by positivity : 0 < H ^ 2)
    (pow_le_pow_left₀ hH.le hU 2))
  rw [div_le_iff₀ (by positivity : 0 < H ^ 2), mul_comm]
  exact hloss

def cutoff (H : ℝ) (l : ℕ) := 1 / (H * 2 ^ (512 + l))

theorem cutoff_cost {H : ℝ} (h : 710359 / 1000 ≤ H) (l : ℕ) :
    cutoff H l * (√(↑(2 ^ 1024 : ℕ) : ℝ) * (2 : ℝ) ^ l) ≤ 140774 / 100000000 := by
  have hp : 0 < H := by linarith
  have hs : √(↑(2 ^ 1024 : ℕ) : ℝ) = (2 : ℝ) ^ 512 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show 1024 = 512 * 2 by rfl, pow_mul,
        Real.sqrt_sq (by positivity)]
  rw [cutoff, hs, ← pow_add, one_div, mul_inv, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]
  rw [← one_div, div_le_iff₀ hp]
  linarith

/-- Only the bounds on H and on target loss require harmonic analysis.
No assumption on matrix alignment or the signs of the summands. -/
theorem numeric_bound (A B : Matrix (α × β) (α × β) 𝕜)
    (hA : A.rank ≤ 2 ^ 1024) (hB : (view pt B).rank ≤ 2 ^ 1024)
    (hunit : fro (A + B) = 1) (w : α × β → 𝕜) {H D z : ℝ} {l : ℕ}
    (hcap : fro A + fro B ≤ (2 : ℝ) ^ l)
    (hH : 710359 / 1000 ≤ H) (hU : H ≤ 7103601 / 10000)
    (hD : 0 ≤ D) (hloss : D ≤ loss w (cutoff H l) H)
    (hz : 0 ≤ z) (hs : 1 - D / (7103601 / 10000) ^ 2 ≤ z ^ 2) :
    ‖∑ i, star (w i) * (A+B) i i‖ ^ 2 ≤ (z + 140774 / 100000000) ^ 2 := by
  have hp : 0 < H := by linarith
  have ht : 0 ≤ cutoff H l := by unfold cutoff; positivity
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (loss_bound A B hA hB hcap hunit w ht hp hU hD hloss).trans
    (add_le_add (Real.sqrt_le_iff.mpr ⟨hz,hs⟩) (cutoff_cost hH l))

theorem cap128 (A B : Matrix (α × β) (α × β) 𝕜)
    (hA : A.rank ≤ 2 ^ 1024) (hB : (view pt B).rank ≤ 2 ^ 1024)
    (hunit : fro (A + B) = 1) (w : α × β → 𝕜) {H : ℝ}
    (hcap : fro A + fro B ≤ (2 : ℝ) ^ 128)
    (hH : 710359 / 1000 ≤ H) (hU : H ≤ 7103601 / 10000)
    (hloss : 143294 ≤ loss w (cutoff H 128) H) :
    ‖∑ i, star (w i) * (A+B) i i‖ ^ 2 ≤ 7184155 / 10000000 := by
  refine (numeric_bound A B hA hB hunit w (z := 8461862 / 10000000) hcap hH hU
    (by norm_num) hloss (by norm_num) (by norm_num)).trans ?_
  norm_num

theorem cap136 (A B : Matrix (α × β) (α × β) 𝕜)
    (hA : A.rank ≤ 2 ^ 1024) (hB : (view pt B).rank ≤ 2 ^ 1024)
    (hunit : fro (A + B) = 1) (w : α × β → 𝕜) {H : ℝ}
    (hcap : fro A + fro B ≤ (2 : ℝ) ^ 136)
    (hH : 710359 / 1000 ≤ H) (hU : H ≤ 7103601 / 10000)
    (hloss : 137418 ≤ loss w (cutoff H 136) H) :
    ‖∑ i, star (w i) * (A+B) i i‖ ^ 2 ≤ 7300795 / 10000000 := by
  refine (numeric_bound A B hA hB hunit w (z := 8530391 / 10000000) hcap hH hU
    (by norm_num) hloss (by norm_num) (by norm_num)).trans ?_
  norm_num

#print axioms cutoff_cost
#print axioms numeric_bound
#print axioms cap128
#print axioms cap136
#print axioms diagonal_le
#print axioms fro_view
#print axioms assembled_l1
#print axioms diagonal_l2
#print axioms clipped
#print axioms clipped_transversal
#print axioms two_cuts
#print axioms clipped_le_head
#print axioms loss_bound

end
end Transversal

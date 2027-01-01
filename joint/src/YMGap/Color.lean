import YangMillsMassGap.R5_Transfer
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # The trace around a rectangle as a sum of products -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 ComplexConjugate
noncomputable section
namespace YMGap.Color

variable {d : ℕ} {G : UGroup d}

/-- An entry. -/
def en (u : G.carrier) (i j : Fin d) : ℂ := (u : Matrix (Fin d) (Fin d) ℂ) i j

lemma en_le (u : G.carrier) (i j : Fin d) : ‖en u i j‖ ≤ 1 := entry_norm_bound_of_unitary (G.le_unitary u.2) i j

lemma en_cont (i j : Fin d) : Continuous fun u : G.carrier => en u i j := by
  unfold en; exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- The real or the imaginary part. -/
def co (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

lemma co_cont (b : Bool) : Continuous (co b) := by
  cases b
  · exact Complex.continuous_im
  · exact Complex.continuous_re

lemma co_le (b : Bool) (z : ℂ) : |co b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

lemma co_two (z w : ℂ) : ∑ b, co b z * co b w = (z * conj w).re := by
  simp [Fintype.sum_bool, co, Complex.mul_re]

/-- The full trace. -/
def ctr (u : G.carrier) : ℂ := Matrix.trace (u : Matrix (Fin d) (Fin d) ℂ)

lemma ctr_mul (u w : G.carrier) : ctr (u * w⁻¹) = ∑ i, ∑ j, en u i j * conj (en w i j) := by
  unfold ctr en
  simp only [Submonoid.coe_mul, UGroup.coe_inv, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]; rfl

lemma ctr_self (u : G.carrier) : ∑ i, ∑ j, en u i j * conj (en u i j) = d := by
  rw [← ctr_mul, mul_inv_cancel]; simp [ctr]

/-- The index of an entry with its real or imaginary part. -/
abbrev Ix (d : ℕ) := Fin d × Fin d × Bool

lemma dot (u w : G.carrier) : ∑ c : Ix d, co c.2.2 (en u c.1 c.2.1) * co c.2.2 (en w c.1 c.2.1) = reTrG G (u * w⁻¹) := by
  simp_rw [Fintype.sum_prod_type, co_two]
  show _ = (ctr (u * w⁻¹)).re
  rw [ctr_mul]; simp [Complex.re_sum]

lemma dot_self (u : G.carrier) : ∑ c : Ix d, co c.2.2 (en u c.1 c.2.1) ^ 2 = d := by
  simp_rw [sq]; rw [dot, mul_inv_cancel]; simp [reTrG]

/-- The index for the rectangle. -/
abbrev Jx (d : ℕ) := Fin d × Fin d × Fin d × Fin d × Bool

/-- The part of the two long sides. -/
def ee (c : Jx d) (g h : G.carrier) : ℝ := co c.2.2.2.2 (en g c.1 c.2.1 * conj (en h c.2.2.2.1 c.2.2.1))

/-- The part of the two short sides. -/
def uu (c : Jx d) (v w : G.carrier) : ℝ := (if c.2.2.2.2 then 1 else -1) * co c.2.2.2.2 (en v c.2.1 c.2.2.1 * conj (en w c.1 c.2.2.2.1))

lemma ee_le (c : Jx d) (g h : G.carrier) : |ee c g h| ≤ 1 := by
  refine (co_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_conj]; exact mul_le_one₀ (en_le _ _ _) (norm_nonneg _) (en_le _ _ _)

lemma uu_le (c : Jx d) (g h : G.carrier) : |uu c g h| ≤ 1 := by
  have e : |(if c.2.2.2.2 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
  unfold uu
  rw [abs_mul, e, one_mul]
  refine (co_le _ _).trans ?_
  rw [norm_mul, RCLike.norm_conj]; exact mul_le_one₀ (en_le _ _ _) (norm_nonneg _) (en_le _ _ _)

lemma ee_cont (c : Jx d) : Continuous fun p : G.carrier × G.carrier => ee c p.1 p.2 :=
  (co_cont _).comp (((en_cont _ _).comp continuous_fst).mul (Complex.continuous_conj.comp ((en_cont _ _).comp continuous_snd)))

lemma uu_cont (c : Jx d) : Continuous fun p : G.carrier × G.carrier => uu c p.1 p.2 :=
  continuous_const.mul ((co_cont _).comp (((en_cont _ _).comp continuous_fst).mul (Complex.continuous_conj.comp ((en_cont _ _).comp continuous_snd))))

lemma re_bool (z w : ℂ) : ∑ b : Bool, ((if b then (1 : ℝ) else -1) * co b z) * co b w = (z * w).re := by
  simp [Fintype.sum_bool, co, Complex.mul_re]; ring

lemma rev3 (f : Fin d → Fin d → Fin d → ℝ) : ∑ j, ∑ k, ∑ l, f j k l = ∑ l, ∑ k, ∑ j, f j k l :=
  (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).trans Finset.sum_comm

/-- The trace around the rectangle. -/
lemma rect (g v h w : G.carrier) : ∑ c : Jx d, uu c v w * ee c g h = reTrG G (g * v * h⁻¹ * w⁻¹) := by
  have e1 : ∑ c : Jx d, uu c v w * ee c g h = ∑ i, ∑ j, ∑ k, ∑ l, ((en v j k * conj (en w i l)) * (en g i j * conj (en h l k))).re := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    exact re_bool (en v j k * conj (en w i l)) (en g i j * conj (en h l k))
  have e2 : ctr (g * v * h⁻¹ * w⁻¹) = ∑ i, ∑ l, ∑ k, ∑ j, (en v j k * conj (en w i l)) * (en g i j * conj (en h l k)) := by
    rw [ctr_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have : en (g * v * h⁻¹) i l = ∑ k, (∑ j, en g i j * en v j k) * conj (en h l k) := by
      unfold en; simp only [Submonoid.coe_mul, UGroup.coe_inv, Matrix.mul_apply, Matrix.star_apply]; rfl
    rw [this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  show _ = (ctr (g * v * h⁻¹ * w⁻¹)).re
  rw [e2, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Complex.re_sum]
  exact rev3 _

/-- The product of the two traces along the long sides. -/
def pair (g h : G.carrier) : ℝ := (ctr g * conj (ctr h)).re

lemma long (g h g' h' : G.carrier) : ∑ c : Jx d, ee c g h * ee c g' h' = pair (g * g'⁻¹) (h * h'⁻¹) := by
  have e1 : ∑ c : Jx d, ee c g h * ee c g' h' = ∑ i, ∑ j, ∑ k, ∑ l, ((en g i j * conj (en h l k)) * conj (en g' i j * conj (en h' l k))).re := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    exact co_two _ _
  have e2 : ctr (g * g'⁻¹) * conj (ctr (h * h'⁻¹)) = ∑ i, ∑ j, ∑ k, ∑ l, (en g i j * conj (en h l k)) * conj (en g' i j * conj (en h' l k)) := by
    rw [ctr_mul, ctr_mul, Finset.sum_comm (f := fun l k => en h l k * conj (en h' l k)), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, Complex.conj_conj]; ring
  rw [e1, pair, e2]; simp [Complex.re_sum]

lemma short (v w : G.carrier) : ∑ c : Jx d, uu c v w ^ 2 = (d : ℝ) ^ 2 := by
  have e1 : ∑ c : Jx d, uu c v w ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l, ((en v j k * conj (en w i l)) * conj (en v j k * conj (en w i l))).re := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← co_two]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold uu; cases b <;> simp <;> ring
  have e2 : ((d : ℂ) * d) = ∑ i, ∑ j, ∑ k, ∑ l, (en v j k * conj (en w i l)) * conj (en v j k * conj (en w i l)) := by
    refine (congrArg₂ (· * ·) (ctr_self w).symm (ctr_self v).symm).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, Complex.conj_conj]; ring
  have e3 := congrArg Complex.re e2
  simp only [Complex.re_sum] at e3
  rw [e1, ← e3]; simp; ring

lemma pair_le (g h : G.carrier) : |pair g h| ≤ (d : ℝ) ^ 2 := by
  have t : ∀ u : G.carrier, ‖ctr u‖ ≤ d := fun u => by
    unfold ctr Matrix.trace
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => en_le u i i).trans_eq (by simp)
  unfold pair
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj, sq]; exact mul_le_mul (t g) (t h) (norm_nonneg _) (Nat.cast_nonneg d)

lemma ctr_cont : Continuous (ctr (G := G)) := continuous_subtype_val.matrix_trace

lemma pair_cont : Continuous fun p : G.carrier × G.carrier => pair p.1 p.2 :=
  Complex.continuous_re.comp ((ctr_cont.comp continuous_fst).mul (Complex.continuous_conj.comp (ctr_cont.comp continuous_snd)))

lemma pair_co (g h : G.carrier) : pair g h = ∑ b, co b (ctr g) * co b (ctr h) := (co_two _ _).symm

end YMGap.Color
end
#print axioms YMGap.Color.rect
#print axioms YMGap.Color.long
#print axioms YMGap.Color.short

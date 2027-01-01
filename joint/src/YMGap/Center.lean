import YMGap.Exchange

/-! # The center is a symmetry of one time step

All links through a plane are multiplied by an element of the center of the gauge group. Every plaquette keeps its value, so the kernel of one step does not change. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.TwoTime YMGap.Exchange
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Center

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

section Center
/-- Multiply every link in direction `i` which starts at the last plane `y i = -1` by `z`. -/
def center (i : Fin 3) (z : G.carrier) (V : SConfigG G S) : SConfigG G S := fun e => (if e.2 = i ∧ e.1 e.2 = -1 then z else 1) * V e

lemma four_cancel {H : Type*} [Group H] {z w : H} (hz : ∀ g, z * g = g * z) (hw : ∀ g, w * g = g * w) (a b c e : H) :
    z * a * (w * b) * (z * c)⁻¹ * (w * e)⁻¹ = a * b * c⁻¹ * e⁻¹ := by
  have hz' : ∀ g, g * z⁻¹ = z⁻¹ * g := fun g => by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hz, mul_inv_cancel_right]
  have hw' : ∀ g, g * w⁻¹ = w⁻¹ * g := fun g => by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hw, mul_inv_cancel_right]
  calc _ = z * (a * (w * b) * c⁻¹ * z⁻¹) * e⁻¹ * w⁻¹ := by group
    _ = z * (z⁻¹ * (a * (w * b) * c⁻¹)) * e⁻¹ * w⁻¹ := by rw [hz']
    _ = (a * (w * b) * c⁻¹ * e⁻¹) * w⁻¹ := by group
    _ = w⁻¹ * (a * (w * b) * c⁻¹ * e⁻¹) := hw' _
    _ = w⁻¹ * ((a * w) * (b * c⁻¹ * e⁻¹)) := by group
    _ = w⁻¹ * ((w * a) * (b * c⁻¹ * e⁻¹)) := by rw [hw]
    _ = _ := by group

variable {z : G.carrier} (hz : ∀ g, z * g = g * z) (i : Fin 3)

include hz in
lemma ite_central (p : Prop) [Decidable p] (g : G.carrier) : (if p then z else 1) * g = g * (if p then z else 1) := by
  split_ifs
  · exact hz g
  · rw [one_mul, mul_one]

include hz in
lemma center_sHol (V : SConfigG G S) (q : SPlaq S) : sHol (center i z V) q = sHol V q := by
  obtain ⟨y, ⟨k, l⟩, hkl⟩ := q
  have h1 : sshift y k l = y l := by unfold sshift; rw [if_neg (ne_of_gt hkl), add_zero]
  have h2 : sshift y l k = y k := by unfold sshift; rw [if_neg (ne_of_lt hkl), add_zero]
  unfold sHol center
  simp only [h1, h2]
  exact four_cancel (ite_central hz _) (ite_central hz _) _ _ _ _

include hz in
lemma center_tTerm (V V' : SConfigG G S) (W : TConfigG G S) (e : SLink S) : tTerm (center i z V) (center i z V') W e = tTerm V V' W e := by
  unfold tTerm center
  have h := ite_central hz (e.2 = i ∧ e.1 e.2 = -1)
  set w : G.carrier := if e.2 = i ∧ e.1 e.2 = -1 then z else 1
  have := four_cancel (z := w) (w := 1) h (fun g => by rw [one_mul, mul_one]) (W e.1 * V' e) (W (sshift e.1 e.2))⁻¹ (V e) 1
  have g : W e.1 * (w * V' e) * (W (sshift e.1 e.2))⁻¹ * (w * V e)⁻¹ = W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹ := by
    have a : W e.1 * (w * V' e) = w * (W e.1 * V' e) := by rw [← mul_assoc, ← h, mul_assoc]
    rw [a]; simpa using this
  rw [g]

include hz in
/-- The center is a symmetry of one step. -/
lemma center_kernel (x y : SConfigG G S) : kernel β (center i z x) (center i z y) = kernel β x y := by
  unfold kernel sActionG tAction
  simp_rw [center_sHol hz, center_tTerm hz]

lemma center_pres (z : G.carrier) : MeasurePreserving (center (S := S) i z) (sHaarG G (S := S)) (sHaarG G (S := S)) := by
  unfold sHaarG
  exact measurePreserving_pi _ _ fun e => measurePreserving_mul_left (haarG G) _

end Center

/-- `-1` is in the center of SU(2), so the theorem has content there. -/
def minusOne : UGroup.su2.carrier := ⟨-1, by
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]; simp
  · rw [Matrix.det_neg]; simp⟩

lemma minusOne_central (g : UGroup.su2.carrier) : minusOne * g = g * minusOne := Subtype.ext (by
  show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * g = g * (-1 : Matrix (Fin 2) (Fin 2) ℂ); simp)

lemma minusOne_ne : minusOne ≠ 1 := fun h => by
  have h1 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  have h2 : (-1 : ℂ) = 1 := by simpa [minusOne] using h1
  norm_num at h2


end YMGap.Center
end

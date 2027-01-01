import YMGap.Crude

/-! # Patches with weights

Knabe's argument with a weight for each block in each patch. Weights that fall off smoothly towards the boundary of the patch lose much less there than sharp patches
do. For spin chains this is due to Gosset and Mozgunov (J. Math. Phys. 57, 2016). -/

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxDecay
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Weight

section Vectors
variable {β σ H : Type*} [Fintype β] [DecidableEq β] [Fintype σ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The overlap of two blocks: the sum over the patches of the products of their weights. -/
def ovl (c : σ → β → ℝ) (b v : β) : ℝ := ∑ s, c s b * c s v

open Classical in
/-- **Knabe's inequality with weights.** -/
theorem knabe (x : β → H) (R : β → β → Prop) (far : ∀ b v, b ≠ v → ¬ R b v → 0 ≤ (⟪x b, x v⟫_ℂ).re)
    (c : σ → β → ℝ) {a : ℝ} (ha : ∀ b, ovl c b b = a) {D ε : ℝ}
    (hD : ∀ b, ∑ v ∈ Finset.univ.filter (fun v => b ≠ v ∧ R b v), (a - ovl c b v) ≤ D)
    (hR : ∀ b v, R b v → R v b)
    (hp : ε * (a * ∑ b, ‖x b‖ ^ 2) ≤ ∑ s, ‖∑ b, (c s b : ℂ) • x b‖ ^ 2) :
    (ε * a - D) * ∑ b, ‖x b‖ ^ 2 ≤ a * ‖∑ b, x b‖ ^ 2 := by
  have cle : ∀ b v, ovl c b v ≤ a := fun b v => by
    have h1 : ∑ s, c s b * c s v ≤ ∑ s, (c s b * c s b + c s v * c s v) / 2 :=
      Finset.sum_le_sum fun s _ => by nlinarith [sq_nonneg (c s b - c s v)]
    have h2 : ∑ s, (c s b * c s b + c s v * c s v) / 2 = (ovl c b b + ovl c v v) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]; rfl
    rw [h2, ha, ha] at h1
    exact h1.trans (by linarith)
  have csymm : ∀ b v, ovl c b v = ovl c v b := fun b v => Finset.sum_congr rfl fun s _ => mul_comm _ _
  let r : β → β → ℝ := fun b v => (⟪x b, x v⟫_ℂ).re
  have rabs : ∀ b v, -r b v ≤ (‖x b‖ ^ 2 + ‖x v‖ ^ 2) / 2 := fun b v => by
    have h1 : |r b v| ≤ ‖x b‖ * ‖x v‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith [neg_abs_le (r b v), sq_nonneg (‖x b‖ - ‖x v‖)]
  have e1 : ∑ s, ‖∑ b, (c s b : ℂ) • x b‖ ^ 2 = ∑ b, ∑ v, ovl c b v * r b v := by
    have : ∀ s, ‖∑ b, (c s b : ℂ) • x b‖ ^ 2 = ∑ b, ∑ v, c s b * c s v * r b v := fun s => by
      rw [Patch.norm_sum_sq]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_assoc]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  let w : β → β → ℝ := fun b v => if b ≠ v ∧ R b v then a - ovl c b v else 0
  have wsymm : ∀ b v, w b v = w v b := fun b v => by
    simp only [w, csymm b v]
    congr 1
    exact propext ⟨fun h => ⟨h.1.symm, hR _ _ h.2⟩, fun h => ⟨h.1.symm, hR _ _ h.2⟩⟩
  have wD : ∀ b, ∑ v, w b v ≤ D := fun b => by
    simp only [w]; rw [← Finset.sum_filter]; exact hD b
  have pt : ∀ b v, ovl c b v * r b v ≤ a * r b v + w b v * ((‖x b‖ ^ 2 + ‖x v‖ ^ 2) / 2) := fun b v => by
    have h1 := cle b v
    by_cases hbv : b = v
    · subst hbv; rw [ha b]; simp [w]
    · by_cases hr : R b v
      · have : w b v = a - ovl c b v := if_pos ⟨hbv, hr⟩
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left (rabs b v) (sub_nonneg.2 h1)]
      · have : w b v = 0 := if_neg fun h => hr h.2
        rw [this, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_right h1 (far b v hbv hr)
  have e3 : ∑ b, ∑ v, w b v * ((‖x b‖ ^ 2 + ‖x v‖ ^ 2) / 2) = ∑ b, (∑ v, w b v) * ‖x b‖ ^ 2 := by
    have h1 : ∑ b, ∑ v, w b v * ‖x v‖ ^ 2 = ∑ b, (∑ v, w b v) * ‖x b‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by rw [wsymm]
    have h2 : ∑ b, ∑ v, w b v * ‖x b‖ ^ 2 = ∑ b, (∑ v, w b v) * ‖x b‖ ^ 2 :=
      Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    have h3 : ∀ b v, w b v * ((‖x b‖ ^ 2 + ‖x v‖ ^ 2) / 2) = (w b v * ‖x b‖ ^ 2) / 2 + (w b v * ‖x v‖ ^ 2) / 2 := fun b v => by ring
    simp_rw [h3, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [h1, h2]; ring
  rw [e1] at hp
  have f2 : ∑ b, ∑ v, ovl c b v * r b v ≤ a * ‖∑ b, x b‖ ^ 2 + D * ∑ b, ‖x b‖ ^ 2 := by
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun v _ => pt b v).trans ?_
    simp_rw [Finset.sum_add_distrib]
    rw [e3, Patch.norm_sum_sq, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun b _ => (Finset.mul_sum _ _ _).ge) ?_
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (wD b) (sq_nonneg _)
  linarith

end Vectors

section Measure
open YMGap.Crude
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {β : Type*} [Fintype β] [DecidableEq β] (B D : β → Set ι)
  (u t : β → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ (b : β) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))
  (w : C(ι → X, ℝ)) (hw : ∀ U, 0 < w U) (hμw : ∀ F : C(ι → X, ℂ), ∫ U, F U ∂μ = ∫ U, F U * ((w U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))

open Classical in
include ht huD hμ hw hμw in
/-- **Weighted patches control every function**, for a positive density on a finite lattice. -/
theorem patch_variance (hB : ∀ e, ∃ b, e ∈ B b) {σ : Type*} [Fintype σ] (c : σ → β → ℝ) {a : ℝ} (a0 : 0 < a) (ha : ∀ b, ovl c b b = a)
    {d ε : ℝ} (hd : ∀ b, ∑ v ∈ Finset.univ.filter (fun v => b ≠ v ∧ R B D b v), (a - ovl c b v) ≤ d) (hgap : d < ε * a)
    (hp : ∀ f : C(ι → X, ℂ), ε * (a * ∑ b, ‖J μ (f - E m B u hu b f)‖ ^ 2) ≤ ∑ s, ‖∑ b, (c s b : ℂ) • J μ (f - E m B u hu b f)‖ ^ 2)
    (f : C(ι → X, ℂ)) (F' : β → C(ι → X, ℂ)) (hF' : ∀ b, Dep (B b)ᶜ (F' b)) :
    ∫ U, ‖f U - ∫ V, f V ∂μ‖ ^ 2 ∂μ ≤ 2 / min (ε - d / a) 1 * ∑ b, ∫ U, ‖f U - F' b U‖ ^ 2 ∂μ := by
  have g0 : 0 < ε - d / a := by rw [sub_pos, div_lt_iff₀ a0]; exact hgap
  have hs := symm m B u t hu ht μ hμ
  have hi : ∀ b f, E m B u hu b (E m B u hu b f) = E m B u hu b f := fun b f => avg_idem m (B b) (u b) (hu b) f
  have m0 : ∀ b f, mean μ (f - E m B u hu b f) = 0 := fun b f => by
    rw [map_sub, sub_eq_zero]; exact (mean_E m B u t hu ht μ hμ b f).symm
  obtain ⟨C, hC, hc⟩ := crude m B u t hu ht μ hμ w hw hμw hB
  have key := Patch.upgrade (J μ) (N μ) (E m B u hu) hs hi (fun b f => by rw [N_apply, m0, zero_smul, sub_zero])
    (fun b f g => by
      rw [N_apply, inner_sub_left, inner_smul_left]
      have : ⟪J μ 1, J μ (g - E m B u hu b g)⟫_ℂ = 0 := by
        rw [J_inner, star_one, mul_one]; exact m0 b g
      rw [this, mul_zero, sub_zero])
    (lt_min g0 one_pos) (min_le_right _ _) hC (fun f => by
      have h := knabe (fun b => J μ (f - E m B u hu b f)) (R B D) (fun b v _ h => far_nonneg m B D u t hu huD ht μ hμ b v h f) c ha hd
        (R_symm B D) (hp f)
      have e : ε - d / a = (ε * a - d) / a := by field_simp
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun b _ => sq_nonneg _)).trans ?_
      rw [e, div_mul_eq_mul_div, div_le_iff₀ a0, mul_comm (‖_‖ ^ 2)]
      exact h) hc f
  rw [N_norm] at key
  refine key.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity))
  rw [show (∫ U, ‖f U - F' b U‖ ^ 2 ∂μ) = ‖J μ (f - F' b)‖ ^ 2 from (J_norm μ (f - F' b)).symm]
  exact pow_le_pow_left₀ (norm_nonneg _) (best m B u t hu ht μ hμ b f _ (hF' b)) 2

end Measure
end YMGap.Weight
end
#print axioms YMGap.Weight.patch_variance

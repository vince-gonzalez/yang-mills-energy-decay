import YMGap.Near

/-! # A reflection bounds what is seen from outside a half

Let a reflection preserve the measure and fix everything that the average of `f` over a region depends on. Then the square norm of that average is the
correlation of `f` with its mirror image. No smallness of any kind is used. -/

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxDecay
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Mirror
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {β : Type*} [Fintype β] [DecidableEq β] (B D : β → Set ι)
  (u t : β → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ (b : β) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))
  (θ : C(ι → X, ι → X)) (hθ : ∀ U, θ (θ U) = U) (hp : ∀ F : C(ι → X, ℂ), ∫ U, F (θ U) ∂μ = ∫ U, F U ∂μ)

include hu ht hμ hθ hp huD in
/-- **The mirror identity.** -/
theorem mirror (b : β) {S F : Set ι} {f : C(ι → X, ℂ)} (hS : Dep S f) (hF : (S ∪ D b) \ B b ⊆ F) (fix : ∀ U, ∀ e ∈ F, θ U e = U e)
    (far : Dep (B b)ᶜ (f.comp θ)) :
    ∫ U, f U * (starRingEnd ℂ) (f (θ U)) ∂μ = ((‖J μ (E m B u hu b f)‖ ^ 2 : ℝ) : ℂ) := by
  have hs := symm m B u t hu ht μ hμ
  have hi : ∀ f, E m B u hu b (E m B u hu b f) = E m B u hu b f := fun f => avg_idem m (B b) (u b) (hu b) f
  set h := E m B u hu b f with hh
  have hdep : Dep F h := (avg_dep m (B b) (u b) (hu b) hS (huD b)).mono hF
  have hfix : h.comp θ = h := by
    ext U; exact hdep _ _ fun e he => fix U e he
  have off : E m B u hu b (f.comp θ) = f.comp θ := avg_off m (B b) (u b) (hu b) far
  have e1 : ∫ U, f U * (starRingEnd ℂ) (f (θ U)) ∂μ = ⟪J μ (f.comp θ), J μ f⟫_ℂ := by rw [J_inner]; rfl
  have e2 : ⟪J μ (f.comp θ), J μ f⟫_ℂ = ⟪J μ (f.comp θ), J μ h⟫_ℂ := by rw [hh, ← hs, off]
  have e3 : ⟪J μ (f.comp θ), J μ h⟫_ℂ = ⟪J μ f, J μ h⟫_ℂ := by
    rw [J_inner, J_inner, ← hp (h * star f)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change h U * star (f (θ U)) = h (θ U) * star (f (θ U))
    rw [show h (θ U) = h U from congrArg (fun k : C(ι → X, ℂ) => k U) hfix]
  have e4 : ⟪J μ f, J μ h⟫_ℂ = ⟪J μ h, J μ h⟫_ℂ := by
    conv_rhs => rw [hh, hs, hi]
  rw [e1, e2, e3, e4, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

include hu ht hμ hθ hp huD in
/-- What any function of the outside sees of `f` is bounded by the correlation of `f` with its mirror image. -/
theorem seen_from_outside (b : β) {S F : Set ι} {f : C(ι → X, ℂ)} (hS : Dep S f) (hF : (S ∪ D b) \ B b ⊆ F) (fix : ∀ U, ∀ e ∈ F, θ U e = U e)
    (far : Dep (B b)ᶜ (f.comp θ)) {G : C(ι → X, ℂ)} (hG : Dep (B b)ᶜ G) :
    ‖∫ U, f U * G U ∂μ‖ ^ 2 ≤ (∫ U, f U * (starRingEnd ℂ) (f (θ U)) ∂μ).re * ∫ U, ‖G U‖ ^ 2 ∂μ := by
  rw [mirror m B D u t hu huD ht μ hμ θ hθ hp b hS hF fix far, Complex.ofReal_re, ← J_norm]
  have hs := symm m B u t hu ht μ hμ
  have hG' : Dep (B b)ᶜ (star G) := fun U V h => congrArg star (hG U V h)
  have e1 : ∫ U, f U * G U ∂μ = ⟪J μ (star G), J μ (E m B u hu b f)⟫_ℂ := by
    rw [← hs, show E m B u hu b (star G) = star G from avg_off m (B b) (u b) (hu b) hG', J_inner, star_star]; rfl
  have e2 : ‖J μ (star G)‖ ^ 2 = ‖J μ G‖ ^ 2 := by
    rw [J_norm, J_norm]; simp
  rw [e1, ← e2, ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

end YMGap.Mirror
end
#print axioms YMGap.Mirror.mirror
#print axioms YMGap.Mirror.seen_from_outside

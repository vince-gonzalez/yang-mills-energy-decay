import YMGap.Definitions
import YMGap.Laplace
import YMGap.LimitIdentity
import YMGap.StressGap
import YMGap.FromStress
import YMGap.TwoPoint

/-!
# The mass gap of OpenAI's theory from one two-point function

All definitions here are those of OpenAI-YM-20261104. If the stress-stress two-point functions of the
selected vacuum decay exponentially in Euclidean time, the whole theory has a mass gap.
-/

noncomputable section
open OpenAI YangMills
open MeasureTheory Filter Set Function
open scoped Topology ContDiff

namespace YMGap
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

lemma translations_fix (P : Reconstruction.Phases T) (x : Spacetime) (v : T.labels.carrier) :
    T.theory.poincare.onLabels (T.theory.poincare.pureTranslation x) v = v := by
  have h : ∀ p : (Σ H : HilbertSpace, WightmanTheory H T.labels), p = ⟨T.H, T.theory⟩ →
      (∀ x v, p.2.poincare.onLabels (p.2.poincare.pureTranslation x) v = v) →
      T.theory.poincare.onLabels (T.theory.poincare.pureTranslation x) v = v := by
    rintro _ rfl h; exact h x v
  exact h _ P.selectedTheory (P.source T.selected).translations

lemma growth (P : Reconstruction.Phases T) (n : ℕ) (v : Fin n → T.Tag) :
    ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K := by
  obtain ⟨m, K, hK, h⟩ := (P.source T.selected).sliceGrowth n (fun i => T.toLabel (v i).1 (v i).2)
  refine ⟨K, m, fun z δ hδ hz X => ?_⟩
  have h1 := h (fun i => (z i).im) δ hδ hz (YMGap.Laplace.pt n (fun i => (z i).re, X))
  have e1 : Hierarchy.complexShift 1 (fun i => (z i).im) (YMGap.Laplace.pt n (fun i => (z i).re, X)) = z := by
    funext i
    simp only [Hierarchy.complexShift, one_mul]
    rw [YMGap.Laplace.pt_time]
    exact Complex.re_add_im (z i)
  have e2 : Hierarchy.spatialPoints (YMGap.Laplace.pt n (fun i => (z i).re, X)) = X := by
    funext i
    exact YMGap.Laplace.pt_space _ i
  rw [e1, e2, P.selectedTube n v z (fun i j hij => by have := hz i j hij; have := hδ.1; simp only; linarith) X] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hδ.1.le) ?_ m) hK)
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [norm_nonneg z, norm_nonneg X]) hδ.1.le

lemma window_flat {n : ℕ} {x : Points (n + 1)} {χ : Spacetime → ℝ} (h : TranslationWindow x χ) :
    YMGap.LimitIdentity.Flat x χ (Fin.cons 1 fun _ => 0) := by
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using h.2.2.1
  · simp only [Fin.cons_succ]
    exact notMem_tsupport_iff_eventuallyEq.1 (h.2.2.2 i)

lemma smooth_slot (hU : T.Reconstructed) (s : Axis → Axis → T.Field 4)
    {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)}
    (hx : x ∈ WilsonFamily.separated (n + 1)) (a b : Axis) :
    ContDiffOn ℝ ∞ (stressCorrelation T (some T.selected) s f x a b) (YMGap.LimitIdentity.away x) := by
  refine (hU.smooth (some T.selected) (Fin.cons ⟨4, s a b⟩ f)).comp
    (ContDiff.contDiffOn ?_) fun y hy => YMGap.LimitIdentity.cons_separated hx hy
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1 + 1) => Spacetime).symm.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]
    exact contDiff_id
  · simpa using contDiff_const

lemma ward (hU : T.Reconstructed) (W : T.StressWardLaws) (n : ℕ) (f : Fin (n + 1) → T.Tag)
    (x : Points (n + 1)) (hx : x ∈ WilsonFamily.separated (n + 1)) (χ : Spacetime → ℝ)
    (hχ : TranslationWindow x χ) (b : Axis) :
    (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) T.stress f x a b y) ∧
    -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) T.stress f x a b y) =
      fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)) := by
  refine ⟨fun a => YMGap.LimitIdentity.flat_integrable (window_flat hχ)
    (S := fun a => stressCorrelation T (some T.selected) T.stress f x a b)
    (fun a => smooth_slot T hU T.stress f hx a b) a, ?_⟩
  obtain ⟨v, q, rfl⟩ : ∃ (v : T.Tag) (q : Fin n → T.Tag), f = Fin.cons v q :=
    ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
  exact W.translation (some T.selected) x hx v.2 q χ hχ b

/-- The adjoint of a component of the stress tensor is a multiple of it. -/
lemma adjoint_stress (P : Reconstruction.Phases T) (a b : Axis) :
    ∃ r : ℂ, T.toLabel 4 (r • T.stress a b) = T.theory.adjointLabel (T.toLabel 4 (T.stress a b)) := by
  have h := (P.source T.selected).stressAdjoint a b
  rw [(P.source T.selected).commonAdjoint] at h
  simp only [Reconstruction.minkowskiStress, map_smul, LinearMap.map_smulₛₗ] at h
  set c : ℂ := -Reconstruction.wickAxis a * Reconstruction.wickAxis b with hc
  have hw : ∀ i, Reconstruction.wickAxis i ≠ 0 := fun i => by
    unfold Reconstruction.wickAxis; split_ifs <;> simp
  have hc0 : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).2 (mul_ne_zero (neg_ne_zero.2 (hw a)) (hw b))
  refine ⟨((starRingEnd ℂ) c)⁻¹ * c, ?_⟩
  rw [map_smul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- **Exponential decay of the stress-stress functions gives the mass gap of OpenAI's theory.** -/
theorem mass_gap_of_stress_decay (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws)
    (P : Reconstruction.Phases T)
    (hdec : ∃ κ : ℝ, 0 < κ ∧ ∀ a b : Axis, ∃ (m : ℂ) (A : ℝ) (K : ℕ), ∀ x : Points 2,
      time (x 0) = 0 → 1 ≤ time (x 1) →
        ‖T.correlation (some T.selected) ![⟨4, T.stress a b⟩, ⟨4, T.stress a b⟩] x - m‖ ≤
          A * (1 + ‖x‖) ^ K * Real.exp (-(κ * time (x 1)))) :
    ∃ gap : ℝ, 0 < gap ∧
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0 := by
  obtain ⟨κ, hκ, hd⟩ := hdec
  have hs := YMGap.TwoPoint.stress_gap T hU (growth T P) (s := T.stress)
    (fun t a b => translations_fix T P _ _) ⟨κ, hκ, fun a b => by
      obtain ⟨r, hr⟩ := adjoint_stress T P a b
      obtain ⟨m, A, K, h⟩ := hd a b
      refine ⟨⟨4, r • T.stress a b⟩, hr, r * m, ‖r‖ * A, K, fun x h0 h1 => ?_⟩
      have hx : x ∈ WilsonFamily.separated 2 := by
        change Function.Injective x.ofLp
        have hne : x 0 ≠ x 1 := fun he => by rw [← he, h0] at h1; norm_num at h1
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm hne
        · rfl
      obtain ⟨L, hLin⟩ := hL.linearInsertion (some T.selected) x hx ![⟨4, T.stress a b⟩]
      have e : T.correlation (some T.selected) ![⟨4, r • T.stress a b⟩, ⟨4, T.stress a b⟩] x =
          r * T.correlation (some T.selected) ![⟨4, T.stress a b⟩, ⟨4, T.stress a b⟩] x := by
        have e1 := hLin (r • T.stress a b)
        have e2 := hLin (T.stress a b)
        rw [map_smul, e2, smul_eq_mul] at e1
        exact e1.symm
      rw [e, ← mul_sub, norm_mul]
      calc ‖r‖ * _ ≤ ‖r‖ * (A * (1 + ‖x‖) ^ K * Real.exp (-(κ * time (x 1)))) :=
            mul_le_mul_of_nonneg_left (h x h0 h1) (norm_nonneg r)
        _ = _ := by ring⟩
  obtain ⟨k, hk⟩ := YMGap.StressGap.dim_gap T hU (growth T P) (s0 := T.stress) (e := T.unitAtFour)
    hL.unitOperator (fun n f x hx χ hχ b => ward T hU W n f x hx χ hχ b) hs
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

end YMGap
end

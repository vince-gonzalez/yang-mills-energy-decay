import YMGap.Definitions
import YMGap.MeanZero
import YMGap.WardDecay
import YMGap.Window
import YMGap.Conservation
import YMGap.LimitIdentity
import YMGap.FullGap
import YMGap.StressGap

open OpenAI YangMills
open MeasureTheory Set Filter Metric SchwartzMap ContDiff
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace YMGap.StressGap

open YMGap.WardDecay (gap_mono)

section Charge2

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The translation charge of a mean-zero stress tensor with a gap. -/
theorem charge (hU : T.Reconstructed) (hG : YMGap.Conservation.Growth T) {e : T.Field 4}
    (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id)
    {s : Axis → Axis → T.Field 4}
    (hm : ∀ a b f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (T.toLabel 4 (s a b)) f T.theory.fields.vacuum).1 = 0)
    (hw : YMGap.Conservation.EuclidWard T s)
    (hgap : ∀ a : Axis, ∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel 4 (s a 0)) f T.theory.fields.vacuum).1 = 0) :
    YMGap.WardDecay.WardCharge T.theory (T.toLabel 4 (-s 3 0)) := by
  have hT := hU.wightman
  have had : ∀ a : Axis, ∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.theory.adjointLabel (T.toLabel 4 (s a 0))) f T.theory.fields.vacuum).1 = 0 :=
    fun a => YMGap.MeanZero.adj_gap T.theory hT _ (hgap a)
  have hd : YMGap.LimitIdentity.EuclidDecay T s := fun {n} f x hx => by
    choose M ρ h using fun a => YMGap.MeanZero.eucl_decay T hU hG ⟨4, s a 0⟩ (hm a 0) (had _) f x hx
    refine ⟨∑ a, |M a|, ∑ a, |ρ a|, fun a y hy => ?_⟩
    have h1 : |M a| ≤ ∑ a, |M a| := Finset.single_le_sum (f := fun a => |M a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 : |ρ a| ≤ ∑ a, |ρ a| := Finset.single_le_sum (f := fun a => |ρ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    exact (h a y ((le_abs_self _).trans (h2.trans hy))).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (by positivity))
  have hS : YMGap.LimitIdentity.StressDecay T s := fun n v p =>
    YMGap.MeanZero.cont_decay T hU hG ⟨4, s 3 0⟩ (hm 3 0) (had _) n v p
  let J : Axis → T.labels.carrier := fun a => T.toLabel 4 (YMGap.Conservation.cur T s a)
  have hJ : YMGap.Window.Conserved T.theory J := by
    intro u w p k huw hp hk
    have e1 : ∀ a, k a = LineDeriv.lineDerivOp (EuclideanSpace.single a 1 : Spacetime) p := fun a => by
      ext x
      rw [hk]
      exact (SchwartzMap.lineDerivOp_apply_eq_fderiv _ p x).symm
    simp only [e1]
    exact YMGap.Conservation.word_conserved (order := id) T ⟨hU⟩ ⟨e, he⟩ hw (YMGap.Conservation.growth_dom T hG) u w huw p hp
  intro u w h g χ hu hw' hh hg1 hg2 hc1 hc2 hi hone
  have huw : YMGap.Window.Cs (u ++ w) := fun a ha => (List.mem_append.1 ha).elim (hu a) (hw' a)
  obtain ⟨h₀, g₀, χ₀, d, hA, ht, hd'⟩ := YMGap.LimitIdentity.ward_limit (order := id) T ⟨hU⟩ hw hd hG hS u w huw
  have e1 : ∀ n, YMGap.Window.comm T.theory u w (J 3) (h₀ n) = YMGap.Window.comm T.theory u w (J 3) h := fun n =>
    YMGap.Window.window_indep T.theory hT hJ huw (hA n).2 ⟨hg1, hg2, hc1, hc2, hi, hone⟩ (hA n).1 hh
  have ht' : Tendsto (fun n => YMGap.Window.comm T.theory u w (J 3) (h₀ n)) atTop (𝓝 d) := ht
  exact hd'.congr_deriv (tendsto_nhds_unique ht' ((tendsto_congr e1).2 tendsto_const_nhds))

/-- **A gap for the stress tensor gives a gap on the whole Hilbert space.** -/
theorem dim_gap (hU : T.Reconstructed) (hG : YMGap.Conservation.Growth T) {s0 : Axis → Axis → T.Field 4} {e : T.Field 4}
    (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id)
    (hw0 : ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s0 f x a b y) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s0 f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)))
    (hgap : ∃ k : ℕ, ∀ (a b : Axis) (f : YangMills.TestFunction),
      T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)}
        (T.theory.fields.field (T.toLabel 4 (s0 a b)) f T.theory.fields.vacuum).1 = 0) :
    ∃ k : ℕ, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 := by
  have hT := hU.wightman
  obtain ⟨s, m, hsm, hm, hw⟩ := mean_zero hU hG he hw0 hgap
  obtain ⟨k0, hk0'⟩ := hgap
  -- the unit makes only multiples of the vacuum, so the gap is kept
  have hvac : T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k0 : ℝ) + 1)} T.theory.fields.vacuum.1 = 0 :=
    by
      have ht : Measurable (time : Spacetime → ℝ) := by unfold time; fun_prop
      have hS : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < 1 / ((k0 : ℝ) + 1)} :=
        (measurableSet_lt measurable_const ht).inter (measurableSet_lt ht measurable_const)
      have hS0 : (0 : Spacetime) ∈ {p : Spacetime | 0 < time p ∧ time p < 1 / ((k0 : ℝ) + 1)}ᶜ := fun h => by
        have h1 : (0 : ℝ) < time 0 := h.1
        simp [time] at h1
      have h1 := YMGap.MeanZero.projection_vac T.theory hT hS.compl hS0
      have h2 := DFunLike.congr_fun (T.theory.energyMomentum.intersection hS hS.compl) T.theory.fields.vacuum.1
      rw [ContinuousLinearMap.comp_apply, h1, inter_compl_self, T.theory.energyMomentum.empty] at h2
      exact h2
  have hk0 : ∀ a b f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k0 : ℝ) + 1)}
      (T.theory.fields.field (T.toLabel 4 (s a b)) f T.theory.fields.vacuum).1 = 0 := fun a b f => by
    have e1 : (T.theory.fields.field (T.toLabel 4 (s a b)) f T.theory.fields.vacuum).1 =
        (T.theory.fields.field (T.toLabel 4 (s0 a b)) f T.theory.fields.vacuum).1 - (m a b * ∫ x, f x) • T.theory.fields.vacuum.1 := by
      rw [hsm, map_sub, map_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, he, mul_smul]
      rfl
    rw [e1, map_sub, map_smul, hk0', hvac, smul_zero, sub_zero]
  have hneg : ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k0 : ℝ) + 1)}
      (T.theory.fields.field (T.toLabel 4 (-s 3 0)) f T.theory.fields.vacuum).1 = 0 := fun f => by
    have e1 : (T.theory.fields.field (T.toLabel 4 (-s 3 0)) f T.theory.fields.vacuum).1 =
        -(T.theory.fields.field (T.toLabel 4 (s 3 0)) f T.theory.fields.vacuum).1 := by
      rw [map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply]; rfl
    rw [e1, map_neg, hk0, neg_zero]
  obtain ⟨k1, hk1⟩ := YMGap.MeanZero.adj_gap T.theory hT (T.toLabel 4 (-s 3 0)) ⟨k0, hneg⟩
  have hc := charge T hU hG he hm (fun n f x hx χ hχ => hw n f x hx χ hχ 0) fun a => ⟨k0, hk0 a 0⟩
  let b := min (1 / ((k0 : ℝ) + 1)) (1 / ((k1 : ℝ) + 1))
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < b / 32 / 4 by positivity)
  exact ⟨k, YMGap.FullGap.full_gap T.theory hT (fun d => LinearMap.range (T.toLabel d)) (fun d => inferInstance)
    (fun l => by obtain ⟨a, ha⟩ := hU.covers l; exact ⟨a.1, a.2, ha⟩) hc hb
    (fun f => gap_mono _ (min_le_left _ _) (hneg f))
    (fun f => gap_mono _ (min_le_right _ _) (hk1 f)) hk⟩

end Charge2

end YMGap.StressGap

end

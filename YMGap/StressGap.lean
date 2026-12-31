import YMGap.Definitions
import YMGap.Support
import YMGap.MeanZero

open OpenAI YangMills
open MeasureTheory Set Filter Metric SchwartzMap ContDiff
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace YMGap.StressGap

open YMGap.MeanZero

section Const2

open scoped ContDiff

open YMGap.Support

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- One-point functions have no derivative. -/
lemma mean_deriv (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v))
    {s : Axis → Axis → T.Field 4} {e : T.Field 4} (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id)
    (hw : ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)))
    (hgap : ∃ k : ℕ, ∀ (a b : Axis) f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel 4 (s a b)) f T.theory.fields.vacuum).1 = 0) (c : T.Tag) (x : Points 1) (b : Axis) :
    fderiv ℝ (T.correlation (some T.selected) fun _ : Fin 1 => c) x (PiLp.single 2 0 (EuclideanSpace.single b 1)) = 0 := by
  obtain ⟨kg, hkg⟩ := hgap
  choose M ρ hM using fun a => two_decay hU hgr ⟨4, s a b⟩ c ⟨kg, hkg a b⟩ x
  obtain ⟨K, hK⟩ := exists_nat_ge (∑ a, |ρ a| + ‖x 0‖ + 1)
  have hs0 : 0 ≤ ∑ a, |ρ a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKρ : ∀ a, ρ a ⊔ (‖x 0‖ + 1) ≤ K := fun a => by
    have h1 : |ρ a| ≤ ∑ a, |ρ a| := Finset.single_le_sum (f := fun a => |ρ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    exact max_le (by linarith [le_abs_self (ρ a), norm_nonneg (x 0)]) (by linarith)
  have hx0 : ∀ k, K ≤ k → ‖x 0‖ < (k : ℝ) + 1 := fun k hk => by
    have h1 : (K : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have key := fun k (hk : K ≤ k) => flux_eq hU hgr he hw c x b (big_window x (hx0 k hk))
  have hl := (tendsto_finsetSum Finset.univ fun a _ => flux_zero a (ρ := ρ a ⊔ (‖x 0‖ + 1)) (M := M a) (fun y hy => by
    have hne : y ≠ x 0 := fun h => by
      have := (le_max_right (ρ a) (‖x 0‖ + 1)).trans hy
      rw [h] at this; linarith
    have h1 : stressCorrelation T (some T.selected) s (fun _ : Fin 1 => ⟨4, e⟩) x a b y = cone T ⟨4, s a b⟩ y :=
      with_unit hU hgr he _ x hne
    rw [h1]
    exact hM a y ((le_max_left _ _).trans hy)) (hKρ a) fun k hk => (key k hk).1 a).neg
  rw [Finset.sum_const_zero, neg_zero] at hl
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => ((key (k + K) (Nat.le_add_left _ _)).2).symm) hl

/-- **Every vacuum mean is constant.** -/
theorem means_const (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v))
    {s : Axis → Axis → T.Field 4} {e : T.Field 4} (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id)
    (hw : ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)))
    (hgap : ∃ k : ℕ, ∀ (a b : Axis) f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel 4 (s a b)) f T.theory.fields.vacuum).1 = 0) (c : T.Tag) (y y' : Spacetime) :
    cone T c y = cone T c y' := by
  let F : Points 1 → ℂ := T.correlation (some T.selected) fun _ : Fin 1 => c
  have hF : Differentiable ℝ F := by
    rw [← differentiableOn_univ]
    exact ((hU.smooth (some T.selected) _).mono fun x _ => sep1 x).differentiableOn (by simp)
  have hd0 : ∀ x, fderiv ℝ F x = 0 := fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ b, (v 0) b • (PiLp.single 2 0 (EuclideanSpace.single b (1 : ℝ)) : Points 1) := by
      ext i j
      rw [Subsingleton.elim i 0]
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [map_smul, mean_deriv hU hgr he hw hgap, smul_zero]
  exact is_const_of_fderiv_eq_zero hF hd0 (WithLp.toLp 2 fun _ => y) (WithLp.toLp 2 fun _ => y')

/-- **The stress tensor can be chosen with mean zero.** -/
theorem mean_zero (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v))
    {s : Axis → Axis → T.Field 4} {e : T.Field 4}
    (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id)
    (hw : ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)))
    (hgap : ∃ k : ℕ, ∀ (a b : Axis) f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel 4 (s a b)) f T.theory.fields.vacuum).1 = 0) :
    ∃ (s' : Axis → Axis → T.Field 4) (m : Axis → Axis → ℂ), (∀ a b, s' a b = s a b - m a b • e) ∧
      (∀ a b f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (T.toLabel 4 (s' a b)) f T.theory.fields.vacuum).1 = 0) ∧
      ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s' f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)) := by
  let m : Axis → Axis → ℂ := fun a b => cone T ⟨4, s a b⟩ 0
  refine ⟨fun a b => s a b - m a b • e, m, fun _ _ => rfl, fun a b f => mean_of_cone hU hgr (a := ⟨4, s a b - m a b • e⟩) (fun y => ?_) f, fun n f x hx χ hχ b => ?_⟩
  · obtain ⟨G, hG⟩ := exT hU
    have hc : ∀ a : T.Tag, cone T a y = Cr T (Fin.cons (α := fun _ => T.Tag) a (Fin.elim0 : Fin 0 → T.Tag)) (fun _ => time y, fun _ => spatial y) := fun a => by
      rw [cone_cr]
      congr 1
      funext i; rw [Subsingleton.elim i 0]; rfl
    rw [hc, cr_lin hU hgr hG (a1 := ⟨4, s a b⟩) (a2 := ⟨4, e⟩) (c := -m a b) (by
      change T.toLabel 4 (s a b - m a b • e) = T.toLabel 4 (s a b) + (-m a b) • T.toLabel 4 e
      rw [map_sub, map_smul, neg_smul, sub_eq_add_neg]) _ (sp_one _), ← hc, ← hc, unit_one hU hgr he,
      means_const hU hgr he hw hgap ⟨4, s a b⟩ y 0]
    simp only [m]; ring
  · obtain ⟨h1, h2⟩ := hw n f x hx χ hχ b
    rw [← h2]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨h3, h4⟩ := window_int hχ a
    have h5 : ∀ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) (fun a b => s a b - m a b • e) f x a b y =
        ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y -
          ((Maxwell.partialD a χ y : ℝ) : ℂ) * (m a b * T.correlation (some T.selected) f x) := fun y => by
      by_cases hy : ∃ i, y = x i
      · rw [window_off hχ a hy, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul, sub_zero]
      · rw [← mul_sub]
        exact congrArg _ (corr_sub hU hgr he (s a b) (m a b) f hx fun i h => hy ⟨i, h⟩)
    simp only [h5]
    rw [integral_sub (h1 a) (h3.mul_const _), integral_mul_const, h4, zero_mul, sub_zero]

end Const2

end YMGap.StressGap

end

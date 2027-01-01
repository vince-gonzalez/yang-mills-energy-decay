import YMGap.Patch

/-! # The patch criterion for a positive density on a finite lattice

On each finite lattice the variance is at most some constant times the sum of the local variances, with no control of the constant. The patch criterion
turns this into a bound that depends only on the patches. -/

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxDecay
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Crude
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {β : Type*} [Fintype β] [DecidableEq β] (B D : β → Set ι)
  (u t : β → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ (b : β) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))

/-- The mean. -/
def mean : C(ι → X, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ U, f U ∂μ
  map_add' f g := integral_add (int_cont μ f.continuous) (int_cont μ g.continuous)
  map_smul' c _ := integral_const_mul c _

/-- The function minus its mean. -/
def N : C(ι → X, ℂ) →ₗ[ℂ] Lp ℂ 2 μ := J μ - (LinearMap.toSpanSingleton ℂ _ (J μ 1)).comp (mean μ)

lemma N_apply (f : C(ι → X, ℂ)) : N μ f = J μ f - mean μ f • J μ 1 := rfl

lemma N_eq (f : C(ι → X, ℂ)) : N μ f = J μ (f - mean μ f • 1) := by rw [N_apply, map_sub, map_smul]

lemma N_norm (f : C(ι → X, ℂ)) : ‖N μ f‖ ^ 2 = ∫ U, ‖f U - ∫ V, f V ∂μ‖ ^ 2 ∂μ := by
  rw [N_eq, J_norm]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change ‖f U - mean μ f * 1‖ ^ 2 = _
  rw [mul_one]; rfl

/-- The mean is the best constant. -/
lemma N_le (f : C(ι → X, ℂ)) (c : ℂ) : ‖N μ f‖ ≤ ‖J μ (f - c • 1)‖ := by
  have h1 : ⟪J μ 1, N μ f⟫_ℂ = 0 := by
    rw [N_eq, J_inner]
    have : ∀ U, ((f - mean μ f • 1) * star (1 : C(ι → X, ℂ))) U = f U - mean μ f := fun U => by
      change (f U - mean μ f * 1) * star (1 : ℂ) = _
      rw [star_one, mul_one, mul_one]
    simp_rw [this]
    rw [integral_sub (int_cont μ f.continuous) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have h2 : J μ (f - c • 1) = N μ f + (mean μ f - c) • J μ 1 := by
    rw [N_apply, map_sub, map_smul, sub_smul]; abel
  have h3 : ⟪N μ f, (mean μ f - c) • J μ 1⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, h1, map_zero, mul_zero]
  have h4 := norm_add_sq (𝕜 := ℂ) (N μ f) ((mean μ f - c) • J μ 1)
  rw [h3, map_zero, mul_zero, add_zero, ← h2] at h4
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖(mean μ f - c) • J μ 1‖]) (norm_nonneg _)

include ht hμ in
/-- The average over a box is the best function of the outside. -/
lemma best (b : β) (f h : C(ι → X, ℂ)) (hh : Dep (B b)ᶜ h) : ‖J μ (f - E m B u hu b f)‖ ≤ ‖J μ (f - h)‖ := by
  have e : f - E m B u hu b f = (f - h) - E m B u hu b (f - h) := by
    rw [map_sub, show E m B u hu b h = h from avg_off m (B b) (u b) (hu b) hh]; abel
  rw [e]
  exact contr' (J μ) (E m B u hu) (symm m B u t hu ht μ hμ) (fun b f => avg_idem m (B b) (u b) (hu b) f) b (f - h)

section Product
/-- The averages for the product measure. -/
abbrev P (b : β) : C(ι → X, ℂ) →ₗ[ℂ] C(ι → X, ℂ) := E m B (fun _ => 1) (fun _ _ => one_pos) b

lemma one_dep (S : Set ι) : Dep S (1 : C(ι → X, ℝ)) := fun _ _ _ => rfl

lemma pi_one (_ : β) (F : C(ι → X, ℂ)) : ∫ U, F U ∂(Measure.pi fun _ : ι => m) =
    ∫ U, F U * ((((1 : C(ι → X, ℝ)) U * (1 : C(ι → X, ℝ)) U : ℝ)) : ℂ) ∂(Measure.pi fun _ : ι => m) := by simp

/-- Averaging over all boxes one after the other. -/
def all (l : List β) (f : C(ι → X, ℂ)) : C(ι → X, ℂ) := l.foldr (fun b g => P m B b g) f

lemma all_dep (l : List β) (f : C(ι → X, ℂ)) : Dep {e | ∀ b ∈ l, e ∉ B b} (all m B l f) := by
  induction l with
  | nil => exact fun U V h => by rw [show U = V from funext fun e => h e (by simp)]
  | cons b l ih =>
    refine (avg_dep m (B b) 1 (fun _ => one_pos) ih (one_dep ∅)).mono fun e he => ?_
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact he.2
    · rcases he.1 with h | h
      · exact h c hc
      · exact h.elim

lemma all_sub (l : List β) (f : C(ι → X, ℂ)) :
    ‖J (Measure.pi fun _ : ι => m) (f - all m B l f)‖ ≤ (l.map fun b => ‖J (Measure.pi fun _ : ι => m) (f - P m B b f)‖).sum := by
  induction l with
  | nil => simp [all]
  | cons b l ih =>
    have e : f - all m B (b :: l) f = (f - P m B b f) + P m B b (f - all m B l f) := by
      rw [map_sub, show all m B (b :: l) f = P m B b (all m B l f) from rfl]; abel
    rw [e, map_add, List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add_right ((contr (J _) (P m B)
      (symm m B (fun _ => 1) (fun _ => 1) (fun _ _ => one_pos) (fun _ => one_dep _) _ (pi_one m)) (fun b f => avg_idem m (B b) _ _ f) b _).trans ih) _)

end Product

variable (w : C(ι → X, ℝ)) (hw : ∀ U, 0 < w U) (hμw : ∀ F : C(ι → X, ℂ), ∫ U, F U ∂μ = ∫ U, F U * (w U : ℂ) ∂(Measure.pi fun _ : ι => m))

include hμw in
lemma sq_w (f : C(ι → X, ℂ)) : ‖J μ f‖ ^ 2 = ∫ U, ‖f U‖ ^ 2 * w U ∂(Measure.pi fun _ : ι => m) := by
  rw [J_norm]
  have h := hμw ⟨fun U => ((‖f U‖ ^ 2 : ℝ) : ℂ), by fun_prop⟩
  simp only [ContinuousMap.coe_mk, ← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

include hw hμw ht hμ in
/-- **The crude inequality.** On each finite lattice some constant works. -/
theorem crude (hB : ∀ e, ∃ b, e ∈ B b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖N μ f‖ ^ 2 ≤ C * ∑ b, ‖J μ (f - E m B u hu b f)‖ ^ 2 := by
  let π := Measure.pi fun _ : ι => m
  have : Nonempty (ι → X) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨U0, -, h0⟩ := isCompact_univ.exists_isMinOn univ_nonempty w.continuous.continuousOn
  replace h0 : ∀ U, w U0 ≤ w U := fun U => h0 (mem_univ U)
  obtain ⟨U1, -, h1⟩ := isCompact_univ.exists_isMaxOn univ_nonempty w.continuous.continuousOn
  replace h1 : ∀ U, w U ≤ w U1 := fun U => h1 (mem_univ U)
  have a0 := hw U0
  have a1 := hw U1
  have lo : ∀ f, w U0 * ‖J π f‖ ^ 2 ≤ ‖J μ f‖ ^ 2 := fun f => by
    rw [sq_w m μ w hμw, J_norm, ← integral_const_mul]
    refine integral_mono (int_cont _ (by fun_prop)) (int_cont _ (by fun_prop)) fun U => ?_
    change w U0 * ‖f U‖ ^ 2 ≤ ‖f U‖ ^ 2 * w U
    nlinarith [mul_le_mul_of_nonneg_left (h0 U) (sq_nonneg ‖f U‖)]
  have hi : ∀ f, ‖J μ f‖ ^ 2 ≤ w U1 * ‖J π f‖ ^ 2 := fun f => by
    rw [sq_w m μ w hμw, J_norm, ← integral_const_mul]
    refine integral_mono (int_cont _ (by fun_prop)) (int_cont _ (by fun_prop)) fun U => ?_
    change ‖f U‖ ^ 2 * w U ≤ w U1 * ‖f U‖ ^ 2
    nlinarith [mul_le_mul_of_nonneg_left (h1 U) (sq_nonneg ‖f U‖)]
  let k : ℝ := Fintype.card β
  refine ⟨w U1 * (k * (w U0)⁻¹), by positivity, fun f => ?_⟩
  let l := (Finset.univ : Finset β).toList
  let r := all m B l f
  have hr : ∀ U, r U = r U0 := fun U => all_dep m B l f U U0 fun e he => by
    obtain ⟨b, hb⟩ := hB e
    exact (he b (by simp [l]) hb).elim
  have er : r = r U0 • (1 : C(ι → X, ℂ)) := by
    ext U; rw [hr U]; change _ = r U0 * 1; rw [mul_one]
  have s1 : ‖J π (f - r)‖ ≤ ∑ b, ‖J π (f - P m B b f)‖ := by
    have := all_sub m B l f
    rwa [Finset.sum_map_toList] at this
  have s2 : ‖J π (f - r)‖ ^ 2 ≤ k * ∑ b, ‖J π (f - P m B b f)‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) s1 2).trans ?_
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β)) (f := fun b => ‖J π (f - P m B b f)‖)
    rwa [Finset.card_univ] at this
  have s3 : ∀ b, ‖J π (f - P m B b f)‖ ^ 2 ≤ (w U0)⁻¹ * ‖J μ (f - E m B u hu b f)‖ ^ 2 := fun b => by
    have h := best m B (fun _ => 1) (fun _ => 1) (fun _ _ => one_pos) (fun _ => one_dep _) π (pi_one m) b f _ (Eoff m B u hu b f)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ a0, mul_comm]
    exact lo _
  calc ‖N μ f‖ ^ 2 ≤ ‖J μ (f - r)‖ ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [er]; exact N_le μ f _
    _ ≤ w U1 * ‖J π (f - r)‖ ^ 2 := hi _
    _ ≤ w U1 * (k * ∑ b, (w U0)⁻¹ * ‖J μ (f - E m B u hu b f)‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (s2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => s3 b) ?_)) a1.le
        positivity
    _ = _ := by rw [← Finset.mul_sum]; ring

include huD ht hμ in
/-- Local fluctuations over boxes that do not feel each other have a nonnegative product. -/
lemma far_nonneg (a b : β) (hab : ¬ R B D a b) (f : C(ι → X, ℂ)) :
    0 ≤ (⟪J μ (f - E m B u hu a f), J μ (f - E m B u hu b f)⟫_ℂ).re := by
  have hs := symm m B u t hu ht μ hμ
  have hi : ∀ b f, E m B u hu b (E m B u hu b f) = E m B u hu b f := fun b f => avg_idem m (B b) (u b) (hu b) f
  set g := f - E m B u hu b f with hg
  set h := f - E m B u hu a f with hh
  have e1 : J μ (g - E m B u hu a g) = J μ (h - E m B u hu b h) := by
    have := comm m B D u t hu huD ht μ hμ a b hab f
    simp only [hg, hh, map_sub]
    rw [this]; abel
  have e2 : ⟪J μ h, J μ g⟫_ℂ = ⟪J μ (h - E m B u hu b h), J μ g⟫_ℂ := Patch.inn (J μ) (E m B u hu) hs hi b h f
  have e3 : ⟪J μ g, J μ (g - E m B u hu a g)⟫_ℂ = ⟪J μ (g - E m B u hu a g), J μ (g - E m B u hu a g)⟫_ℂ :=
    Patch.inn (J μ) (E m B u hu) hs hi a g g
  rw [e2, ← e1, ← inner_conj_symm, e3, Complex.conj_re, Patch.self_re]
  positivity

include huD ht hμ hw hμw in
open Classical in
/-- **The patch criterion.** If the patches pass on average, with a margin over the loss at their boundaries, the variance is at most a constant times
the sum of the local variances. The constant does not depend on the size of the lattice. -/
theorem patch_variance (hB : ∀ e, ∃ b, e ∈ B b) {σ : Type*} [Fintype σ] (A : σ → Finset β) {a : ℕ} (ha0 : 0 < a) (ha : ∀ b, Patch.both A b b = a)
    {d ε : ℝ}
    (hd : ∀ b, ∑ v ∈ Finset.univ.filter (fun v => b ≠ v ∧ R B D b v), ((a : ℝ) - Patch.both A b v) ≤ d) (hgap : d < ε * a)
    (hp : ∀ f : C(ι → X, ℂ), ε * ∑ s, ∑ b ∈ A s, ‖J μ (f - E m B u hu b f)‖ ^ 2 ≤ ∑ s, ‖∑ b ∈ A s, J μ (f - E m B u hu b f)‖ ^ 2)
    (f : C(ι → X, ℂ)) (F' : β → C(ι → X, ℂ)) (hF' : ∀ b, Dep (B b)ᶜ (F' b)) :
    ∫ U, ‖f U - ∫ V, f V ∂μ‖ ^ 2 ∂μ ≤ 2 / min (ε - d / a) 1 * ∑ b, ∫ U, ‖f U - F' b U‖ ^ 2 ∂μ := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha0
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
      have h := Patch.knabe (fun b => J μ (f - E m B u hu b f)) (R B D) (fun b v _ h => far_nonneg m B D u t hu huD ht μ hμ b v h f) A ha hd
        (R_symm B D) (hp f)
      have e : ε - d / a = (ε * a - d) / a := by field_simp
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun b _ => sq_nonneg _)).trans ?_
      rw [e, div_mul_eq_mul_div, div_le_iff₀ a0, mul_comm (‖_‖ ^ 2)]
      exact h) hc f
  rw [N_norm] at key
  refine key.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by positivity))
  rw [show (∫ U, ‖f U - F' b U‖ ^ 2 ∂μ) = ‖J μ (f - F' b)‖ ^ 2 from (J_norm μ (f - F' b)).symm]
  exact pow_le_pow_left₀ (norm_nonneg _) (best m B u t hu ht μ hμ b f _ (hF' b)) 2

end YMGap.Crude
end
#print axioms YMGap.Crude.patch_variance

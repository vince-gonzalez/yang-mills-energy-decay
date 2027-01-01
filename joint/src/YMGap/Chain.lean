import YMGap.Overlap

/-! # A chain of overlapping boxes

Boxes on a circle. Neighbours overlap, and the overlap forgets; all other pairs do not feel each other. Then the variance inequality holds with the constant 4. -/

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxDecay YMGap.Crude YMGap.Overlap
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Chain

section Vec
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two averages and the average over the union, as vectors. -/
lemma vec {x a b y : H} (ha : (⟪x, a⟫_ℂ).re = ‖a‖ ^ 2) (hb : (⟪x, b⟫_ℂ).re = ‖b‖ ^ 2) (hy : (⟪x, y⟫_ℂ).re = ‖y‖ ^ 2)
    (hay : (⟪a, y⟫_ℂ).re = ‖y‖ ^ 2) (hby : (⟪b, y⟫_ℂ).re = ‖y‖ ^ 2) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (h : |(⟪a - y, b - y⟫_ℂ).re| ≤ δ / 2 * (‖a - y‖ ^ 2 + ‖b - y‖ ^ 2)) :
    -(δ / 2) * (‖x - a‖ ^ 2 + ‖x - b‖ ^ 2) ≤ (⟪x - a, x - b⟫_ℂ).re := by
  have c : ∀ u v : H, (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := fun u v => by rw [← inner_conj_symm, Complex.conj_re]
  have n : ∀ u v : H, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 := fun u v => @norm_sub_sq ℂ H _ _ _ u v
  have i : ∀ u v u' v' : H, (⟪u - v, u' - v'⟫_ℂ).re = (⟪u, u'⟫_ℂ).re - (⟪u, v'⟫_ℂ).re - (⟪v, u'⟫_ℂ).re + (⟪v, v'⟫_ℂ).re := fun u v u' v' => by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; simp only [Complex.sub_re]; ring
  have self : ∀ u : H, (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := Patch.self_re
  have e1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by rw [n, hy]; ring
  have e2 : ‖a - y‖ ^ 2 = ‖a‖ ^ 2 - ‖y‖ ^ 2 := by rw [n, hay]; ring
  have e3 : ‖b - y‖ ^ 2 = ‖b‖ ^ 2 - ‖y‖ ^ 2 := by rw [n, hby]; ring
  have e4 : ‖x - a‖ ^ 2 = ‖x‖ ^ 2 - ‖a‖ ^ 2 := by rw [n, ha]; ring
  have e5 : ‖x - b‖ ^ 2 = ‖x‖ ^ 2 - ‖b‖ ^ 2 := by rw [n, hb]; ring
  have e6 : (⟪a - y, b - y⟫_ℂ).re = (⟪a, b⟫_ℂ).re - ‖y‖ ^ 2 := by rw [i, hay, c y b, hby, self]; ring
  have e7 : (⟪x - a, x - b⟫_ℂ).re = ‖x‖ ^ 2 - ‖b‖ ^ 2 - ‖a‖ ^ 2 + (⟪a, b⟫_ℂ).re := by rw [i, self, hb, c a x, ha]
  have cs : (‖a - y‖ ^ 2 + ‖b - y‖ ^ 2) ^ 2 ≤ ‖x - y‖ ^ 2 * (‖a - y‖ ^ 2 + ‖b - y‖ ^ 2 + 2 * (⟪a - y, b - y⟫_ℂ).re) := by
    have k1 : (⟪x - y, (a - y) + (b - y)⟫_ℂ).re = ‖a - y‖ ^ 2 + ‖b - y‖ ^ 2 := by
      rw [inner_add_right, Complex.add_re, i, i, ha, hy, c y a, hay, self, hb, c y b, hby, e2, e3]; ring
    have k2 : ‖(a - y) + (b - y)‖ ^ 2 = ‖a - y‖ ^ 2 + ‖b - y‖ ^ 2 + 2 * (⟪a - y, b - y⟫_ℂ).re := by
      have := @norm_add_sq ℂ H _ _ _ (a - y) (b - y)
      rw [this]; simp only [RCLike.re_to_complex]; ring
    rw [← k2, ← k1, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) 2
  have := numbers (sq_nonneg ‖x - y‖) (by positivity) h0 h1 h cs
  rw [e7, e4, e5]
  rw [e1, e2, e3, e6] at this
  linarith

/-- **A chain.** Neighbours have almost nonnegative products, all other pairs have nonnegative products. -/
lemma chain {q : ℕ} [NeZero q] (x : ZMod q → H) {δ : ℝ} (hδ : 0 ≤ δ)
    (near : ∀ b, -(δ / 2) * (‖x b‖ ^ 2 + ‖x (b + 1)‖ ^ 2) ≤ (⟪x b, x (b + 1)⟫_ℂ).re)
    (far : ∀ b v, b ≠ v → v ≠ b + 1 → b ≠ v + 1 → 0 ≤ (⟪x b, x v⟫_ℂ).re) :
    (1 - 2 * δ) * ∑ b, ‖x b‖ ^ 2 ≤ ‖∑ b, x b‖ ^ 2 := by
  classical
  let e : ZMod q → ZMod q → ℝ := fun b v => δ / 2 * (‖x b‖ ^ 2 + ‖x v‖ ^ 2)
  have e0 : ∀ b v, 0 ≤ e b v := fun b v => by positivity
  have pt : ∀ b v, (if v = b then ‖x b‖ ^ 2 else 0) - (if v = b + 1 then e b v else 0) - (if b = v + 1 then e b v else 0) ≤ (⟪x b, x v⟫_ℂ).re := fun b v => by
    have a1 : 0 ≤ if v = b + 1 then e b v else 0 := by split_ifs; exacts [e0 _ _, le_rfl]
    have a2 : 0 ≤ if b = v + 1 then e b v else 0 := by split_ifs; exacts [e0 _ _, le_rfl]
    by_cases h0 : v = b
    · subst h0; rw [if_pos rfl, Patch.self_re]; linarith
    rw [if_neg h0]
    by_cases h1 : v = b + 1
    · have := near b
      rw [← h1] at this
      rw [if_pos h1]
      simp only [e] at *; linarith
    by_cases h2 : b = v + 1
    · have := near v
      rw [← h2, ← inner_conj_symm, Complex.conj_re] at this
      rw [if_pos h2]
      simp only [e] at *; linarith
    · have := far b v (Ne.symm h0) h1 h2
      linarith
  have sh : ∑ b, ‖x (b + 1)‖ ^ 2 = ∑ b, ‖x b‖ ^ 2 := Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) fun b => ‖x b‖ ^ 2
  have s1 : ∑ b, ∑ v, (if v = b then ‖x b‖ ^ 2 else 0) = ∑ b, ‖x b‖ ^ 2 := by simp
  have s2 : ∑ b, ∑ v, (if v = b + 1 then e b v else 0) = δ * ∑ b, ‖x b‖ ^ 2 := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sh]; ring
  have s3 : ∑ b, ∑ v, (if b = v + 1 then e b v else 0) = δ * ∑ b, ‖x b‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sh]; ring
  rw [Patch.norm_sum_sq]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun v _ => pt b v)
  simp_rw [Finset.sum_sub_distrib]
  rw [s1, s2, s3]; ring

end Vec

section Two
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {β : Type*} [Fintype β] [DecidableEq β] (B D : β → Set ι)
  (u t : β → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ (b : β) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))
  (w : C(ι → X, ℝ)) (hw : ∀ U, 0 < w U) (hμw : ∀ F : C(ι → X, ℂ), ∫ U, F U ∂μ = ∫ U, F U * ((w U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))

lemma dep_sub {S : Set ι} {p q : C(ι → X, ℂ)} (hp : Dep S p) (hq : Dep S q) : Dep S (p - q : C(ι → X, ℂ)) := fun U V h => by
  rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, hp U V h, hq U V h]

include hμw in
lemma norm_T {C : Set ι} {p : C(ι → X, ℂ)} (hp : Dep Cᶜ p) : ∫ U, ‖p U‖ ^ 2 * T m C w U ∂(Measure.pi fun _ : ι => m) = ‖J μ p‖ ^ 2 := by
  rw [sq_w m μ w hμw]
  have := int_T m C w (F := ⟨fun U => ((‖p U‖ ^ 2 : ℝ) : ℂ), by fun_prop⟩) fun U V h => by
    change ((‖p U‖ ^ 2 : ℝ) : ℂ) = ((‖p V‖ ^ 2 : ℝ) : ℂ); rw [hp U V h]
  simp only [ContinuousMap.coe_mk, ← Complex.ofReal_mul] at this
  rw [integral_complex_ofReal, integral_complex_ofReal] at this
  exact_mod_cast this.symm

include hμw in
lemma inner_T {C : Set ι} {p q : C(ι → X, ℂ)} (hp : Dep Cᶜ p) (hq : Dep Cᶜ q) :
    ∫ U, q U * conj (p U) * (T m C w U : ℂ) ∂(Measure.pi fun _ : ι => m) = ⟪J μ p, J μ q⟫_ℂ := by
  rw [J_inner, hμw]
  exact (int_T m C w (F := q * star p) fun U V h => by
    change q U * star (p U) = q V * star (p V); rw [hp U V h, hq U V h]).symm

include ht hμ hw hμw in
/-- **Two boxes.** -/
theorem pair (a b : β) {C R : Set ι} (hC : C ⊆ B a ∩ B b) (hR : R ⊆ B b) (hR' : B b \ B a ⊆ R) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (cross : ∀ U V, |T m C w U * T m C w (gl (B a ∪ B b) U V) - T m C w (gl R U V) * T m C w (gl R (gl (B a ∪ B b) U V) U)| ≤
      δ * (T m C w (gl R U V) * T m C w (gl R (gl (B a ∪ B b) U V) U))) (f : C(ι → X, ℂ)) :
    -(δ / 2) * (‖J μ (f - E m B u hu a f)‖ ^ 2 + ‖J μ (f - E m B u hu b f)‖ ^ 2) ≤ (⟪J μ (f - E m B u hu a f), J μ (f - E m B u hu b f)⟫_ℂ).re := by
  set G := B a ∪ B b with hG
  have CG : C ⊆ G := fun e he => Or.inl (hC he).1
  have hs := symm m B u t hu ht μ hμ
  have hi : ∀ b f, E m B u hu b (E m B u hu b f) = E m B u hu b f := fun b f => avg_idem m (B b) (u b) (hu b) f
  let P : C(ι → X, ℂ) →ₗ[ℂ] C(ι → X, ℂ) := avg m G w hw
  have Ps : ∀ f g, ⟪J μ (P f), J μ g⟫_ℂ = ⟪J μ f, J μ (P g)⟫_ℂ := fun f g =>
    symm m (fun _ : Unit => G) (fun _ => w) (fun _ => 1) (fun _ => hw) (fun _ _ _ _ => rfl) μ (fun _ F => by simpa using hμw F) () f g
  have Pd : ∀ f, Dep Gᶜ (P f) := fun f => avg_dep_off m G w hw f
  have Pi : ∀ f, P (P f) = P f := fun f => avg_idem m G w hw f
  have EP : ∀ c, B c ⊆ G → ∀ f, E m B u hu c (P f) = P f := fun c hc f => avg_off m (B c) (u c) (hu c) ((Pd f).mono (compl_subset_compl.2 hc))
  have Ga : B a ⊆ G := subset_union_left
  have Gb : B b ⊆ G := subset_union_right
  have cross2 : ∀ c, B c ⊆ G → ∀ f g, ⟪J μ (E m B u hu c f), J μ (P g)⟫_ℂ = ⟪J μ (P f), J μ (P g)⟫_ℂ := fun c hc f g => by
    rw [hs, EP c hc, Ps, Pi]
  have sq : ∀ c, (⟪J μ f, J μ (E m B u hu c f)⟫_ℂ).re = ‖J μ (E m B u hu c f)‖ ^ 2 := fun c => by
    rw [← Patch.self_re, hs, hi]
  set p := E m B u hu a f - P f with hp
  set q := E m B u hu b f - P f with hq
  have dp : Dep (B a)ᶜ p := dep_sub (Eoff m B u hu a f) ((Pd f).mono (compl_subset_compl.2 Ga))
  have dq : Dep (B b)ᶜ q := dep_sub (Eoff m B u hu b f) ((Pd f).mono (compl_subset_compl.2 Gb))
  have pC : Dep Cᶜ p := dp.mono (compl_subset_compl.2 fun e he => (hC he).1)
  have qC : Dep Cᶜ q := dq.mono (compl_subset_compl.2 fun e he => (hC he).2)
  have key := swap_cov m (G := G) (R := R) (hR.trans Gb) (T m C w) (T_pos m C hw) h0 cross (q := q) (p := p) (dq.mono (compl_subset_compl.2 hR))
    (dp.mono fun e he => by
      by_cases h : e ∈ B b
      · exact Or.inr (hR' ⟨h, he⟩)
      · exact Or.inl fun h2 => h2.elim he h)
  have z : ⟪J μ (P p), J μ q⟫_ℂ = 0 := by
    rw [Ps, hp, map_sub, inner_sub_left, cross2 a Ga, sub_self]
  rw [avg_T m CG hw pC, inner_T m μ w hμw pC qC, inner_T m μ w hμw ((Pd p).mono (compl_subset_compl.2 CG)) qC, norm_T m μ w hμw qC, norm_T m μ w hμw pC,
    show ⟪J μ (avg m G w hw p), J μ q⟫_ℂ = 0 from z, sub_zero] at key
  have := vec (x := J μ f) (a := J μ (E m B u hu a f)) (b := J μ (E m B u hu b f)) (y := J μ (P f)) (sq a) (sq b)
    (by rw [← Patch.self_re, Ps, Pi]) (by rw [cross2 a Ga, Patch.self_re]) (by rw [cross2 b Gb, Patch.self_re]) h0 h1
    (by
      rw [← map_sub, ← map_sub]
      refine (Complex.abs_re_le_norm _).trans (key.trans_eq ?_)
      rw [add_comm])
  rw [← map_sub, ← map_sub] at this
  exact this

end Two

section Circle
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (w : C(ι → X, ℝ)) (hw : ∀ U, 0 < w U) (hμw : ∀ F : C(ι → X, ℂ), ∫ U, F U ∂μ = ∫ U, F U * ((w U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))
  {q : ℕ} [NeZero q] (B D : ZMod q → Set ι)
  (u t : ZMod q → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (hμ : ∀ (b : ZMod q) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))

include ht huD hμ hw hμw in
/-- **The chain gives the variance inequality** with the constant 4. -/
theorem variance (hB : ∀ e, ∃ b, e ∈ B b) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 4) (hfar : ∀ b v, b ≠ v → v ≠ b + 1 → b ≠ v + 1 → ¬ R B D b v)
    (hpair : ∀ b f, -(δ / 2) * (‖J μ (f - E m B u hu b f)‖ ^ 2 + ‖J μ (f - E m B u hu (b + 1) f)‖ ^ 2) ≤
      (⟪J μ (f - E m B u hu b f), J μ (f - E m B u hu (b + 1) f)⟫_ℂ).re)
    (f : C(ι → X, ℂ)) (F' : ZMod q → C(ι → X, ℂ)) (hF' : ∀ b, Dep (B b)ᶜ (F' b)) :
    ∫ U, ‖f U - ∫ V, f V ∂μ‖ ^ 2 ∂μ ≤ 4 * ∑ b, ∫ U, ‖f U - F' b U‖ ^ 2 ∂μ := by
  classical
  have hs := BoxDecay.symm m B u t hu ht μ hμ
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
    (γ := 1 / 2) (by norm_num) (by norm_num) hC (fun f => by
      have h := chain (fun b => J μ (f - E m B u hu b f)) h0 (fun b => hpair b f)
        (fun b v h1 h2 h3 => far_nonneg m B D u t hu huD ht μ hμ b v (hfar b v h1 h2 h3) f)
      refine (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun b _ => sq_nonneg _)).trans h
      linarith) hc f
  rw [N_norm, show (2 : ℝ) / (1 / 2) = 4 by norm_num] at key
  refine key.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) (by norm_num))
  rw [show (∫ U, ‖f U - F' b U‖ ^ 2 ∂μ) = ‖J μ (f - F' b)‖ ^ 2 from (J_norm μ (f - F' b)).symm]
  exact pow_le_pow_left₀ (norm_nonneg _) (best m B u t hu ht μ hμ b f _ (hF' b)) 2

end Circle
end YMGap.Chain
end
#print axioms YMGap.Chain.pair
#print axioms YMGap.Chain.variance

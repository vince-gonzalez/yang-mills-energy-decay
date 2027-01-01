import YMGap.WeightKnabe

/-! # Two boxes with a forgetful overlap

Two boxes `A` and `B` overlap. If the weight, integrated over the overlap, is close to a product of a part on the left and a part on the right, the averages
over `A` and over `B` are almost independent. For a chain of such boxes the variance inequality follows, with the constant 4 and for every length of the chain. -/

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxDecay YMGap.Crude
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Overlap

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]

local notation "π" => (Measure.pi fun _ : ι => m)

/-- Exchange the variables of a box in a double integral. -/
lemma dbl_sw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] (b : Set ι) {F : (ι → X) × (ι → X) → E} (hF : Continuous F) :
    ∫ q, F (sw b q) ∂((π).prod π) = ∫ q, F q ∂((π).prod π) := by
  have h := sw_pres m b
  have h2 := integral_map (μ := (π).prod π) (φ := sw b) h.measurable.aemeasurable (f := F) (by rw [h.map_eq]; exact hF.aestronglyMeasurable)
  rw [h.map_eq] at h2
  exact h2.symm

lemma fst_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [CompleteSpace E] {F : (ι → X) × (ι → X) → E} (hF : Continuous F) :
    ∫ q, F q ∂((π).prod π) = ∫ U, ∫ V, F (U, V) ∂π ∂π := integral_prod _ (int_cont _ hF)

/-- Integrate the variables of a box first. -/
lemma glue_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [CompleteSpace E] (b : Set ι) {F : (ι → X) → E} (hF : Continuous F) :
    ∫ U, ∫ V, F (gl b U V) ∂π ∂π = ∫ U, F U ∂π := by
  rw [← fst_int m (F := fun q => F (gl b q.1 q.2)) (hF.comp (gl_cont b)), ← dbl_sw m b (F := fun q => F (gl b q.1 q.2)) (hF.comp (gl_cont b))]
  have : ∀ q : (ι → X) × (ι → X), F (gl b (sw b q).1 (sw b q).2) = F q.1 := fun q => by
    rw [show gl b (sw b q).1 (sw b q).2 = q.1 from gl_sw b q.1 q.2]
  simp_rw [this]
  rw [fst_int m (F := fun q => F q.1) (hF.comp continuous_fst)]
  simp

/-- A weight, integrated over a box. -/
def T (C : Set ι) (w : C(ι → X, ℝ)) : C(ι → X, ℝ) := ⟨tot m C w, tot_cont m C w⟩

/-- For functions of the other variables the integrated weight does as well. -/
lemma int_T (C : Set ι) (w : C(ι → X, ℝ)) {F : C(ι → X, ℂ)} (hF : Dep Cᶜ F) : ∫ U, F U * (w U : ℂ) ∂π = ∫ U, F U * (T m C w U : ℂ) ∂π := by
  rw [← glue_int m C (F := fun U => F U * (w U : ℂ)) (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [dep_gl hF]
  rw [integral_const_mul, integral_complex_ofReal]; rfl

lemma gl_in_gl {C G : Set ι} (h : C ⊆ G) (U V V' : ι → X) : gl G U (gl C V V') = gl C (gl G U V) V' := by
  funext e
  by_cases h1 : e ∈ C
  · rw [gl_in (h h1), gl_in h1, gl_in h1]
  · by_cases h2 : e ∈ G
    · rw [gl_in h2, gl_out h1, gl_out h1, gl_in h2]
    · rw [gl_out h2, gl_out h1, gl_out h2]

lemma int_T_in {C G : Set ι} (h : C ⊆ G) (w : C(ι → X, ℝ)) {F : C(ι → X, ℂ)} (hF : Dep Cᶜ F) (U : ι → X) :
    ∫ V, F (gl G U V) * (w (gl G U V) : ℂ) ∂π = ∫ V, F (gl G U V) * (T m C w (gl G U V) : ℂ) ∂π := by
  have c : Continuous fun V => gl G U V := (gl_cont G).comp (Continuous.prodMk continuous_const continuous_id)
  have h1 := int_T m C ⟨fun V => w (gl G U V), w.continuous.comp c⟩ (F := ⟨fun V => F (gl G U V), F.continuous.comp c⟩) (fun V V' h2 => hF _ _ fun e he => by
    by_cases hg : e ∈ G
    · rw [gl_in hg, gl_in hg]; exact h2 e he
    · rw [gl_out hg, gl_out hg])
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun V => ?_))
  simp only [T, tot, ContinuousMap.coe_mk, gl_in_gl h]

lemma T_pos (C : Set ι) {w : C(ι → X, ℝ)} (hw : ∀ U, 0 < w U) (U : ι → X) : 0 < T m C w U := tot_pos m C w hw U

lemma tot_T {C G : Set ι} (h : C ⊆ G) (w : C(ι → X, ℝ)) (U : ι → X) : tot m G (T m C w) U = tot m G w U := by
  have := int_T_in m h w (F := 1) (fun _ _ _ => rfl) U
  simp only [ContinuousMap.one_apply, one_mul] at this
  rw [integral_complex_ofReal, integral_complex_ofReal] at this
  exact_mod_cast this.symm

lemma avg_T {C G : Set ι} (h : C ⊆ G) {w : C(ι → X, ℝ)} (hw : ∀ U, 0 < w U) {F : C(ι → X, ℂ)} (hF : Dep Cᶜ F) :
    avg m G (T m C w) (T_pos m C hw) F = avg m G w hw F := by
  ext U
  rw [avg_apply, avg_apply, tot_T m h, int_T_in m h w hF]

/-- **The swap estimate.** `q` does not depend on `R`, and `p` depends, inside `G`, on `R` only. -/
theorem swap_cov {G R : Set ι} (RG : R ⊆ G) (t : C(ι → X, ℝ)) (ht : ∀ U, 0 < t U) {δ : ℝ} (hδ : 0 ≤ δ)
    (cross : ∀ U V, |t U * t (gl G U V) - t (gl R U V) * t (gl R (gl G U V) U)| ≤ δ * (t (gl R U V) * t (gl R (gl G U V) U)))
    {q p : C(ι → X, ℂ)} (hq : Dep Rᶜ q) (hp : Dep (Gᶜ ∪ R) p) :
    ‖∫ U, q U * conj (p U) * (t U : ℂ) ∂π - ∫ U, q U * conj (avg m G t ht p U) * (t U : ℂ) ∂π‖ ≤
      δ / 2 * (∫ U, ‖q U‖ ^ 2 * t U ∂π + ∫ U, ‖p U‖ ^ 2 * t U ∂π) := by
  set Λ := tot m G t with hΛ
  have Λ0 : ∀ U, 0 < Λ U := tot_pos m G t ht
  have Λc : Continuous Λ := tot_cont m G t
  have gc := gl_cont (X := X) G
  have rc := gl_cont (X := X) R
  have gs : ∀ U V : ι → X, gl G (gl R U V) (gl R V U) = gl R (gl G U V) U := fun U V => by
    funext e
    by_cases h1 : e ∈ R
    · rw [gl_in (RG h1), gl_in h1, gl_in h1]
    · by_cases h2 : e ∈ G
      · rw [gl_in h2, gl_out h1, gl_out h1, gl_in h2]
      · rw [gl_out h2, gl_out h1, gl_out h1, gl_out h2]
  have Λs : ∀ U V, Λ (gl R U V) = Λ U := fun U V => by
    have : ∀ W, gl G (gl R U V) W = gl G U W := fun W => by
      funext e
      by_cases h2 : e ∈ G
      · rw [gl_in h2, gl_in h2]
      · rw [gl_out h2, gl_out h2, gl_out fun h => h2 (RG h)]
    simp only [hΛ, tot, this]
  have ps : ∀ U V, p (gl R (gl G U V) U) = p U := fun U V => hp _ _ fun e he => by
    by_cases h1 : e ∈ R
    · rw [gl_in h1]
    · rw [gl_out h1, gl_out (he.resolve_right h1)]
  have inv : Continuous fun q : (ι → X) × (ι → X) => ((Λ q.1 : ℝ) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp (Λc.comp continuous_fst)).inv₀ fun q => Complex.ofReal_ne_zero.2 (Λ0 _).ne'
  have inv' : Continuous fun q : (ι → X) × (ι → X) => (Λ q.1)⁻¹ := (Λc.comp continuous_fst).inv₀ fun q => (Λ0 _).ne'
  let g : (ι → X) × (ι → X) → (ι → X) := fun z => gl G z.1 z.2
  have gc' : Continuous g := gc
  let F1 : (ι → X) × (ι → X) → ℂ := fun z => q z.1 * conj (p z.1) * (t z.1 : ℂ) * (((Λ z.1 : ℝ) : ℂ)⁻¹ * (t (g z) : ℂ))
  let F2 : (ι → X) × (ι → X) → ℂ := fun z => q z.1 * (t z.1 : ℂ) * (((Λ z.1 : ℝ) : ℂ)⁻¹ * (conj (p (g z)) * (t (g z) : ℂ)))
  have c1 : Continuous F1 := by
    refine Continuous.mul (by fun_prop) (inv.mul ?_)
    exact Complex.continuous_ofReal.comp (t.continuous.comp gc')
  have c2 : Continuous F2 := by
    refine Continuous.mul (by fun_prop) (inv.mul (Continuous.mul ?_ ?_))
    · exact Complex.continuous_conj.comp (p.continuous.comp gc')
    · exact Complex.continuous_ofReal.comp (t.continuous.comp gc')
  have e1 : ∫ z, F1 z ∂((π).prod π) = ∫ U, q U * conj (p U) * (t U : ℂ) ∂π := by
    rw [fst_int m c1]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [F1, g]
    rw [integral_const_mul, integral_const_mul, integral_complex_ofReal]
    change _ * (((Λ U : ℝ) : ℂ)⁻¹ * ((Λ U : ℝ) : ℂ)) = _
    rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (Λ0 U).ne'), mul_one]
  have e2 : ∫ z, F2 z ∂((π).prod π) = ∫ U, q U * conj (avg m G t ht p U) * (t U : ℂ) ∂π := by
    rw [fst_int m c2]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [F2, g]
    rw [integral_const_mul, integral_const_mul, avg_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have e3 := dbl_sw m R c2
  let N : (ι → X) × (ι → X) → ℝ := fun z => 2⁻¹ * (‖q z.1‖ ^ 2 * t z.1 * ((Λ z.1)⁻¹ * t (g z)) + t z.1 * ((Λ z.1)⁻¹ * (‖p (g z)‖ ^ 2 * t (g z))))
  have cN : Continuous N := by
    have h1 : Continuous fun z => t (g z) := t.continuous.comp gc'
    have h2 : Continuous fun z => p (g z) := p.continuous.comp gc'
    exact continuous_const.mul (((((q.continuous.comp continuous_fst).norm.pow 2).mul (t.continuous.comp continuous_fst)).mul (inv'.mul h1)).add
      ((t.continuous.comp continuous_fst).mul (inv'.mul ((h2.norm.pow 2).mul h1))))
  have bound : ∀ z, ‖F1 z - F2 (sw R z)‖ ≤ δ * N (sw R z) := fun ⟨U, V⟩ => by
    have q1 : q (gl R U V) = q U := dep_gl hq U V
    have h := cross U V
    have a1 := ht (gl R U V)
    have a2 := ht (gl R (gl G U V) U)
    have l := inv_pos.2 (Λ0 U)
    have f1 : F1 (U, V) - F2 (sw R (U, V)) = q U * conj (p U) * (((Λ U)⁻¹ * (t U * t (gl G U V) - t (gl R U V) * t (gl R (gl G U V) U)) : ℝ) : ℂ) := by
      simp only [F1, F2, g, sw, gs, Λs, ps, q1]
      push_cast; ring
    have f2 : N (sw R (U, V)) = 2⁻¹ * (‖q U‖ ^ 2 + ‖p U‖ ^ 2) * ((Λ U)⁻¹ * (t (gl R U V) * t (gl R (gl G U V) U))) := by
      simp only [N, g, sw, gs, Λs, ps, q1]; ring
    rw [f1, f2, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos l]
    have am : ‖q U‖ * ‖p U‖ ≤ 2⁻¹ * (‖q U‖ ^ 2 + ‖p U‖ ^ 2) := by nlinarith [sq_nonneg (‖q U‖ - ‖p U‖)]
    calc _ ≤ (2⁻¹ * (‖q U‖ ^ 2 + ‖p U‖ ^ 2)) * ((Λ U)⁻¹ * (δ * (t (gl R U V) * t (gl R (gl G U V) U)))) :=
          mul_le_mul am (mul_le_mul_of_nonneg_left h l.le) (by positivity) (by positivity)
      _ = _ := by ring
  have swc : Continuous (sw (X := X) R) := (rc.comp (continuous_fst.prodMk continuous_snd)).prodMk (rc.comp (continuous_snd.prodMk continuous_fst))
  have eN : ∫ z, N z ∂((π).prod π) = 2⁻¹ * (∫ U, ‖q U‖ ^ 2 * t U ∂π + ∫ U, ‖p U‖ ^ 2 * t U ∂π) := by
    let N1 : (ι → X) × (ι → X) → ℝ := fun z => ‖q z.1‖ ^ 2 * t z.1 * ((Λ z.1)⁻¹ * t (g z))
    let N2 : (ι → X) × (ι → X) → ℝ := fun z => t z.1 * ((Λ z.1)⁻¹ * (‖p (g z)‖ ^ 2 * t (g z)))
    have h1 : Continuous fun z => t (g z) := t.continuous.comp gc'
    have h2 : Continuous fun z => p (g z) := p.continuous.comp gc'
    have n1 : Continuous N1 := (((q.continuous.comp continuous_fst).norm.pow 2).mul (t.continuous.comp continuous_fst)).mul (inv'.mul h1)
    have n2 : Continuous N2 := (t.continuous.comp continuous_fst).mul (inv'.mul ((h2.norm.pow 2).mul h1))
    have gen : ∀ r : (ι → X) → ℝ, ∀ U, ∫ V, r U * t U * ((Λ U)⁻¹ * t (gl G U V)) ∂π = r U * t U := fun r U => by
      rw [integral_const_mul, integral_const_mul]
      change _ * ((Λ U)⁻¹ * Λ U) = _
      rw [inv_mul_cancel₀ (Λ0 U).ne', mul_one]
    have i1 : ∫ z, N1 z ∂((π).prod π) = ∫ U, ‖q U‖ ^ 2 * t U ∂π := by
      rw [fst_int m n1]; exact integral_congr_ae (Eventually.of_forall fun U => gen (fun U => ‖q U‖ ^ 2) U)
    have i2 : ∫ z, N2 z ∂((π).prod π) = ∫ U, ‖p U‖ ^ 2 * t U ∂π := by
      rw [← dbl_sw m G n2]
      have : ∀ z : (ι → X) × (ι → X), N2 (sw G z) = ‖p z.1‖ ^ 2 * t z.1 * ((Λ z.1)⁻¹ * t (gl G z.1 z.2)) := fun ⟨U, V⟩ => by
        simp only [N2, g, sw, gl_sw]
        rw [show Λ (gl G U V) = Λ U from tot_gl m G t U V]; ring
      simp_rw [this]
      rw [fst_int m (F := fun z : (ι → X) × (ι → X) => ‖p z.1‖ ^ 2 * t z.1 * ((Λ z.1)⁻¹ * t (gl G z.1 z.2)))
        ((((p.continuous.comp continuous_fst).norm.pow 2).mul (t.continuous.comp continuous_fst)).mul (inv'.mul h1))]
      exact integral_congr_ae (Eventually.of_forall fun U => gen (fun U => ‖p U‖ ^ 2) U)
    rw [← i1, ← i2, ← integral_add (int_cont _ n1) (int_cont _ n2), ← integral_const_mul]
  have c2s : Continuous fun z => F2 (sw R z) := c2.comp swc
  have cNs : Continuous fun z => N (sw R z) := cN.comp swc
  rw [← e1, ← e2, ← e3, ← integral_sub (int_cont _ c1) (int_cont _ c2s)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (int_cont _ (c1.sub c2s).norm)
    ((int_cont _ cNs).const_mul δ) bound).trans_eq ?_)
  rw [integral_const_mul]
  rw [dbl_sw m R cN, eN]; ring

/-- The inequality for three numbers behind `pair`. -/
lemma numbers {H s r δ : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (hr : |r| ≤ δ / 2 * s) (h : s ^ 2 ≤ H * (s + 2 * r)) :
    -(δ / 2) * (2 * H - s) ≤ H - s + r := by
  have ⟨r1, r2⟩ := abs_le.1 hr
  rcases le_or_gt s H with hc | hc
  · nlinarith
  · rcases hH.eq_or_lt with h0 | h0
    · rw [← h0] at h hc; nlinarith [sq_nonneg s]
    · have s0 : 0 < s := h0.trans hc
      have k1 : s ≤ H * (1 + δ) := by
        have : s * s ≤ s * (H * (1 + δ)) := by nlinarith
        exact le_of_mul_le_mul_left this s0
      have k2 : 0 ≤ (s - H) * 0 := by simp
      have k3 : H * (H - s + r) ≥ H * (-(δ / 2) * (2 * H - s)) := by
        have a : 0 ≤ 2 * H - s := by nlinarith
        have b : 0 ≤ (H * δ - (s - H)) * (2 * H - s) := mul_nonneg (by linarith) a
        nlinarith
      exact le_of_mul_le_mul_left k3 h0

end YMGap.Overlap
end
#print axioms YMGap.Overlap.swap_cov

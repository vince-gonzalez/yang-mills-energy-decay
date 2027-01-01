import YMGap.Definitions

open MeasureTheory Set Filter Function
open scoped Topology ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.BoxAvg
variable {ι X : Type*} [Fintype ι]

open Classical in
/-- Replace the variables in a box. -/
def gl (b : Set ι) (U V : ι → X) : ι → X := fun e => if e ∈ b then V e else U e

lemma gl_in {b : Set ι} {e : ι} (h : e ∈ b) (U V : ι → X) : gl b U V e = V e := if_pos h
lemma gl_out {b : Set ι} {e : ι} (h : e ∉ b) (U V : ι → X) : gl b U V e = U e := if_neg h

/-- A function of the variables in `S` only. -/
def Dep {Y : Type*} (S : Set ι) (f : (ι → X) → Y) : Prop := ∀ U V, (∀ e ∈ S, U e = V e) → f U = f V

lemma Dep.mono {Y : Type*} {S S' : Set ι} {f : (ι → X) → Y} (h : Dep S f) (hS : S ⊆ S') : Dep S' f :=
  fun U V e => h U V fun i hi => e i (hS hi)

lemma dep_gl {Y : Type*} {b : Set ι} {f : (ι → X) → Y} (h : Dep bᶜ f) (U V : ι → X) : f (gl b U V) = f U :=
  h _ _ fun _ he => gl_out he U V

/-- Exchange the variables in a box. -/
def sw (b : Set ι) (q : (ι → X) × (ι → X)) : (ι → X) × (ι → X) := (gl b q.1 q.2, gl b q.2 q.1)

lemma gl_sw (b : Set ι) (U V : ι → X) : gl b (gl b U V) (gl b V U) = U := by
  funext e
  by_cases h : e ∈ b
  · rw [gl_in h, gl_in h]
  · rw [gl_out h, gl_out h]

variable [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]

lemma sw_pres (b : Set ι) : MeasurePreserving (sw b)
    ((Measure.pi fun _ : ι => m).prod (Measure.pi fun _ : ι => m)) ((Measure.pi fun _ : ι => m).prod (Measure.pi fun _ : ι => m)) := by
  classical
  have h1 := measurePreserving_arrowProdEquivProdArrow X X ι (fun _ => m) (fun _ => m)
  have h2 : MeasurePreserving (fun (a : ι → X × X) i => (if i ∈ b then Prod.swap else id) (a i))
      (Measure.pi fun _ : ι => m.prod m) (Measure.pi fun _ : ι => m.prod m) := by
    refine measurePreserving_pi (fun _ : ι => m.prod m) (fun _ : ι => m.prod m) (fun i => ?_)
    by_cases h : i ∈ b
    · simp only [h, if_true]; exact Measure.measurePreserving_swap
    · simp only [h, if_false]; exact MeasurePreserving.id _
  have h3 := (h1.comp h2).comp (h1.symm _)
  convert h3 using 1
  funext q
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change gl b q.1 q.2 i = ((if i ∈ b then Prod.swap else id) (q.1 i, q.2 i)).1
    by_cases h : i ∈ b
    · rw [gl_in h, if_pos h]; rfl
    · rw [gl_out h, if_neg h]; rfl
  · change gl b q.2 q.1 i = ((if i ∈ b then Prod.swap else id) (q.1 i, q.2 i)).2
    by_cases h : i ∈ b
    · rw [gl_in h, if_pos h]; rfl
    · rw [gl_out h, if_neg h]; rfl

variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]

lemma gl_cont (b : Set ι) : Continuous fun q : (ι → X) × (ι → X) => gl b q.1 q.2 := by
  refine continuous_pi fun e => ?_
  by_cases h : e ∈ b
  · simp only [gl_in h]; fun_prop
  · simp only [gl_out h]; fun_prop

lemma par_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ι → X) → (ι → X) → E) (hF : Continuous (uncurry F)) :
    Continuous fun U => ∫ V, F U V ∂(Measure.pi fun _ : ι => m) := by
  have := continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : ι => m) hF (isCompact_univ : IsCompact (univ : Set (ι → X)))
  simpa using this

lemma int_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {F : Z → E} (hF : Continuous F) : Integrable F μ := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  exact Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall fun z => hC _ ⟨z, rfl⟩)

variable (b : Set ι) (u : C(ι → X, ℝ)) (hu : ∀ U, 0 < u U)

/-- The total weight of a box. -/
def tot (U : ι → X) : ℝ := ∫ V, u (gl b U V) ∂(Measure.pi fun _ : ι => m)

lemma tot_cont : Continuous (tot m b u) := par_cont m (fun U V => u (gl b U V)) (u.continuous.comp (gl_cont b))

include hu in
lemma tot_pos (U : ι → X) : 0 < tot m b u U := by
  have hc : Continuous fun V => u (gl b U V) := u.continuous.comp ((gl_cont b).comp (Continuous.prodMk continuous_const continuous_id))
  refine (integral_pos_iff_support_of_nonneg (fun V => (hu _).le) (int_cont _ hc)).2 ?_
  rw [show (support fun V => u (gl b U V)) = univ from eq_univ_of_forall fun V => (hu _).ne', measure_univ]
  exact one_pos

lemma gl_gl (U V W : ι → X) : gl b (gl b U V) W = gl b U W := by
  funext e
  by_cases h : e ∈ b
  · rw [gl_in h, gl_in h]
  · rw [gl_out h, gl_out h, gl_out h]

lemma tot_gl (U V : ι → X) : tot m b u (gl b U V) = tot m b u U := by
  unfold tot; simp_rw [gl_gl]

/-- The average over the variables of a box, the others kept fixed. -/
def avg : C(ι → X, ℂ) →ₗ[ℂ] C(ι → X, ℂ) where
  toFun f := ⟨fun U => ((tot m b u U : ℝ) : ℂ)⁻¹ * ∫ V, f (gl b U V) * (u (gl b U V) : ℂ) ∂(Measure.pi fun _ : ι => m),
    ((Complex.continuous_ofReal.comp (tot_cont m b u)).inv₀ fun U => Complex.ofReal_ne_zero.2 (tot_pos m b u hu U).ne').mul
      (par_cont m (fun U V => f (gl b U V) * (u (gl b U V) : ℂ))
      ((f.continuous.comp (gl_cont b)).mul (Complex.continuous_ofReal.comp (u.continuous.comp (gl_cont b)))))⟩
  map_add' f g := by
    ext U
    have hc : ∀ f : C(ι → X, ℂ), Integrable (fun V => f (gl b U V) * (u (gl b U V) : ℂ)) (Measure.pi fun _ : ι => m) := fun f =>
      int_cont _ ((f.continuous.mul (Complex.continuous_ofReal.comp u.continuous)).comp ((gl_cont b).comp (Continuous.prodMk continuous_const continuous_id)))
    change _ * (∫ V, (f (gl b U V) + g (gl b U V)) * _ ∂_) = _ * (∫ V, _ ∂_) + _ * (∫ V, _ ∂_)
    simp_rw [add_mul]
    rw [integral_add (hc f) (hc g), mul_add]
  map_smul' c f := by
    ext U
    change _ * (∫ V, (c * f (gl b U V)) * _ ∂_) = c * (_ * (∫ V, _ ∂_))
    simp_rw [mul_assoc]
    rw [integral_const_mul]; ring

lemma avg_apply (f : C(ι → X, ℂ)) (U : ι → X) : avg m b u hu f U =
    ((tot m b u U : ℝ) : ℂ)⁻¹ * ∫ V, f (gl b U V) * (u (gl b U V) : ℂ) ∂(Measure.pi fun _ : ι => m) := rfl

lemma avg_mul {h : C(ι → X, ℂ)} (hh : Dep bᶜ h) (f : C(ι → X, ℂ)) : avg m b u hu (h * f) = h * avg m b u hu f := by
  ext U
  rw [ContinuousMap.mul_apply, avg_apply, avg_apply]
  simp_rw [ContinuousMap.mul_apply, dep_gl hh, mul_assoc]
  rw [integral_const_mul]; ring

lemma avg_one : avg m b u hu 1 = 1 := by
  ext U
  rw [avg_apply]
  simp_rw [ContinuousMap.one_apply, one_mul]
  rw [integral_complex_ofReal]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (tot_pos m b u hu U).ne')

lemma avg_off {h : C(ι → X, ℂ)} (hh : Dep bᶜ h) : avg m b u hu h = h := by
  have := avg_mul m b u hu hh 1
  rwa [mul_one, avg_one, mul_one] at this

lemma avg_star (f : C(ι → X, ℂ)) : avg m b u hu (star f) = star (avg m b u hu f) := by
  ext U
  rw [ContinuousMap.star_apply, avg_apply, avg_apply, star_mul']
  congr 1
  · simp
  · refine Eq.trans ?_ (integral_conj (f := fun V => f (gl b U V) * (u (gl b U V) : ℂ)))
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    change star (f (gl b U V)) * _ = (starRingEnd ℂ) (f (gl b U V) * _)
    rw [map_mul, Complex.conj_ofReal]; rfl

lemma avg_dep {S D : Set ι} {f : C(ι → X, ℂ)} (hf : Dep S f) (hD : Dep D u) : Dep ((S ∪ D) \ b) (avg m b u hu f) := fun U U' h => by
  have h1 : ∀ V, ∀ e ∈ S ∪ D, gl b U V e = gl b U' V e := fun V e he => by
    by_cases hb : e ∈ b
    · rw [gl_in hb, gl_in hb]
    · rw [gl_out hb, gl_out hb]; exact h e ⟨he, hb⟩
  have h2 : ∀ V, f (gl b U V) = f (gl b U' V) := fun V => hf _ _ fun e he => h1 V e (Or.inl he)
  have h3 : ∀ V, u (gl b U V) = u (gl b U' V) := fun V => hD _ _ fun e he => h1 V e (Or.inr he)
  rw [avg_apply, avg_apply, tot, tot]
  simp_rw [h2, h3]

lemma avg_dep_off (f : C(ι → X, ℂ)) : Dep bᶜ (avg m b u hu f) :=
  (avg_dep m b u hu (S := univ) (D := univ) (fun U V h => by rw [show U = V from funext fun e => h e trivial])
    (fun U V h => by rw [show U = V from funext fun e => h e trivial])).mono fun _ he => he.2

lemma avg_idem (f : C(ι → X, ℂ)) : avg m b u hu (avg m b u hu f) = avg m b u hu f := avg_off m b u hu (avg_dep_off m b u hu f)

/-- The average of a box is symmetric for a weight that splits. -/
lemma avg_symm {t : C(ι → X, ℝ)} (ht : Dep bᶜ t) (f g : C(ι → X, ℂ)) :
    ∫ U, avg m b u hu f U * g U * ((u U * t U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m) =
      ∫ U, f U * avg m b u hu g U * ((u U * t U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m) := by
  let Φ : C(ι → X, ℂ) → C(ι → X, ℂ) → (ι → X) × (ι → X) → ℂ := fun f g q =>
    ((tot m b u q.1 : ℝ) : ℂ)⁻¹ * (f (gl b q.1 q.2) * (u (gl b q.1 q.2) : ℂ)) * (g q.1 * ((u q.1 * t q.1 : ℝ) : ℂ))
  have hc : ∀ f g, Continuous (Φ f g) := fun f g => by
    have h1 : Continuous fun q : (ι → X) × (ι → X) => ((tot m b u q.1 : ℝ) : ℂ)⁻¹ :=
      (Complex.continuous_ofReal.comp ((tot_cont m b u).comp continuous_fst)).inv₀ fun q => Complex.ofReal_ne_zero.2 (tot_pos m b u hu q.1).ne'
    have h2 := (f.continuous.mul (Complex.continuous_ofReal.comp u.continuous)).comp (gl_cont (X := X) b)
    have h3 := (g.continuous.mul (Complex.continuous_ofReal.comp (u.continuous.mul t.continuous))).comp (continuous_fst (X := ι → X) (Y := ι → X))
    exact (h1.mul h2).mul h3
  have hi : ∀ f g, ∫ U, avg m b u hu f U * g U * ((u U * t U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m) =
      ∫ q, Φ f g q ∂((Measure.pi fun _ : ι => m).prod (Measure.pi fun _ : ι => m)) := fun f g => by
    rw [integral_prod _ (int_cont _ (hc f g))]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [Φ]
    rw [integral_mul_const, integral_const_mul, avg_apply, mul_assoc]
  have hr : ∀ U, f U * avg m b u hu g U * ((u U * t U : ℝ) : ℂ) = avg m b u hu g U * f U * ((u U * t U : ℝ) : ℂ) := fun U => by ring
  simp_rw [hr]
  rw [hi, hi]
  have hp := sw_pres m b
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (hc f g).aestronglyMeasurable, hp.map_eq]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Φ, sw]
  rw [gl_sw, tot_gl, dep_gl ht]
  push_cast
  ring

end YMGap.BoxAvg

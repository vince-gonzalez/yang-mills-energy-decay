import YMGap.Weight

/-! # One rate for all lattice observables

The variance inequality alone gives exponential decay of the correlation of any two functions of the links which are separated in time, in the norm of `L²`. The rate per
unit of length depends on `R` and on the constant only: not on the mesh, the coupling, the period, the group, or the functions. The bound seen from outside a slab, which the Clay problem
needs in addition, is not used. It serves one purpose: the norm of the energy density itself is not bounded when the mesh goes to zero. -/

open OpenAI YangMills YangMills.Wilson
open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxWilson YMGap.BoxDecay YMGap.Patches YMGap.Slab
open scoped Topology InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Rate

section CS
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]

lemma cauchy (A F : C(ι → X, ℂ)) : ‖∫ U, (A * F) U ∂μ‖ ^ 2 ≤ (∫ U, ‖A U‖ ^ 2 ∂μ) * ∫ U, ‖F U‖ ^ 2 ∂μ := by
  have e1 : ∫ U, (A * F) U ∂μ = ⟪J μ (star F), J μ A⟫_ℂ := by rw [J_inner, star_star]
  have e2 : ‖J μ (star F)‖ ^ 2 = ∫ U, ‖F U‖ ^ 2 ∂μ := by rw [J_norm]; simp
  rw [e1, ← e2, ← J_norm, ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

end CS

variable {g : GaugeGroup} {l P D : ℕ+}

/-- The distance in time of a link from the site `y`, in lattice steps, on the periodic lattice. -/
def far (y : Site l) (e : Site l × Axis) : ℕ := (e.1 timeAxis - y timeAxis).valMinAbs.natAbs

/-- The factor by which correlations shrink in every `((4R+7)^4+1)(2R+1)` units of time. -/
def factor (R : ℕ) (K : ℝ) : ℝ := K * ((4 * R + 7) ^ 4 : ℕ) ^ 2 / (1 + K * ((4 * R + 7) ^ 4 : ℕ) ^ 2)

lemma factor_lt_one (R : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ factor R K ∧ factor R K < 1 := by
  unfold factor
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

/-- **One rate.** `f` depends on links at distance at most `h` in time from `y`, and `A` on links which are farther by `k` times a fixed number of units. -/
theorem one_rate (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (hl : l.val = P.val * D.val) (R k h : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ (F : C(Configuration g l, ℂ)) (F' : (Axis → ZMod P.val) → C(Configuration g l, ℂ)),
      (∀ w, Dep (box l P D R w)ᶜ (F' w)) → ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g l β haar)‖ ^ 2 ∂(wilsonLaw g l β haar) ≤
        K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g l β haar))
    (y : Site l) {A f : C(Configuration g l, ℂ)} (hf : Dep {e | far y e ≤ h} f)
    (hA : Dep {e | h + k * (((4 * R + 7) ^ 4 + 1) * ((2 * R + 1) * D.val)) < far y e} A) :
    ‖∫ U, A U * f U ∂(wilsonLaw g l β haar) - (∫ U, A U ∂(wilsonLaw g l β haar)) * ∫ U, f U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤
      (∫ U, ‖A U‖ ^ 2 ∂(wilsonLaw g l β haar)) * (∫ U, ‖f U‖ ^ 2 ∂(wilsonLaw g l β haar)) * factor R K ^ k := by
  classical
  have : NeZero l.val := ⟨l.pos.ne'⟩
  set μ := wilsonLaw g l β haar with hμ
  set a := ∫ U, ‖A U‖ ^ 2 ∂μ with ha
  set b := ∫ U, ‖f U‖ ^ 2 ∂μ with hb
  have a0 : 0 ≤ a := integral_nonneg fun U => sq_nonneg _
  have b0 : 0 ≤ b := integral_nonneg fun U => sq_nonneg _
  rcases b0.eq_or_lt with hz | hpos
  · have h1 := cauchy μ A f
    have h2 := cauchy μ 1 f
    rw [← hb, ← hz, mul_zero] at h1 h2
    have z1 : ∫ U, A U * f U ∂μ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
    have z2 : ∫ U, f U ∂μ = 0 := by
      have := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
      rwa [one_mul] at this
    rw [z1, z2, ← hz]; simp
  let s : ℝ := Real.sqrt (a / b)
  have s2 : s ^ 2 = a / b := Real.sq_sqrt (div_nonneg a0 b0)
  have hsp : ∀ (S : Set (Site l × Axis)) (F : C(Configuration g l, ℂ)), ∫ U, F U ∂μ =
      ∫ U, F U * ((wt β S U * rest haar β S U : ℝ) : ℂ) ∂(Measure.pi fun _ => haar) := fun S F => by
    rw [hμ, law_int]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [split]
  have main := Slab.decay haar (box l P D R) (big l P D R) (box_big R) (fun w => wt β (box l P D R w)) (fun w => rest haar β (box l P D R w))
    (fun w U => Real.exp_pos _) (wt_dep β R) (fun w => rest_dep haar β _) μ (fun w F => hsp _ F) (far y) ((2 * R + 1) * D.val) ?_
    (G := (4 * R + 7) ^ 4) (degree hl R) hK hP a0 (A := A) (f := (s : ℂ) • f) rfl ?_ (h := h) (k := k)
    (fun U V e => congrArg ((s : ℂ) * ·) (hf U V e)) (Z0 := ∅) (fun F _ => cauchy μ A F) hA (fun e he => he.resolve_right (fun h => h))
  · have e1 : ∫ U, (A * ((s : ℂ) • f)) U ∂μ = s * ∫ U, A U * f U ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun U => by simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring)
    have e2 : ∫ U, ((s : ℂ) • f) U ∂μ = s * ∫ U, f U ∂μ := by
      rw [← integral_const_mul]; rfl
    rw [e1, e2, show (s : ℂ) * ∫ U, A U * f U ∂μ - (∫ U, A U ∂μ) * (s * ∫ U, f U ∂μ) =
      s * (∫ U, A U * f U ∂μ - (∫ U, A U ∂μ) * ∫ U, f U ∂μ) by ring, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, s2] at main
    rcases a0.eq_or_lt with az | apos
    · have h1 := cauchy μ A f
      have h2 := cauchy μ A 1
      rw [← ha, ← az, zero_mul] at h1 h2
      have z1 : ∫ U, A U * f U ∂μ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
      have z2 : ∫ U, A U ∂μ = 0 := by
        have := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
        rwa [mul_one] at this
      rw [z1, z2, ← az]; simp
    · change _ ≤ a ^ 2 * factor R K ^ k at main
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos] at main
      refine le_of_mul_le_mul_left ?_ apos
      calc _ ≤ a ^ 2 * factor R K ^ k * b := main
        _ = _ := by ring
  · rintro w h ⟨e, he, h2⟩ e' he'
    refine abs_near ?_
    have := ((he' timeAxis).add (inb_near he timeAxis).neg).add (near_abs h2)
    rw [show e'.1 timeAxis - (((w timeAxis).val * D.val : ℕ) : ZMod l.val) + -(e.1 timeAxis - (((w timeAxis).val * D.val : ℕ) : ZMod l.val)) +
      (e.1 timeAxis - y timeAxis) = e'.1 timeAxis - y timeAxis by ring] at this
    have hD : (1 : ℤ) ≤ D.val := by exact_mod_cast D.pos
    refine this.mono ?_
    push_cast
    linarith
  · rw [map_smul, norm_smul, mul_pow, J_norm, ← hb, Complex.norm_real, Real.norm_eq_abs, sq_abs, s2, div_mul_cancel₀ _ hpos.ne']

/-- **The patch inequality gives one rate**, with no second hypothesis. -/
theorem rate_of_weighted (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (hl : l.val = P.val * D.val) {R S : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (hp : Weight.WeightedOn haar β l P D R S δ) (k h : ℕ) (y : Site l) {A f : C(Configuration g l, ℂ)} (hf : Dep {e | far y e ≤ h} f)
    (hA : Dep {e | h + k * (((4 * R + 7) ^ 4 + 1) * ((2 * R + 1) * D.val)) < far y e} A) :
    ‖∫ U, A U * f U ∂(wilsonLaw g l β haar) - (∫ U, A U ∂(wilsonLaw g l β haar)) * ∫ U, f U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤
      (∫ U, ‖A U‖ ^ 2 ∂(wilsonLaw g l β haar)) * (∫ U, ‖f U‖ ^ 2 ∂(wilsonLaw g l β haar)) * factor R (2 / min δ 1) ^ k :=
  one_rate haar β hl R k h (by positivity) (Weight.variance_of_weighted haar β hl hR hδ hp) y hf hA

end YMGap.Rate
end
#print axioms YMGap.Rate.one_rate
#print axioms YMGap.Rate.rate_of_weighted

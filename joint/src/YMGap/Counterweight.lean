import YMGap.Averages

/-! # The change of the action, weighed in both boxes at once

Move from the old action to the new one in a straight line, in the half box and in the full box together. The derivative of the box test number is twice the mean change in the half box less the mean change in the full box, both at the same point of the line. If the change is a sum of one local term over the cells, only the difference of its mean between the two boxes counts. What is the same in both boxes cancels exactly, at every order. -/

set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace YMGap.Averages

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The action at the point `s` of the line from `f` to `g`. -/
def path (f g : X → ℝ) (s : ℝ) : X → ℝ := fun x => f x + s * (g x - f x)

/-- A bounded change of the action on a space with a nonzero measure. -/
structure Tame (μ : Measure X) (f g : X → ℝ) : Prop where
  ne : μ ≠ 0
  int : Integrable (fun x => Real.exp (f x)) μ
  meas : AEStronglyMeasurable (fun x => g x - f x) μ
  bound : ∃ K : ℝ, ∀ x, |g x - f x| ≤ K

variable {μ : Measure X} {ν : Measure Y} {f g : X → ℝ} {F H : Y → ℝ}

lemma Tame.path_int (h : Tame μ f g) (s : ℝ) : Integrable (fun x => Real.exp (path f g s x)) μ := by
  obtain ⟨K, k⟩ := h.bound
  have e : (fun x => Real.exp (path f g s x)) = fun x => Real.exp (s * (g x - f x)) * Real.exp (f x) := by
    funext x; rw [← Real.exp_add]; congr 1; unfold path; ring
  rw [e]
  refine h.int.bdd_mul (c := Real.exp (|s| * K)) (Real.continuous_exp.comp_aestronglyMeasurable (h.meas.const_mul s)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (k x) (abs_nonneg _)

/-- The derivative of the logarithm of the partition function along the line. -/
theorem Tame.deriv (h : Tame μ f g) (s : ℝ) : HasDerivAt (fun t => Real.log (∫ x, Real.exp (path f g t x) ∂μ)) (mean μ (path f g s) fun x => g x - f x) s := by
  have : NeZero μ := ⟨h.ne⟩
  obtain ⟨K, k⟩ := h.bound
  have K0 : ∀ _ : X, 0 ≤ K := fun x => (abs_nonneg _).trans (k x)
  have i0 : Integrable (fun x => K * (Real.exp ((|s| + 1) * K) * Real.exp (f x))) μ := (h.int.const_mul _).const_mul _
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s) (F := fun t x => Real.exp (path f g t x)) (F' := fun t x => (g x - f x) * Real.exp (path f g t x))
    (bound := fun x => K * (Real.exp ((|s| + 1) * K) * Real.exp (f x))) (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun t => (h.path_int t).aestronglyMeasurable) (h.path_int s) (h.meas.mul (h.path_int s).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x t ht => ?_) i0 (Filter.Eventually.of_forall fun x t _ => ?_)).2
  · exact d.log (integral_exp_pos (h.path_int s)).ne'
  · have t1 : |t| ≤ |s| + 1 := by
      have a : |t - s| < 1 := by simpa [Real.dist_eq] using ht
      have b := abs_add_le (t - s) s
      rw [sub_add_cancel] at b
      linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul (k x) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (K0 x)
    have a : t * (g x - f x) ≤ |t| * |g x - f x| := (le_abs_self _).trans (abs_mul _ _).le
    have b := mul_le_mul t1 (k x) (abs_nonneg _) (by positivity)
    unfold path; linarith
  · have a : HasDerivAt (fun t => path f g t x) (g x - f x) t := by
      unfold path
      simpa using ((hasDerivAt_id t).mul_const (g x - f x)).const_add (f x)
    simpa [mul_comm] using a.exp

/-- **The Counterweight Theorem.** If at every point of the line twice the mean change in the half box is at most the mean change in the full box plus `E`, the number grows by at most `E`. -/
theorem counterweight (h : Tame μ f g) (k : Tame ν F H) {E : ℝ}
    (b : ∀ s ∈ Ioo (0 : ℝ) 1, 2 * mean μ (path f g s) (fun x => g x - f x) ≤ mean ν (path F H s) (fun y => H y - F y) + E) :
    2 * Real.log (∫ x, Real.exp (g x) ∂μ) - Real.log (∫ y, Real.exp (H y) ∂ν) ≤ 2 * Real.log (∫ x, Real.exp (f x) ∂μ) - Real.log (∫ y, Real.exp (F y) ∂ν) + E := by
  have d : ∀ s, HasDerivAt (fun t => 2 * Real.log (∫ x, Real.exp (path f g t x) ∂μ) - Real.log (∫ y, Real.exp (path F H t y) ∂ν))
      (2 * mean μ (path f g s) (fun x => g x - f x) - mean ν (path F H s) fun y => H y - F y) s := fun s => ((h.deriv s).const_mul 2).sub (k.deriv s)
  obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one (fun s _ => (d s).continuousAt.continuousWithinAt) fun s _ => d s
  have e0 : path f g 0 = f ∧ path F H 0 = F := ⟨by funext x; simp [path], by funext x; simp [path]⟩
  have e1 : path f g 1 = g ∧ path F H 1 = H := ⟨by funext x; simp [path], by funext x; simp [path]⟩
  simp only [e0.1, e0.2, e1.1, e1.2, sub_zero, div_one] at e
  linarith [b s hs]

/-- **Local terms.** Let the change of the action be a sum `S` of `v` local terms in the half box, up to `w`, and a sum `T` of `2 v` such terms in the full box, up to `w'`. If the mean of one term in the half box is at most that in the full box plus `δ`, at every point of the line, the number grows by at most `2 v δ + 2 w + w'`. -/
theorem counterweight_local (h : Tame μ f g) (k : Tame ν F H) {S : X → ℝ} {T : Y → ℝ} {v w w' δ : ℝ}
    (hS : ∀ s, Integrable (fun x => S x * Real.exp (path f g s x)) μ) (hT : ∀ s, Integrable (fun y => T y * Real.exp (path F H s y)) ν)
    (a : ∀ x, g x - f x ≤ S x + w) (a' : ∀ y, T y - w' ≤ H y - F y)
    (b : ∀ s ∈ Ioo (0 : ℝ) 1, mean μ (path f g s) S ≤ v * (mean ν (path F H s) T / (2 * v) + δ)) (v1 : v ≠ 0) :
    2 * Real.log (∫ x, Real.exp (g x) ∂μ) - Real.log (∫ y, Real.exp (H y) ∂ν) ≤ 2 * Real.log (∫ x, Real.exp (f x) ∂μ) - Real.log (∫ y, Real.exp (F y) ∂ν) + (2 * v * δ + 2 * w + w') := by
  have hμ : NeZero μ := ⟨h.ne⟩
  have hν : NeZero ν := ⟨k.ne⟩
  refine counterweight h k fun s hs => ?_
  have Z := integral_exp_pos (h.path_int s)
  have Z' := integral_exp_pos (k.path_int s)
  obtain ⟨K, hK⟩ := h.bound
  obtain ⟨K', hK'⟩ := k.bound
  have i : Integrable (fun x => (g x - f x) * Real.exp (path f g s x)) μ := (h.path_int s).bdd_mul (c := K) h.meas (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)
  have i' : Integrable (fun y => (H y - F y) * Real.exp (path F H s y)) ν := (k.path_int s).bdd_mul (c := K') k.meas (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK' x)
  have m1 : mean μ (path f g s) (fun x => g x - f x) ≤ mean μ (path f g s) S + w := by
    unfold mean
    rw [div_add' _ _ _ Z.ne', ← integral_const_mul, ← integral_add (hS s) ((h.path_int s).const_mul w)]
    refine div_le_div_of_nonneg_right (integral_mono i ((hS s).add ((h.path_int s).const_mul w)) fun x => ?_) Z.le
    have := mul_le_mul_of_nonneg_right (a x) (Real.exp_pos (path f g s x)).le
    linarith
  have m2 : mean ν (path F H s) T - w' ≤ mean ν (path F H s) fun y => H y - F y := by
    unfold mean
    rw [div_sub' Z'.ne', mul_comm _ w', ← integral_const_mul, ← integral_sub (hT s) ((k.path_int s).const_mul w')]
    refine div_le_div_of_nonneg_right (integral_mono ((hT s).sub ((k.path_int s).const_mul w')) i' fun x => ?_) Z'.le
    have := mul_le_mul_of_nonneg_right (a' x) (Real.exp_pos (path F H s x)).le
    linarith
  have q : v * (mean ν (path F H s) T / (2 * v) + δ) = mean ν (path F H s) T / 2 + v * δ := by field_simp
  have := b s hs
  rw [q] at this
  linarith

end YMGap.Averages
end
#print axioms YMGap.Averages.Tame.deriv
#print axioms YMGap.Averages.counterweight
#print axioms YMGap.Averages.counterweight_local

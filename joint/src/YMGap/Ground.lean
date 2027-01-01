import YMGap.Exchange

/-! # The ground state as a function

The positive eigenfunction of one time step, defined at every point, and its uniqueness. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.TwoTime YMGap.Exchange
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Ground

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

/-- The top eigenvalue for one step. -/
def top (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (hβ : 0 ≤ β) : ℝ := ‖transferOpG G (S := S) hβ‖

lemma top_pos (hβ : 0 ≤ β) : 0 < top G S hβ := norm_pos_iff.2 (transferOp_ne_zero (G := G) (S := S) hβ)

lemma mul_int (hβ : 0 ≤ β) (n : ℕ) (x : SConfigG G S) {f : SConfigG G S → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Integrable (fun y => kpowG G β n (x, y) * f y) (sHaarG G (S := S)) :=
  bdd_int _ (((measurable_kpow β n).comp measurable_prodMk_left).mul hf) (C := 1 * C) fun y => by
    rw [abs_mul]; exact mul_le_mul (abs_kpow_le hβ n _) (hC y) (abs_nonneg _) zero_le_one

/-- An eigenfunction of one step is one of many steps. -/
lemma many (hβ : 0 ≤ β) {f : SConfigG G S → ℝ} (hf : Measurable f) {C l : ℝ} (hC : ∀ y, |f y| ≤ C)
    (h : ∀ x, ∫ y, kernel β x y * f y ∂(sHaarG G (S := S)) = l * f x) (n : ℕ) : ∀ x : SConfigG G S, ∫ y, kpowG G β n (x, y) * f y ∂(sHaarG G (S := S)) = l ^ (n + 1) * f x := by
  induction n with
  | zero => intro x; rw [zero_add, pow_one]; exact h x
  | succ n ih =>
    intro x
    have e1 : ∀ y, kpowG G β (n + 1) (x, y) * f y = ∫ z, kernel β x z * (kpowG G β n (z, y) * f y) ∂(sHaarG G (S := S)) := fun y => by
      have e : kpowG G β (n + 1) (x, y) = ∫ z, kernel β x z * kpowG G β n (z, y) ∂(sHaarG G (S := S)) := rfl
      rw [e, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_assoc _ _ _)
    have s := swap (sHaarG G (S := S)) (u := fun z => kernel β x z) (v := kpowG G β n) (c := f) (row_meas β x) (measurable_kpow β n) hf (fun c => abs_kernel_le hβ x c) (abs_kpow_le hβ n) hC
    have e2 : ∀ z, ∫ y, kernel β x z * (kpowG G β n (z, y) * f y) ∂(sHaarG G (S := S)) = l ^ (n + 1) * (kernel β x z * f z) := fun z => by
      rw [integral_const_mul, ih z]; ring
    rw [integral_congr_ae (Eventually.of_forall e1), ← s, integral_congr_ae (Eventually.of_forall e2), integral_const_mul, h x]; ring

/-- A bounded real eigenfunction for the top eigenvalue is a multiple of one function. -/
lemma unique (hβ : 0 ≤ β) : ∃ g : SConfigG G S → ℝ, (∀ᵐ x ∂(sHaarG G (S := S)), 0 < g x) ∧ ∀ (f : SConfigG G S → ℝ) (_ : Measurable f) (C : ℝ) (_ : ∀ y, |f y| ≤ C)
    (_ : ∀ x, ∫ y, kernel β x y * f y ∂(sHaarG G (S := S)) = top G S hβ * f x), ∃ a : ℝ, ∀ᵐ x ∂(sHaarG G (S := S)), f x = a * g x := by
  obtain ⟨e, -, hpos, simple⟩ := transferOp_top_eigen_simple (G := G) (S := S) hβ
  refine ⟨fun x => (e x).re, hpos.mono fun x h => h.1, fun f hf C hC h => ?_⟩
  have mem : MemLp (fun x => (f x : ℂ)) 2 (sHaarG G (S := S)) :=
    MemLp.of_bound (Complex.measurable_ofReal.comp hf).aestronglyMeasurable C (Eventually.of_forall fun x => by rw [Complex.norm_real]; exact hC x)
  have eig : transferOpG G (S := S) hβ (mem.toLp _) = (‖transferOpG G (S := S) hβ‖ : ℂ) • mem.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_transferOp hβ (mem.toLp _), Lp.coeFn_smul (‖transferOpG G (S := S) hβ‖ : ℂ) (mem.toLp _), mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    have h4 : applyFunG G β (mem.toLp _) x = ∫ y, ((kernel β x y * f y : ℝ) : ℂ) ∂(sHaarG G (S := S)) := by
      unfold applyFunG
      refine integral_congr_ae ?_
      filter_upwards [mem.coeFn_toLp] with y hy
      rw [hy]; push_cast; ring
    rw [h4, integral_complex_ofReal, h x]; push_cast; rfl
  have s := simple _ eig
  refine ⟨(inner ℂ e (mem.toLp _) : ℂ).re, ?_⟩
  have s2 : ⇑(mem.toLp _) =ᵐ[sHaarG G (S := S)] ⇑((inner ℂ e (mem.toLp _) : ℂ) • e) := by rw [← s]
  filter_upwards [s2, Lp.coeFn_smul (inner ℂ e (mem.toLp _) : ℂ) e, mem.coeFn_toLp, hpos] with x h1 h2 h3 h4
  have h5 : (f x : ℂ) = (inner ℂ e (mem.toLp _) : ℂ) * e x := by rw [← h3, h1, h2, Pi.smul_apply, smul_eq_mul]
  have h6 := congrArg Complex.re h5
  rw [Complex.ofReal_re, Complex.mul_re, h4.2, mul_zero, sub_zero] at h6
  exact h6

/-- The ground state as a function which is an eigenfunction at every point. -/
lemma ground (hβ : 0 ≤ β) : ∃ f : SConfigG G S → ℝ, Measurable f ∧ (∃ C, ∀ y, |f y| ≤ C) ∧ (∀ᵐ x ∂(sHaarG G (S := S)), 0 < f x) ∧
    (∀ x, ∫ y, kernel β x y * f y ∂(sHaarG G (S := S)) = top G S hβ * f x) ∧ ∫ x, f x * f x ∂(sHaarG G (S := S)) = 1 := by
  obtain ⟨e, e1, he, hpos⟩ := exists_pos_eigen (G := G) (S := S) hβ
  have t0 := top_pos (G := G) (S := S) hβ
  let f : SConfigG G S → ℝ := fun x => (top G S hβ)⁻¹ * ∫ y, kernel β x y * (e y).re ∂(sHaarG G (S := S))
  have ae : ∀ᵐ x ∂(sHaarG G (S := S)), f x = (e x).re := by
    filter_upwards [applyFun_eigen_ae hβ he] with x hx
    have h := congrArg Complex.re hx
    rw [re_applyFun hβ, Complex.re_ofReal_mul] at h
    simp only [f]
    rw [h]; exact inv_mul_cancel_left₀ t0.ne' _
  have ire : Integrable (fun V => (e V).re) (sHaarG G (S := S)) := (integrable_slice e).re
  have ik : ∀ x, Integrable (fun y => kernel β x y * (e y).re) (sHaarG G (S := S)) := fun x => ire.bdd_mul (row_meas β x).aestronglyMeasurable (Eventually.of_forall fun y => abs_kernel_le hβ x y)
  have mf : Measurable f := by
    have sm := (Lp.stronglyMeasurable e).measurable
    have m : Measurable fun p : SConfigG G S × SConfigG G S => kernel β p.1 p.2 * (e p.2).re := (measurable_kernel β).mul (Complex.measurable_re.comp (sm.comp measurable_snd))
    exact (m.stronglyMeasurable.integral_prod_right').measurable.const_mul _
  refine ⟨f, mf, ⟨(top G S hβ)⁻¹ * ∫ y, |(e y).re| ∂(sHaarG G (S := S)), fun x => ?_⟩, ?_, fun x => ?_, ?_⟩
  · simp only [f]
    rw [abs_mul, abs_of_pos (inv_pos.2 t0)]
    refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans (integral_mono (ik x).abs ire.abs fun y => ?_)) (inv_pos.2 t0).le
    simp only
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_kernel_le hβ x y)
  · filter_upwards [ae, hpos] with x h1 h2
    rw [h1]; exact h2.1
  · have h : ∫ y, kernel β x y * f y ∂(sHaarG G (S := S)) = ∫ y, kernel β x y * (e y).re ∂(sHaarG G (S := S)) := integral_congr_ae (by filter_upwards [ae] with y hy; rw [hy])
    rw [h]; simp only [f]; rw [mul_inv_cancel_left₀ t0.ne']
  · have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e
    rw [e1, L2.inner_def] at h
    have h2 : ∫ x, ((f x * f x : ℝ) : ℂ) ∂(sHaarG G (S := S)) = ∫ x, inner ℂ (e x) (e x) ∂(sHaarG G (S := S)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae, hpos] with x h1 h3
      have h4 : e x = ((e x).re : ℂ) := Complex.ext (by simp) (by simp [h3.2])
      rw [h1, h4, RCLike.inner_apply', Complex.conj_ofReal]; push_cast; simp
    rw [integral_complex_ofReal, h] at h2
    have h5 : ((∫ x, f x * f x ∂(sHaarG G (S := S)) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by rw [h2]; simp
    exact_mod_cast h5


end YMGap.Ground
end

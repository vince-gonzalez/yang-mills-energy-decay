import YMGap.LongTime

/-! # A gap makes long time steps forget

If the transfer matrix has a gap, a long power of its kernel is close to a product, for all pairs of slices at once. How long it must be depends on the gap and on the smallest
value `kmin` of the kernel. The logarithm of `1 / kmin` is the range of the energy of one time step, so it grows with the coupling `β` and the number of sites in space. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YangMillsMassGap.EigenBasis YMGap.TwoTime YMGap.LongTime
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Forget

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ} {hβ : 0 ≤ β} (B : Basis G S hβ)

/-- **Only the ground state is left**, with an error for vectors of norm at most one. -/
lemma tail {r : ℝ} (hr : ∀ i, i ≠ B.j → B.μ i ≤ r) (r0 : 0 ≤ r) (n : ℕ) {u v : SliceHilbertG G S} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖inner ℂ ((transferOpG G (S := S) hβ ^ n) u) v - ((B.μ B.j ^ n : ℝ) : ℂ) * (inner ℂ u (B.b B.j) * inner ℂ (B.b B.j) v)‖ ≤ r ^ n := by
  classical
  let c : B.ι → ℂ := fun i => ((B.μ i ^ n : ℝ) : ℂ) * (inner ℂ u (B.b i) * inner ℂ (B.b i) v)
  have h := B.b.hasSum_inner_mul_inner ((transferOpG G (S := S) hβ ^ n) u) v
  have e : ∀ i, inner ℂ ((transferOpG G (S := S) hβ ^ n) u) (B.b i) * inner ℂ (B.b i) v = c i := fun i => by
    rw [pow_symm, pow_apply_eigen _ (B.eig i), inner_smul_right]; simp only [c]; push_cast; ring
  simp_rw [e] at h
  have h2 := h.sub (hasSum_ite_eq B.j (c B.j))
  have su := B.b.orthonormal.inner_products_summable (x := u)
  have sv := B.b.orthonormal.inner_products_summable (x := v)
  have tu := B.b.orthonormal.tsum_inner_products_le (x := u)
  have tv := B.b.orthonormal.tsum_inner_products_le (x := v)
  have hg := ((su.hasSum.add sv.hasSum).mul_left (r ^ n * 2⁻¹))
  rw [← h2.tsum_eq]
  refine (tsum_of_norm_bounded hg fun i => ?_).trans ?_
  · by_cases hi : i = B.j
    · subst hi; rw [if_pos rfl, sub_self, norm_zero]; positivity
    · rw [if_neg hi, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (B.nn i) n), norm_mul, norm_inner_symm u]
      have a := pow_le_pow_left₀ (B.nn i) (hr i hi) n
      have b : ‖(inner ℂ (B.b i) u : ℂ)‖ * ‖(inner ℂ (B.b i) v : ℂ)‖ ≤ 2⁻¹ * (‖(inner ℂ (B.b i) u : ℂ)‖ ^ 2 + ‖(inner ℂ (B.b i) v : ℂ)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖(inner ℂ (B.b i) u : ℂ)‖ - ‖(inner ℂ (B.b i) v : ℂ)‖)]
      rw [mul_assoc]
      exact mul_le_mul a b (by positivity) (pow_nonneg r0 n)
  · have a := pow_le_one₀ (n := 2) (norm_nonneg _) hu
    have b := pow_le_one₀ (n := 2) (norm_nonneg _) hv
    have := pow_nonneg r0 n
    nlinarith

lemma unit : measureUnivNNReal (sHaarG G (S := S)) = 1 := by
  rw [← NNReal.coe_inj, ← ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]; simp

/-- A row of the kernel, as a vector. -/
lemma row_mem (hβ : 0 ≤ β) (x : SConfigG G S) : MemLp (fun z => (kernel β x z : ℂ)) 2 (sHaarG G (S := S)) :=
  MemLp.of_bound (Complex.measurable_ofReal.comp (row_meas β x)).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Complex.norm_real]; exact abs_kernel_le hβ x z)

def rowv (hβ : 0 ≤ β) (x : SConfigG G S) : SliceHilbertG G S := (row_mem hβ x).toLp _

lemma rowv_ae (hβ : 0 ≤ β) (x : SConfigG G S) : ⇑(rowv hβ x) =ᵐ[sHaarG G (S := S)] fun z => (kernel β x z : ℂ) := (row_mem hβ x).coeFn_toLp

lemma rowv_norm (hβ : 0 ≤ β) (x : SConfigG G S) : ‖rowv hβ x‖ ≤ 1 := by
  have := Lp.norm_le_of_ae_bound (f := rowv hβ x) zero_le_one (by
    filter_upwards [rowv_ae hβ x] with z hz
    rw [hz, Complex.norm_real]; exact abs_kernel_le hβ x z)
  simpa [unit] using this

/-- The kernel of a power, from two rows. -/
lemma kpow_rows (hβ : 0 ≤ β) (n : ℕ) (x y : SConfigG G S) :
    ((kpowG G β (n + 2) (x, y) : ℝ) : ℂ) = inner ℂ ((transferOpG G (S := S) hβ ^ (n + 1)) (rowv hβ y)) (rowv hβ x) := by
  rw [L2.inner_def, show kpowG G β (n + 2) (x, y) = ∫ z, kernel β x z * kpowG G β (n + 1) (z, y) ∂(sHaarG G (S := S)) from rfl, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_transferOp_pow hβ n (rowv hβ y), rowv_ae hβ x] with z h1 h2
  have h3 : applyK (kpowG G β n) (rowv hβ y) z = ((kpowG G β (n + 1) (z, y) : ℝ) : ℂ) := by
    rw [kpow_symm hβ (n + 1) z y, show kpowG G β (n + 1) (y, z) = ∫ c, kernel β y c * kpowG G β n (c, z) ∂(sHaarG G (S := S)) from rfl, ← integral_complex_ofReal]
    unfold applyK
    refine integral_congr_ae ?_
    filter_upwards [rowv_ae hβ y] with c hc
    rw [hc, kpow_symm hβ n c z]; push_cast; ring
  rw [h1, h2, h3, RCLike.inner_apply', Complex.conj_ofReal]; push_cast; ring

/-- The value of the ground state seen from a slice. -/
lemma ground_state : ∃ c : SConfigG G S → ℝ, (∀ x, kmin (S := S) β ^ 2 ≤ c x) ∧
    ∀ x y, inner ℂ (rowv hβ y) (B.b B.j) * inner ℂ (B.b B.j) (rowv hβ x) = ((c y * c x : ℝ) : ℂ) := by
  obtain ⟨e, e1, he, hpos⟩ := exists_pos_eigen (G := G) (S := S) hβ
  set T := transferOpG G (S := S) hβ
  have k0 := kmin_pos (S := S) β
  have hT : ∀ i, B.μ i ≤ ‖T‖ := fun i => by
    have := T.le_opNorm (B.b i)
    rw [B.eig i, norm_smul, B.b.orthonormal.1, Complex.norm_real, Real.norm_of_nonneg (B.nn i), mul_one, mul_one] at this
    exact this
  have orth : ∀ i, i ≠ B.j → inner ℂ (B.b i) e = (0 : ℂ) := fun i hi => by
    have h : inner ℂ (T (B.b i)) e = inner ℂ (B.b i) (T e) := transferOp_isSymmetric hβ _ _
    rw [B.eig i, he, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    have h2 : ((B.μ i : ℂ) - (‖T‖ : ℂ)) * inner ℂ (B.b i) e = 0 := by rw [sub_mul, h, sub_self]
    refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
    have h4 : B.μ i = ‖T‖ := by exact_mod_cast sub_eq_zero.1 h3
    linarith [B.lt i hi, hT B.j]
  have exp : ∀ u v : SliceHilbertG G S, inner ℂ u e * inner ℂ e v = inner ℂ u (B.b B.j) * inner ℂ (B.b B.j) v := fun u v => by
    have a : ∀ v : SliceHilbertG G S, inner ℂ e v = inner ℂ e (B.b B.j) * inner ℂ (B.b B.j) v := fun v => by
      refine (B.b.hasSum_inner_mul_inner e v).unique ?_
      refine hasSum_single B.j fun i hi => ?_
      rw [← inner_conj_symm e, orth i hi, map_zero, zero_mul]
    have n : inner ℂ e (B.b B.j) * inner ℂ (B.b B.j) e = (1 : ℂ) := by rw [← a e, inner_self_eq_norm_sq_to_K, e1]; simp
    have b : inner ℂ u e = inner ℂ u (B.b B.j) * inner ℂ (B.b B.j) e := by
      rw [← inner_conj_symm u e, a u, map_mul, inner_conj_symm, inner_conj_symm, mul_comm]
    rw [b, a v]
    calc _ = inner ℂ u (B.b B.j) * inner ℂ (B.b B.j) v * (inner ℂ e (B.b B.j) * inner ℂ (B.b B.j) e) := by ring
      _ = _ := by rw [n, mul_one]
  have nn : ∀ᵐ V ∂(sHaarG G (S := S)), 0 ≤ (e V).re := hpos.mono fun V h => h.1.le
  set I := ∫ V, (e V).re ∂(sHaarG G (S := S)) with hI
  have ire : Integrable (fun V => (e V).re) (sHaarG G (S := S)) := (integrable_slice e).re
  have I0 : 0 ≤ I := integral_nonneg_of_ae nn
  have eig := applyFun_eigen_ae hβ he
  have up : ∀ᵐ V ∂(sHaarG G (S := S)), ‖T‖ * (e V).re ≤ I := by
    filter_upwards [eig] with V hV
    have h1 : (applyFunG G β e V).re = ‖T‖ * (e V).re := by rw [hV, Complex.re_ofReal_mul]
    rw [← h1, re_applyFun hβ]
    refine integral_mono_ae ((integrable_kernel_mul hβ V e).re.congr (Eventually.of_forall fun V' => by simp)) ire ?_
    filter_upwards [nn] with z hz
    exact mul_le_of_le_one_left hz (kernel_le_one hβ V z)
  have T0 : 0 < ‖T‖ := norm_pos_iff.2 (transferOp_ne_zero (G := G) (S := S) hβ)
  have one : 1 ≤ I / ‖T‖ := by
    have := Lp.norm_le_of_ae_bound (f := e) (C := I / ‖T‖) (by positivity) (by
      filter_upwards [up, hpos] with V h1 h2
      have : ‖e V‖ = (e V).re := by
        rw [show e V = (((e V).re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [h2.2]), Complex.norm_real, Complex.ofReal_re]
        exact Real.norm_of_nonneg h2.1.le
      rw [this, le_div_iff₀ T0]; linarith)
    rw [e1] at this; simpa [unit] using this
  have TI : ‖T‖ ≤ I := by rwa [one_le_div T0] at one
  have kT : kmin (S := S) β ≤ ‖T‖ := by
    have low : ∀ᵐ V ∂(sHaarG G (S := S)), kmin (S := S) β * I ≤ ‖T‖ * (e V).re := by
      filter_upwards [eig] with V hV
      have h1 : (applyFunG G β e V).re = ‖T‖ * (e V).re := by rw [hV, Complex.re_ofReal_mul]
      rw [← h1]; exact kmin_integral_le hβ nn V
    have := integral_mono_ae (integrable_const _) (ire.const_mul ‖T‖) low
    rw [integral_const, probReal_univ, one_smul, integral_const_mul] at this
    exact le_of_mul_le_mul_right this (T0.trans_le TI)
  have val : ∀ x, inner ℂ (rowv hβ x) e = (((applyFunG G β e x).re : ℝ) : ℂ) := fun x => by
    rw [re_applyFun hβ, ← integral_complex_ofReal, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rowv_ae hβ x, hpos] with z h1 h2
    rw [h1, RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul]
    congr 1
    exact Complex.ext (by simp) (by simp [h2.2])
  refine ⟨fun x => (applyFunG G β e x).re, fun x => ?_, fun x y => ?_⟩
  · refine le_trans ?_ (kmin_integral_le hβ nn x)
    rw [sq]; exact mul_le_mul_of_nonneg_left (kT.trans TI) k0.le
  · rw [← exp, val, ← inner_conj_symm e, val, Complex.conj_ofReal]; push_cast; rfl

/-- Four numbers close to products. -/
lemma four {L a b a' b' η p p' s s' : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (h0 : 0 ≤ η) (hη : η ≤ 1 / 32)
    (h1 : |p - L * (a * b)| ≤ L * (a * b) * η) (h2 : |p' - L * (a' * b')| ≤ L * (a' * b') * η)
    (h3 : |s - L * (a * b')| ≤ L * (a * b') * η) (h4 : |s' - L * (a' * b)| ≤ L * (a' * b) * η) : |p * p' - s * s'| ≤ 1 / 4 * (s * s') := by
  have n : ∀ {x z : ℝ}, 0 < z → |x - z| ≤ z * η → z * (31 / 32) ≤ x ∧ x ≤ z * (33 / 32) := fun {x z} hz h => by
    have ⟨k1, k2⟩ := abs_le.1 h
    constructor <;> nlinarith
  obtain ⟨p1, p2⟩ := n (by positivity) h1
  obtain ⟨q1, q2⟩ := n (by positivity) h2
  obtain ⟨s1, s2⟩ := n (by positivity) h3
  obtain ⟨t1, t2⟩ := n (by positivity) h4
  set M := L * (a * b) * (L * (a' * b')) with hM
  have M0 : 0 < M := by positivity
  have eM : L * (a * b') * (L * (a' * b)) = M := by rw [hM]; ring
  have k1 : M * (31 / 32) ^ 2 ≤ p * p' := by
    refine le_trans (le_of_eq (by rw [hM]; ring)) (mul_le_mul p1 q1 (by positivity) (le_trans (by positivity) p1))
  have k2 : p * p' ≤ M * (33 / 32) ^ 2 := by
    refine (mul_le_mul p2 q2 (le_trans (by positivity) q1) (by positivity)).trans (le_of_eq (by rw [hM]; ring))
  have k3 : M * (31 / 32) ^ 2 ≤ s * s' := by
    refine le_trans (le_of_eq (by rw [← eM]; ring)) (mul_le_mul s1 t1 (by positivity) (le_trans (by positivity) s1))
  have k4 : s * s' ≤ M * (33 / 32) ^ 2 := by
    refine (mul_le_mul s2 t2 (le_trans (by positivity) t1) (by positivity)).trans (le_of_eq (by rw [← eM]; ring))
  rw [abs_le]; constructor <;> nlinarith

/-- **Long time steps forget.** -/
theorem forget {κ : ℝ} (gap : ∀ i, i ≠ B.j → B.μ i / B.μ B.j ≤ Real.exp (-κ)) {n : ℕ}
    (hn : Real.exp (-(κ * (n + 1))) ≤ kmin (S := S) β ^ 4 / 32) (x y x' y' : SConfigG G S) :
    |kpowG G β (n + 2) (x, y) * kpowG G β (n + 2) (x', y') - kpowG G β (n + 2) (x, y') * kpowG G β (n + 2) (x', y)| ≤
      1 / 4 * (kpowG G β (n + 2) (x, y') * kpowG G β (n + 2) (x', y)) := by
  obtain ⟨c, c1, c2⟩ := ground_state B
  have k0 := kmin_pos (S := S) β
  have cp : ∀ x, 0 < c x := fun x => lt_of_lt_of_le (by positivity) (c1 x)
  have L0 : 0 < B.μ B.j ^ (n + 1) := pow_pos B.top _
  have near : ∀ x y, |kpowG G β (n + 2) (x, y) - B.μ B.j ^ (n + 1) * (c x * c y)| ≤ B.μ B.j ^ (n + 1) * (c x * c y) * (1 / 32) := fun x y => by
    have h := tail B (r := Real.exp (-κ) * B.μ B.j) (fun i hi => (div_le_iff₀ B.top).1 (gap i hi)) (mul_nonneg (Real.exp_pos _).le B.top.le) (n + 1)
      (rowv_norm hβ y) (rowv_norm hβ x)
    rw [← kpow_rows, c2, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm (c y)] at h
    refine h.trans ?_
    have e : Real.exp (-κ) ^ (n + 1) = Real.exp (-(κ * (n + 1))) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, e]
    have a : kmin (S := S) β ^ 4 ≤ c x * c y := by
      calc _ = kmin (S := S) β ^ 2 * kmin (S := S) β ^ 2 := by ring
        _ ≤ _ := mul_le_mul (c1 x) (c1 y) (by positivity) (cp x).le
    calc _ ≤ (c x * c y / 32) * B.μ B.j ^ (n + 1) := mul_le_mul_of_nonneg_right (hn.trans (by linarith)) L0.le
      _ = _ := by ring
  exact four L0 (cp x) (cp y) (cp x') (cp y') (by norm_num) le_rfl (near x y) (near x' y') (near x y') (near x' y)

end YMGap.Forget
end
#print axioms YMGap.Forget.forget

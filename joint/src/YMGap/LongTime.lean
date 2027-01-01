import YMGap.TwoTime

/-! # The limit of long times

Divide a double integral of a kernel against the power `T^(r+1)` of the transfer matrix by the top eigenvalue to the same power. When `r` grows, only the
ground state is left. So a bound on correlations that is uniform in the length of the lattice in time becomes a bound on the excited eigenvalues. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YangMillsMassGap.EigenBasis YMGap.TwoTime
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.LongTime

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- An eigenbasis of the transfer matrix with a simple top eigenvalue. -/
structure Basis (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] {β : ℝ} (hβ : 0 ≤ β) where
  ι : Type
  b : HilbertBasis ι ℂ (SliceHilbertG G S)
  μ : ι → ℝ
  j : ι
  nn : ∀ i, 0 ≤ μ i
  top : 0 < μ j
  lt : ∀ i, i ≠ j → μ i < μ j
  eig : ∀ i, transferOpG G (S := S) hβ (b i) = (μ i : ℂ) • b i
  pos : ∀ᵐ V ∂(sHaarG G (S := S)), b j V ≠ 0
  sum : ∀ m : ℕ, HasSum (fun i => μ i ^ (m + 2)) (∫ a, kpowG G β (m + 1) (a, a) ∂(sHaarG G (S := S)))

lemma exists_basis {β : ℝ} (hβ : 0 ≤ β) : Nonempty (Basis G S hβ) := by
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := exists_pos_eigen_hilbertBasis (transferOpG G (S := S) hβ) (transferOp_isCompactOperator hβ) (transferOp_isPositive hβ)
  obtain ⟨hlam, e, he1, he, -, -⟩ := transferOp_spectral_gap (G := G) (S := S) hβ
  obtain ⟨e', -, hpos, simple⟩ := transferOp_top_eigen_simple (G := G) (S := S) hβ
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  obtain ⟨j, hj⟩ := exists_index_of_eigen _ (transferOp_isSymmetric hβ) b μ hb he0 he
  have hn : ∀ i, inner ℂ (b i) (b i) = 1 := fun i => by rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have ej : b j = inner ℂ e' (b j) • e' := simple _ (by rw [hb j, hj])
  refine ⟨⟨ι, b, μ, j, h0, hj ▸ hlam, fun i hi => lt_of_le_of_ne (hj ▸ hle i) fun h => ?_, hb, ?_, fun m => ?_⟩⟩
  · have ei : b i = inner ℂ e' (b i) • e' := simple _ (by rw [hb i, h, hj])
    have o : inner ℂ (b i) (b j) = 0 := b.orthonormal.2 hi
    have i0 : inner ℂ e' (b i) ≠ 0 := fun h => by rw [h, zero_smul] at ei; have := hn i; rw [ei, inner_zero_left] at this; exact zero_ne_one this
    have j0 : inner ℂ e' (b j) ≠ 0 := fun h => by rw [h, zero_smul] at ej; have := hn j; rw [ej, inner_zero_left] at this; exact zero_ne_one this
    have h2 : inner ℂ e' e' ≠ 0 := fun h => by
      have : e' = 0 := inner_self_eq_zero.1 h
      rw [this, inner_zero_left] at i0; exact i0 rfl
    rw [ei, ej, inner_smul_left, inner_smul_right] at o
    exact (mul_ne_zero ((map_ne_zero _).2 i0) (mul_ne_zero j0 h2)) o
  · have j0 : inner ℂ e' (b j) ≠ 0 := fun h => by rw [h, zero_smul] at ej; have := hn j; rw [ej, inner_zero_left] at this; exact zero_ne_one this
    have h := Lp.coeFn_smul (inner ℂ e' (b j)) e'
    rw [← ej] at h
    filter_upwards [h, hpos] with V h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero j0 fun h => h2.1.ne' (by rw [h]; rfl)
  · have hs := hasSum_trace_transferOp_pow hβ b m
    have hf : (fun i => inner ℂ (b i) ((transferOpG G (S := S) hβ ^ (m + 2)) (b i))) = fun i => ((μ i ^ (m + 2) : ℝ) : ℂ) := by
      funext i
      rw [pow_apply_eigen _ (hb i), inner_smul_right, hn i, mul_one]; push_cast; rfl
    rw [hf] at hs
    exact Complex.hasSum_ofReal.1 hs

variable {β : ℝ} {hβ : 0 ≤ β} (B : Basis G S hβ)

/-- **Only the ground state is left.** -/
lemma ground {k : SConfigG G S × SConfigG G S → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ p, |k p| ≤ C) :
    Tendsto (fun r : ℕ => (((∫ x, ∫ y, k (x, y) * kpowG G β r (x, y) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S))) / B.μ B.j ^ (r + 1) : ℝ) : ℂ)) atTop
      (𝓝 (inner ℂ (kOp hk hC (B.b B.j)) (B.b B.j))) := by
  classical
  have n1 : ∀ i, ‖B.b i‖ = 1 := fun i => B.b.orthonormal.1 i
  have term : ∀ r : ℕ, HasSum (fun i => ((B.μ i / B.μ B.j) ^ (r + 1) : ℂ) * inner ℂ (kOp hk hC (B.b i)) (B.b i))
      (((∫ x, ∫ y, k (x, y) * kpowG G β r (x, y) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S))) / B.μ B.j ^ (r + 1) : ℝ) : ℂ) := fun r => by
    have h := (hasSum_inner_kOp B.b hk (measurable_kpow β r) hC (abs_kpow_le hβ r)).div_const ((B.μ B.j : ℂ) ^ (r + 1))
    have e : (fun i => ((B.μ i / B.μ B.j) ^ (r + 1) : ℂ) * inner ℂ (kOp hk hC (B.b i)) (B.b i)) =
        fun i => inner ℂ (kOp hk hC (B.b i)) (kOp (measurable_kpow β r) (abs_kpow_le hβ r) (B.b i)) / (B.μ B.j : ℂ) ^ (r + 1) := by
      funext i
      rw [← transferOp_pow hβ r, pow_apply_eigen _ (B.eig i), inner_smul_right, div_pow]
      ring
    rw [e, Complex.ofReal_div, Complex.ofReal_pow]
    exact h
  have lim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun (r : ℕ) i => ((B.μ i / B.μ B.j) ^ (r + 1) : ℂ) * inner ℂ (kOp hk hC (B.b i)) (B.b i))
    (g := fun i => if i = B.j then inner ℂ (kOp hk hC (B.b B.j)) (B.b B.j) else 0) (bound := fun i => B.μ i ^ (0 + 2) / B.μ B.j ^ 2 * ‖kOp hk hC‖)
    (((B.sum 0).summable.div_const _).mul_right _) (fun i => ?_) ?_
  · rw [tsum_ite_eq] at lim
    exact lim.congr fun r => (term r).tsum_eq
  · by_cases hi : i = B.j
    · subst hi
      have t0 : (B.μ B.j : ℂ) ≠ 0 := by exact_mod_cast B.top.ne'
      simp [div_self t0]
    · rw [if_neg hi]
      have h1 : B.μ i / B.μ B.j < 1 := (div_lt_one B.top).2 (B.lt i hi)
      have h2 : Tendsto (fun r : ℕ => (((B.μ i / B.μ B.j) ^ (r + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (B.nn i) B.top.le) h1).comp (tendsto_add_atTop_nat 1))
      have h3 := h2.mul_const (inner ℂ (kOp hk hC (B.b i)) (B.b i))
      rw [Complex.ofReal_zero, zero_mul] at h3
      exact h3.congr fun r => by push_cast; rfl
  · filter_upwards [eventually_ge_atTop 1] with r hr i
    rw [norm_mul]
    have x0 : 0 ≤ B.μ i / B.μ B.j := div_nonneg (B.nn i) B.top.le
    have x1 : B.μ i / B.μ B.j ≤ 1 := by
      by_cases hi : i = B.j
      · rw [hi, div_self B.top.ne']
      · exact ((div_lt_one B.top).2 (B.lt i hi)).le
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (div_nonneg (pow_nonneg (B.nn i) _) (sq_nonneg _))
    · rw [show ((B.μ i / B.μ B.j) ^ (r + 1) : ℂ) = (((B.μ i / B.μ B.j) ^ (r + 1) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity), zero_add, ← div_pow]
      exact pow_le_pow_of_le_one x0 x1 (by omega)
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [n1, mul_one]
      exact ((kOp hk hC).le_opNorm _).trans_eq (by rw [n1, mul_one])

/-- Multiplication by a bounded real function. -/
lemma mul_mem {a : SConfigG G S → ℝ} (ha : Measurable a) {A : ℝ} (hA : ∀ x, |a x| ≤ A) (v : SliceHilbertG G S) :
    MemLp (fun x => (a x : ℂ) * v x) 2 (sHaarG G (S := S)) :=
  (Lp.memLp v).of_le_mul (c := A) ((Complex.measurable_ofReal.comp ha).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _))

def mu {a : SConfigG G S → ℝ} (ha : Measurable a) {A : ℝ} (hA : ∀ x, |a x| ≤ A) (v : SliceHilbertG G S) : SliceHilbertG G S := (mul_mem ha hA v).toLp _

lemma mu_ae {a : SConfigG G S → ℝ} (ha : Measurable a) {A : ℝ} (hA : ∀ x, |a x| ≤ A) (v : SliceHilbertG G S) :
    ⇑(mu ha hA v) =ᵐ[sHaarG G (S := S)] fun x => (a x : ℂ) * v x := (mul_mem ha hA v).coeFn_toLp

lemma mid_op {a b : SConfigG G S → ℝ} (ha : Measurable a) (hb : Measurable b) {A A' : ℝ} (hA : ∀ x, |a x| ≤ A) (hB : ∀ x, |b x| ≤ A') (n : ℕ)
    (v : SliceHilbertG G S) : inner ℂ (kOp (mid_meas β n ha hb) (mid_le hβ n hA hB) v) v =
      inner ℂ ((transferOpG G (S := S) hβ ^ (n + 1)) (mu hb hB v)) (mu ha hA v) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kOp (mid_meas β n ha hb) (mid_le hβ n hA hB) v, coeFn_transferOp_pow hβ n (mu hb hB v), mu_ae ha hA v] with x h1 h2 h3
  have h4 : applyK (mid β n a b) v x = (a x : ℂ) * applyK (kpowG G β n) (mu hb hB v) x := by
    unfold applyK
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [mu_ae hb hB v] with y hy
    rw [hy]; unfold mid; push_cast; ring
  rw [h1, h2, h3, h4, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

lemma pow_symm (n : ℕ) (x y : SliceHilbertG G S) : inner ℂ ((transferOpG G (S := S) hβ ^ n) x) y = inner ℂ x ((transferOpG G (S := S) hβ ^ n) y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change inner ℂ ((transferOpG G (S := S) hβ ^ n) (transferOpG G (S := S) hβ x)) y = inner ℂ x ((transferOpG G (S := S) hβ ^ n) (transferOpG G (S := S) hβ y))
    have h : inner ℂ (transferOpG G (S := S) hβ x) ((transferOpG G (S := S) hβ ^ n) y) = inner ℂ x (transferOpG G (S := S) hβ ((transferOpG G (S := S) hβ ^ n) y)) :=
      transferOp_isSymmetric hβ _ _
    rw [ih, h]
    congr 1
    change (transferOpG G (S := S) hβ * transferOpG G (S := S) hβ ^ n) y = (transferOpG G (S := S) hβ ^ n * transferOpG G (S := S) hβ) y
    rw [← pow_succ, ← pow_succ']

/-- Two eigenvalues bound a diagonal element from below. -/
lemma two_terms (w : SliceHilbertG G S) (n : ℕ) {i : B.ι} (hi : i ≠ B.j) :
    B.μ B.j ^ n * ‖(inner ℂ (B.b B.j) w : ℂ)‖ ^ 2 + B.μ i ^ n * ‖(inner ℂ (B.b i) w : ℂ)‖ ^ 2 ≤ (inner ℂ ((transferOpG G (S := S) hβ ^ n) w) w : ℂ).re := by
  classical
  have h := B.b.hasSum_inner_mul_inner ((transferOpG G (S := S) hβ ^ n) w) w
  have e : ∀ i, inner ℂ ((transferOpG G (S := S) hβ ^ n) w) (B.b i) * inner ℂ (B.b i) w = ((B.μ i ^ n * ‖(inner ℂ (B.b i) w : ℂ)‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [pow_symm, pow_apply_eigen _ (B.eig i), inner_smul_right, mul_assoc, ← inner_conj_symm, Complex.conj_mul']
    push_cast; rfl
  simp_rw [e] at h
  have h2 := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at h2
  have := sum_le_hasSum {B.j, i} (fun k _ => mul_nonneg (pow_nonneg (B.nn k) n) (sq_nonneg _)) h2
  rwa [Finset.sum_pair hi.symm] at this

/-- Some bounded continuous function connects the ground state to a given excited state. -/
lemma connect {i : B.ι} : ∃ a : C(SConfigG G S, ℝ), ∀ (ha : Measurable a) (A : ℝ) (hA : ∀ x, |a x| ≤ A), inner ℂ (B.b i) (mu ha hA (B.b B.j)) ≠ 0 := by
  by_contra hh
  push Not at hh
  set v := B.b B.j
  set φ := B.b i
  have vb : ∀ᵐ x ∂(sHaarG G (S := S)), ‖v x‖ ≤ (B.μ B.j)⁻¹ := by
    filter_upwards [applyFun_eigen_ae hβ (B.eig B.j)] with x hx
    have h1 := norm_applyFun_le hβ v x
    rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg B.top.le, B.b.orthonormal.1] at h1
    rw [← one_div, le_div_iff₀ B.top]; linarith
  have mem : MemLp (fun x => conj (v x) * φ x) 2 (sHaarG G (S := S)) :=
    (Lp.memLp φ).of_le_mul (c := (B.μ B.j)⁻¹) ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).mul (Lp.aestronglyMeasurable φ))
      (by filter_upwards [vb] with x hx
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  set ψ : SliceHilbertG G S := mem.toLp _ with hψ
  have bd : ∀ a : C(SConfigG G S, ℝ), ∀ x, |a x| ≤ ‖a‖ := fun a x => by rw [← Real.norm_eq_abs]; exact a.norm_coe_le_norm x
  have real : ∀ a : C(SConfigG G S, ℝ), inner ℂ ψ (toL2 a) = 0 := fun a => by
    obtain ⟨ha, A, hA, h0⟩ := hh a
    rw [← h0, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mem.coeFn_toLp, coeFn_toL2 a, mu_ae ha hA v] with x h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_conj]; ring
  have : TopologicalSpace.MetrizableSpace (SConfigG G S) := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have dense := ContinuousMap.toLp_denseRange (p := 2) (E := ℂ) (sHaarG G (S := S)) ℂ (by norm_num)
  have all : ∀ u : SliceHilbertG G S, inner ℂ ψ u = 0 := by
    refine fun u => dense.induction_on (p := fun u => inner ℂ ψ u = 0) u (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun c => ?_
    have e : ContinuousMap.toLp (E := ℂ) 2 (sHaarG G (S := S)) ℂ c =
        toL2 ⟨fun x => (c x).re, Complex.continuous_re.comp c.continuous⟩ + Complex.I • toL2 ⟨fun x => (c x).im, Complex.continuous_im.comp c.continuous⟩ := by
      refine Lp.ext ?_
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) (sHaarG G (S := S)) c,
        Lp.coeFn_add (toL2 (S := S) (G := G) ⟨fun x => (c x).re, Complex.continuous_re.comp c.continuous⟩) (Complex.I • toL2 ⟨fun x => (c x).im, Complex.continuous_im.comp c.continuous⟩),
        Lp.coeFn_smul Complex.I (toL2 (S := S) (G := G) ⟨fun x => (c x).im, Complex.continuous_im.comp c.continuous⟩),
        coeFn_toL2 (S := S) (G := G) ⟨fun x => (c x).re, Complex.continuous_re.comp c.continuous⟩,
        coeFn_toL2 (S := S) (G := G) ⟨fun x => (c x).im, Complex.continuous_im.comp c.continuous⟩] with x h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul, mul_comm]
      exact (Complex.re_add_im (c x)).symm
    rw [e, inner_add_right, inner_smul_right, real, real, mul_zero, add_zero]
  have z : ψ = 0 := inner_self_eq_zero.1 (all ψ)
  have z2 : φ = 0 := by
    refine Lp.ext ?_
    have h1 := mem.coeFn_toLp
    rw [← hψ, z] at h1
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 (sHaarG G (S := S)), B.pos] with x e1 e2 e3
    rw [e2] at e1 ⊢
    exact (mul_eq_zero.1 e1.symm).resolve_left ((map_ne_zero _).2 e3)
  have := B.b.orthonormal.1 i
  rw [show B.b i = 0 from z2, norm_zero] at this
  exact zero_ne_one this

/-- The integral in `two_time`. -/
def I (β : ℝ) (n r : ℕ) (a b : SConfigG G S → ℝ) : ℝ := ∫ x, ∫ y, mid β n a b (x, y) * kpowG G β r (x, y) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S))

/-- **Correlations at one slice distance bound the excited part**, if the bound holds on lattices that are as long in time as one likes. -/
lemma one_distance (a : C(SConfigG G S, ℝ)) (ha : Measurable a) {A : ℝ} (hA : ∀ x, |a x| ≤ A) (n : ℕ) {E : ℝ}
    (h : ∃ᶠ r in atTop, |I β n r a a / I (G := G) (S := S) β n r 1 1 - I β n r a 1 / I (G := G) (S := S) β n r 1 1 * (I β n r 1 a / I (G := G) (S := S) β n r 1 1)| ≤ E)
    {i : B.ι} (hi : i ≠ B.j) : (B.μ i / B.μ B.j) ^ (n + 1) * ‖(inner ℂ (B.b i) (mu ha hA (B.b B.j)) : ℂ)‖ ^ 2 ≤ E := by
  set v := B.b B.j with hv
  set w := mu ha hA v with hw
  have m1 : Measurable (1 : SConfigG G S → ℝ) := measurable_const
  have b1 : ∀ x, |(1 : SConfigG G S → ℝ) x| ≤ 1 := fun _ => by simp
  have u1 : mu m1 b1 v = v := by
    refine Lp.ext ?_
    filter_upwards [mu_ae m1 b1 v] with x hx
    rw [hx]; simp
  set L := B.μ B.j ^ (n + 1) with hL
  have L0 : 0 < L := pow_pos B.top _
  have vv : inner ℂ v v = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, B.b.orthonormal.1]; simp
  have Tv : (transferOpG G (S := S) hβ ^ (n + 1)) v = ((L : ℝ) : ℂ) • v := by rw [pow_apply_eigen _ (B.eig B.j)]; push_cast [hL]; rfl
  have lim : ∀ {a b : SConfigG G S → ℝ} (ha : Measurable a) (hb : Measurable b) {A A' : ℝ} (hA : ∀ x, |a x| ≤ A) (hB : ∀ x, |b x| ≤ A'),
      Tendsto (fun r : ℕ => I β n r a b / B.μ B.j ^ (r + 1)) atTop (𝓝 (inner ℂ ((transferOpG G (S := S) hβ ^ (n + 1)) (mu hb hB v)) (mu ha hA v) : ℂ).re) :=
    fun {a b} ha hb {A A'} hA hB => by
      have h := ground B (mid_meas β n ha hb) (mid_le hβ n hA hB)
      rw [mid_op (hβ := hβ) ha hb hA hB] at h
      exact ((Complex.continuous_re.tendsto _).comp h).congr fun r => by simp only [Function.comp, Complex.ofReal_re]; rfl
  have l11 := lim m1 m1 b1 b1
  have l1a := lim m1 ha b1 hA
  have la1 := lim ha m1 hA b1
  have laa := lim ha ha hA hA
  rw [u1, Tv, inner_smul_left, vv, mul_one, Complex.conj_ofReal, Complex.ofReal_re] at l11
  rw [u1, pow_symm, Tv, inner_smul_right, Complex.re_ofReal_mul] at l1a
  rw [u1, Tv, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul] at la1
  have q : ∀ r, ∀ x y : ℝ, x / B.μ B.j ^ (r + 1) / (y / B.μ B.j ^ (r + 1)) = x / y := fun r x y => div_div_div_cancel_right₀ (pow_pos B.top _).ne' _ _
  have final := ((laa.div l11 L0.ne').sub ((la1.div l11 L0.ne').mul (l1a.div l11 L0.ne'))).abs
  simp only [Pi.div_apply, q] at final
  have bound := le_of_tendsto_of_frequently final h
  have sym : (inner ℂ w v : ℂ).re = (inner ℂ v w : ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  rw [sym, mul_div_cancel_left₀ _ L0.ne'] at bound
  have low := two_terms B w (n + 1) hi
  have re_le : (inner ℂ v w : ℂ).re * (inner ℂ v w : ℂ).re ≤ ‖(inner ℂ v w : ℂ)‖ ^ 2 := by
    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have low2 : ‖(inner ℂ v w : ℂ)‖ ^ 2 + (B.μ i / B.μ B.j) ^ (n + 1) * ‖(inner ℂ (B.b i) w : ℂ)‖ ^ 2 ≤ (inner ℂ ((transferOpG G (S := S) hβ ^ (n + 1)) w) w : ℂ).re / L := by
    rw [le_div_iff₀ L0, div_pow]
    calc _ = L * ‖(inner ℂ v w : ℂ)‖ ^ 2 + B.μ i ^ (n + 1) * ‖(inner ℂ (B.b i) w : ℂ)‖ ^ 2 := by rw [← hL]; field_simp
      _ ≤ _ := low
  linarith [(abs_le.1 bound).2]

/-- **From decay to a gap.** `Q` is the number of time steps in one factor `θ`. -/
theorem excited_le {θ : ℝ} (h0 : 0 ≤ θ) {Q s : ℕ} (hQ : 1 ≤ Q)
    (h : ∀ a : C(SConfigG G S, ℝ), ∃ M : ℝ, ∀ k : ℕ, ∃ᶠ r in atTop, |I β (k * Q + s) r a a / I (G := G) (S := S) β (k * Q + s) r 1 1 -
      I β (k * Q + s) r a 1 / I (G := G) (S := S) β (k * Q + s) r 1 1 * (I β (k * Q + s) r 1 a / I (G := G) (S := S) β (k * Q + s) r 1 1)| ≤ M * θ ^ k)
    {i : B.ι} (hi : i ≠ B.j) : (B.μ i / B.μ B.j) ^ Q ≤ θ := by
  obtain ⟨a, ha⟩ := connect B (i := i)
  obtain ⟨M, hM⟩ := h a
  have bd : ∀ x, |a x| ≤ ‖a‖ := fun x => by rw [← Real.norm_eq_abs]; exact a.norm_coe_le_norm x
  have c0 := ha a.continuous.measurable ‖a‖ bd
  have key := fun k => one_distance B a a.continuous.measurable bd (k * Q + s) (hM k) hi
  set c := ‖(inner ℂ (B.b i) (mu a.continuous.measurable bd (B.b B.j)) : ℂ)‖ ^ 2
  have cp : 0 < c := by have := norm_pos_iff.2 c0; positivity
  set x := B.μ i / B.μ B.j
  have x0 : 0 ≤ x := div_nonneg (B.nn i) B.top.le
  by_contra hh
  push Not at hh
  have xq : 0 < x ^ Q := h0.trans_lt hh
  have xs : 0 < x ^ (s + 1) := by
    rcases x0.eq_or_lt with h | h
    · rw [← h, zero_pow (by omega)] at xq; exact absurd xq (lt_irrefl _)
    · positivity
  have t : Tendsto (fun k : ℕ => M * (θ / x ^ Q) ^ k) atTop (𝓝 (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg h0 xq.le) ((div_lt_one xq).2 hh)).const_mul M
  rw [mul_zero] at t
  refine absurd (ge_of_tendsto' t (b := x ^ (s + 1) * c) fun k => ?_) (not_le.2 (by positivity))
  rw [div_pow θ (x ^ Q) k, ← mul_div_assoc, le_div_iff₀ (pow_pos xq k)]
  calc _ = x ^ (k * Q + s + 1) * c := by ring
    _ ≤ _ := key k

end YMGap.LongTime
end
#print axioms YMGap.LongTime.excited_le

import YMGap.Loop
import YangMillsMassGap.R5_Wilson

/-! # The spectrum of one step with a weight on the slices

If each slice carries a positive weight `s`, one step has the kernel `s x * K x y * s y`. It is again positive, so its powers have a trace formula with nonnegative eigenvalues. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Across

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

/-- The iterated kernel. -/
def kit (k : SConfigG G S × SConfigG G S → ℝ) : ℕ → SConfigG G S × SConfigG G S → ℝ
  | 0 => k
  | n + 1 => kcomp k (kit k n)

lemma kit_meas {k : SConfigG G S × SConfigG G S → ℝ} (hk : Measurable k) : ∀ n, Measurable (kit k n)
  | 0 => hk
  | n + 1 => measurable_kcomp hk (kit_meas hk n)

lemma kit_bdd {k : SConfigG G S × SConfigG G S → ℝ} {C : ℝ} (hC : ∀ p, |k p| ≤ C) : ∀ n, ∀ p, |kit k n p| ≤ C ^ (n + 1)
  | 0 => fun p => by rw [zero_add, pow_one]; exact hC p
  | n + 1 => fun p => (abs_kcomp_le hC (kit_bdd hC n) p).trans_eq (pow_succ' C (n + 1)).symm

section Generic
variable {k : SConfigG G S × SConfigG G S → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ p, |k p| ≤ C)

lemma kit_eigen {v : SliceHilbertG G S} {c : ℂ} (h : kOp hk hC v = c • v) : ∀ n, kOp (kit_meas hk n) (kit_bdd hC n) v = c ^ (n + 1) • v
  | 0 => by
    rw [kOp_congr (show kit k 0 = k from rfl) (kit_meas hk 0) hk (kit_bdd hC 0) hC, h, zero_add, pow_one]
  | n + 1 => by
    have e := kOp_comp hk (kit_meas hk n) hC (kit_bdd hC n)
    have e2 : kOp (kit_meas hk (n + 1)) (kit_bdd hC (n + 1)) = kOp (measurable_kcomp hk (kit_meas hk n)) (abs_kcomp_le hC (kit_bdd hC n)) := kOp_congr rfl _ _ _ _
    rw [e2, ← e]
    show kOp hk hC (kOp (kit_meas hk n) (kit_bdd hC n) v) = _
    rw [kit_eigen h n, map_smul, h, smul_smul, ← pow_succ]

include hk hC in
lemma kit_dia (sy : ∀ x y, k (x, y) = k (y, x)) (m : ℕ) :
    ∫ x, ∫ y, k (x, y) * kit k m (x, y) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) = ∫ a, kit k (m + 1) (a, a) ∂(sHaarG G (S := S)) := by
  have hint : Integrable (Function.uncurry fun a c : SConfigG G S => k (a, c) * kit k m (c, a)) ((sHaarG G (S := S)).prod (sHaarG G (S := S))) := by
    refine Integrable.of_bound (hk.mul ((kit_meas hk m).comp measurable_swap)).aestronglyMeasurable (C * C ^ (m + 1)) (Eventually.of_forall fun p => ?_)
    show ‖k (p.1, p.2) * kit k m (p.2, p.1)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC _) (kit_bdd hC m _) (abs_nonneg _) ((abs_nonneg _).trans (hC p))
  have h := integral_integral_swap hint
  refine Eq.trans ?_ h.symm
  exact integral_congr_ae (Eventually.of_forall fun c => integral_congr_ae (Eventually.of_forall fun a => by simp only; rw [sy c a]))

/-- **The trace formula.** -/
theorem spectrum (sy : ∀ x y, k (x, y) = k (y, x)) (cpt : IsCompactOperator (kOp hk hC)) (psd : (kOp hk hC).IsPositive) {c : ℝ} (c0 : 0 < c) (lo : ∀ p, c ≤ k p) :
    ∃ (ι : Type) (μ : ι → ℝ) (j : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j) ∧ 0 < μ j ∧ ∀ m : ℕ, HasSum (fun i => μ i ^ (m + 2)) (∫ a, kit k (m + 1) (a, a) ∂(sHaarG G (S := S))) := by
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis (kOp hk hC) cpt psd
  have tr : ∀ m : ℕ, HasSum (fun i => μ i ^ (m + 2)) (∫ a, kit k (m + 1) (a, a) ∂(sHaarG G (S := S))) := fun m => by
    have hs := hasSum_inner_kOp b hk (kit_meas hk m) hC (kit_bdd hC m)
    rw [kit_dia hk hC sy m] at hs
    have e : (fun i => inner ℂ (kOp hk hC (b i)) (kOp (kit_meas hk m) (kit_bdd hC m) (b i))) = fun i => ((μ i ^ (m + 2) : ℝ) : ℂ) := by
      funext i
      have hn : inner ℂ (b i) (b i) = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
      rw [kit_eigen hk hC (hb i) m, hb i, inner_smul_left, inner_smul_right, hn, Complex.conj_ofReal]
      push_cast; ring
    rw [e] at hs
    exact Complex.hasSum_ofReal.1 hs
  have pos : 0 < ∫ a, kit k 1 (a, a) ∂(sHaarG G (S := S)) := by
    rw [← kit_dia hk hC sy 0]
    have i1 : ∀ x : SConfigG G S, Integrable (fun y => k (x, y) * kit k 0 (x, y)) (sHaarG G (S := S)) := fun x =>
      Integrable.of_bound ((hk.comp measurable_prodMk_left).mul (hk.comp measurable_prodMk_left)).aestronglyMeasurable (C * C) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC (x, y))))
    have r : ∀ x : SConfigG G S, c * c ≤ ∫ y, k (x, y) * kit k 0 (x, y) ∂(sHaarG G (S := S)) := fun x => by
      have := integral_mono (integrable_const (c * c)) (i1 x) fun y => mul_le_mul (lo (x, y)) (lo (x, y)) c0.le (c0.le.trans (lo _))
      simpa using this
    have i2 : Integrable (fun x => ∫ y, k (x, y) * kit k 0 (x, y) ∂(sHaarG G (S := S))) (sHaarG G (S := S)) := by
      have m : Measurable fun p : SConfigG G S × SConfigG G S => k p * kit k 0 p := hk.mul hk
      refine Integrable.of_bound (m.stronglyMeasurable.integral_prod_right' (ν := sHaarG G (S := S))).aestronglyMeasurable (C * C) (Eventually.of_forall fun x => ?_)
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => ?_)).trans_eq (by simp; rfl)
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC (x, y)))
    have := integral_mono (integrable_const (c * c)) i2 r
    have q : c * c ≤ ∫ x, ∫ y, k (x, y) * kit k 0 (x, y) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) := by simpa using this
    exact (mul_pos c0 c0).trans_le q
  have ne : kOp hk hC ≠ 0 := fun z => by
    have mz : ∀ i, μ i = 0 := fun i => le_antisymm (by simpa [z] using hle i) (h0 i)
    have t := tr 0
    have e : (fun i => μ i ^ (0 + 2)) = fun _ => (0 : ℝ) := funext fun i => by rw [mz i]; norm_num
    rw [e] at t
    exact pos.ne' (t.unique hasSum_zero)
  have : Nontrivial (SliceHilbertG G S) := by
    by_contra hh
    rw [not_nontrivial_iff_subsingleton] at hh
    exact ne (ContinuousLinearMap.ext fun x => Subsingleton.elim _ _)
  obtain ⟨v, v0, hv⟩ := exists_eigenvector_norm cpt psd ne
  obtain ⟨j, hj⟩ := YangMillsMassGap.EigenBasis.exists_index_of_eigen _ psd.isSymmetric b μ hb v0 hv
  exact ⟨ι, μ, j, h0, fun i => hj ▸ hle i, hj ▸ norm_pos_iff.2 ne, tr⟩
end Generic

section Weight
variable (s : C(SConfigG G S, ℝ))

/-- One step with the weight. -/
def kw (β : ℝ) (p : SConfigG G S × SConfigG G S) : ℝ := s p.1 * kernel β p.1 p.2 * s p.2

variable (hβ : 0 ≤ β)

include hβ in
lemma kw_cont : Continuous (kw s β) := ((s.continuous.comp continuous_fst).mul (continuous_kernel hβ)).mul (s.continuous.comp continuous_snd)

/-- Multiplication by the weight. -/
lemma mul_mem (f : SliceHilbertG G S) : MemLp (fun V => (s V : ℂ) * f V) 2 (sHaarG G (S := S)) :=
  (Lp.memLp f).of_le_mul ((Complex.continuous_ofReal.comp s.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (c := ‖s‖) (Eventually.of_forall fun V => by
    rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (s.norm_coe_le_norm V) (norm_nonneg _))

def M (f : SliceHilbertG G S) : SliceHilbertG G S := (mul_mem s f).toLp _

lemma M_coe (f : SliceHilbertG G S) : ⇑(M s f) =ᵐ[sHaarG G (S := S)] fun V => (s V : ℂ) * f V := (mul_mem s f).coeFn_toLp

include hβ in
lemma kw_inner {C : ℝ} (hC : ∀ p, |kw s β p| ≤ C) (f g : SliceHilbertG G S) :
    inner ℂ f (kOp (kw_cont s hβ).measurable hC g) = inner ℂ (M s f) (transferOpG G hβ (M s g)) := by
  rw [transferOp_eq_kOp, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kOp (kw_cont s hβ).measurable hC g, coeFn_kOp (measurable_kernel β) (fun p : SConfigG G S × SConfigG G S => abs_kernel_le hβ p.1 p.2) (M s g), M_coe s f] with x a b c
  rw [a, b, c]
  have e : applyK (kw s β) g x = (s x : ℂ) * applyK (fun p => kernel β p.1 p.2) (M s g) x := by
    unfold applyK
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [M_coe s g] with y hy
    rw [hy]; unfold kw; push_cast; ring
  rw [e]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

include hβ in
lemma kw_pos {C : ℝ} (hC : ∀ p, |kw s β p| ≤ C) : (kOp (kw_cont s hβ).measurable hC).IsPositive := by
  have P := transferOp_isPositive (G := G) (S := S) hβ
  refine ⟨fun f g => ?_, fun f => ?_⟩
  · have a : inner ℂ (kOp (kw_cont s hβ).measurable hC f) g = inner ℂ (transferOpG G hβ (M s f)) (M s g) := by
      rw [← inner_conj_symm, kw_inner s hβ hC, inner_conj_symm]
    exact a.trans ((P.isSymmetric (M s f) (M s g)).trans (kw_inner s hβ hC f g).symm)
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm, kw_inner s hβ hC, inner_re_symm]
    have := P.2 (M s f)
    rwa [ContinuousLinearMap.reApplyInnerSelf_apply] at this

/-- An operator with a continuous kernel is compact. -/
lemma cont_compact {k : SConfigG G S × SConfigG G S → ℝ} (hk : Continuous k) {C : ℝ} (hC : ∀ p, |k p| ≤ C) : IsCompactOperator (kOp hk.measurable hC) := by
  choose g hg using fun n : ℕ => ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints (sepAlgG (G := G) (S := S)) sepAlg_separatesPoints k hk (1 / ((n : ℝ) + 1)) (by positivity)
  have lim : Tendsto (fun n => kOpC (g n : C(SConfigG G S × SConfigG G S, ℝ))) atTop (nhds (kOp hk.measurable hC)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    exact norm_kOp_sub_le _ _ _ _ fun p => (hg n p).le
  exact isCompactOperator_of_tendsto lim (Eventually.of_forall fun n => isCompactOperator_kOpC_of_mem (g n).2)

include hβ in
/-- **The spectrum with a positive weight.** -/
theorem weighted (spos : ∀ V, 0 < s V) : ∃ (ι : Type) (μ : ι → ℝ) (j : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j) ∧ 0 < μ j ∧
    ∀ m : ℕ, HasSum (fun i => μ i ^ (m + 2)) (∫ a, kit (kw s β) (m + 1) (a, a) ∂(sHaarG G (S := S))) := by
  have kc := kw_cont s hβ
  obtain ⟨C, hC⟩ := (isCompact_range kc).isBounded.exists_norm_le
  have hC' : ∀ p, |kw s β p| ≤ C := fun p => hC _ ⟨p, rfl⟩
  obtain ⟨p0, -, hp0⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set (SConfigG G S × SConfigG G S))) ⟨(fun _ => 1, fun _ => 1), trivial⟩ kc.continuousOn
  exact spectrum kc.measurable hC' (fun x y => by unfold kw; simp only; rw [kernel_symm]; ring) (cont_compact kc hC') (kw_pos s hβ hC')
    (c := kw s β p0) (mul_pos (mul_pos (spos _) (kernel_pos hβ _ _)) (spos _)) fun p => hp0 (Set.mem_univ p)

include hβ in
/-- The iterated kernel with the weight is the chain with the weight at each slice. -/
lemma kit_wk (n : ℕ) : ∀ a b : SConfigG G S, kit (kw s β) n (a, b) = s a * wk β n (fun _ V => s V ^ 2) a b * s b := by
  induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    intro a b
    have e : kit (kw s β) (n + 1) (a, b) = ∫ c, kw s β (a, c) * kit (kw s β) n (c, b) ∂(sHaarG G (S := S)) := rfl
    have e2 : wk β (n + 1) (fun _ V => s V ^ 2) a b = ∫ c, kernel β a c * s c ^ 2 * wk β n (fun _ V => s V ^ 2) c b ∂(sHaarG G (S := S)) := rfl
    rw [e, e2, mul_comm (s a), mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    simp only
    rw [ih]; unfold kw; simp only; ring
end Weight

end YMGap.Across
end
#print axioms YMGap.Across.weighted
#print axioms YMGap.Across.kit_wk

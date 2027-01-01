import YMGap.Patches

/-! # The patch inequality for weakly coupled blocks

If the weight of each box varies by a factor close to one, the averages over two boxes nearly commute, and the sum of the fluctuations over any set of boxes
is bounded below. -/

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxDecay YMGap.Crude
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Near
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {β : Type*} [Fintype β] [DecidableEq β] (B D : β → Set ι)
  (u t : β → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ (b : β) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))
  {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hη : ∀ b U V, u b U ≤ (1 + η) * u b V)

/-- The absolute value. -/
def ab (f : C(ι → X, ℂ)) : C(ι → X, ℂ) := ⟨fun U => ((‖f U‖ : ℝ) : ℂ), by fun_prop⟩

lemma J_ab (f : C(ι → X, ℂ)) : ‖J μ (ab f)‖ = ‖J μ f‖ := by
  have : ‖J μ (ab f)‖ ^ 2 = ‖J μ f‖ ^ 2 := by
    rw [J_norm, J_norm]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change ‖((‖f U‖ : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, norm_norm]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma J_mono {f h : C(ι → X, ℂ)} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ U, ‖f U‖ ≤ c * ‖h U‖) : ‖J μ f‖ ≤ c * ‖J μ h‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, J_norm, J_norm, ← integral_const_mul]
  refine integral_mono (int_cont _ (by fun_prop)) (int_cont _ (by fun_prop)) fun U => ?_
  change ‖f U‖ ^ 2 ≤ c ^ 2 * ‖h U‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf U) 2

lemma P_apply (b : β) (f : C(ι → X, ℂ)) (U : ι → X) : P m B b f U = ∫ V, f (gl (B b) U V) ∂(Measure.pi fun _ : ι => m) := by
  have t1 : tot m (B b) (1 : C(ι → X, ℝ)) U = 1 := by unfold tot; simp
  refine (avg_apply m (B b) 1 (fun _ => one_pos) f U).trans ?_
  rw [t1]
  simp

include h0 hη in
/-- The two averages are close at each point. -/
lemma close_pt (b : β) (f : C(ι → X, ℂ)) (U : ι → X) :
    ‖(E m B u hu b f - P m B b f) U‖ ≤ η * (1 + η) * ‖E m B u hu b (ab f) U‖ := by
  let π := Measure.pi fun _ : ι => m
  let T := tot m (B b) (u b) U
  let k : (ι → X) → ℝ := fun V => u b (gl (B b) U V)
  have hg : Continuous fun V : ι → X => gl (B b) U V := (gl_cont (B b)).comp (Continuous.prodMk continuous_const continuous_id)
  have kc : Continuous k := (u b).continuous.comp hg
  have T0 : 0 < T := tot_pos m (B b) (u b) (hu b) U
  have hT : T = ∫ V, k V ∂π := rfl
  have up : ∀ V, k V ≤ (1 + η) * T := fun V => by
    rw [hT, ← integral_const_mul]
    have : ∫ _ : ι → X, k V ∂π = k V := by simp
    rw [← this]
    exact integral_mono (integrable_const _) (int_cont _ (by fun_prop)) fun W => hη b _ _
  have lo : ∀ V, T ≤ (1 + η) * k V := fun V => by
    have : ∫ _ : ι → X, (1 + η) * k V ∂π = (1 + η) * k V := by simp
    rw [hT, ← this]
    exact integral_mono (int_cont _ kc) (integrable_const _) fun W => hη b _ _
  let G : ℝ := ∫ V, ‖f (gl (B b) U V)‖ ∂π
  have G0 : 0 ≤ G := integral_nonneg fun V => norm_nonneg _
  have e1 : (E m B u hu b f - P m B b f) U = ∫ V, f (gl (B b) U V) * ((k V / T - 1 : ℝ) : ℂ) ∂π := by
    change E m B u hu b f U - P m B b f U = _
    rw [P_apply, avg_apply, ← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      simp only [k, T]
      push_cast
      ring
    · exact int_cont _ (continuous_const.mul ((f.continuous.comp hg).mul (Complex.continuous_ofReal.comp kc)))
    · exact int_cont _ (f.continuous.comp hg)
  have e2 : ‖(E m B u hu b f - P m B b f) U‖ ≤ η * G := by
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [show η * G = ∫ V, η * ‖f (gl (B b) U V)‖ ∂π from (integral_const_mul _ _).symm]
    refine integral_mono (int_cont _ ?_) (int_cont _ ?_) fun V => ?_
    · exact ((f.continuous.comp hg).mul (Complex.continuous_ofReal.comp ((kc.div_const _).sub continuous_const))).norm
    · exact continuous_const.mul (f.continuous.comp hg).norm
    · change ‖f (gl (B b) U V) * ((k V / T - 1 : ℝ) : ℂ)‖ ≤ η * ‖f (gl (B b) U V)‖
      rw [norm_mul, Complex.norm_real, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_le]
      have h2 : k V / T ≤ 1 + η := (div_le_iff₀ T0).2 (up V)
      have h3 : 1 - η ≤ k V / T := by
        rw [le_div_iff₀ T0]
        have := lo V
        have k0 : 0 < k V := hu b _
        rcases le_or_gt η 1 with h | h
        · nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h), mul_nonneg (sq_nonneg η) k0.le]
        · nlinarith
      constructor <;> linarith
  have e3 : E m B u hu b (ab f) U = ((T⁻¹ * ∫ V, ‖f (gl (B b) U V)‖ * k V ∂π : ℝ) : ℂ) := by
    rw [avg_apply, Complex.ofReal_mul, Complex.ofReal_inv, ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    change ((‖f (gl (B b) U V)‖ : ℝ) : ℂ) * (k V : ℂ) = _
    push_cast; rfl
  have e4 : G ≤ (1 + η) * (T⁻¹ * ∫ V, ‖f (gl (B b) U V)‖ * k V ∂π) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (int_cont _ (f.continuous.comp hg).norm) (int_cont _ ?_) fun V => ?_
    · exact continuous_const.mul (continuous_const.mul ((f.continuous.comp hg).norm.mul kc))
    · change ‖f (gl (B b) U V)‖ ≤ (1 + η) * (T⁻¹ * (‖f (gl (B b) U V)‖ * k V))
      have : 1 ≤ (1 + η) * (T⁻¹ * k V) := by
        rw [← mul_assoc, mul_comm (1 + η), mul_assoc, inv_mul_eq_div, le_div_iff₀ T0, one_mul]; exact lo V
      nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg (f (gl (B b) U V)))]
  have e5 : 0 ≤ T⁻¹ * ∫ V, ‖f (gl (B b) U V)‖ * k V ∂π :=
    mul_nonneg (inv_nonneg.2 T0.le) (integral_nonneg fun V => mul_nonneg (norm_nonneg _) (hu b _).le)
  rw [e3, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg e5]
  exact e2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e4 h0)

section Norms
include ht hμ h0 h1 hη

lemma close (b : β) (f : C(ι → X, ℂ)) : ‖J μ (E m B u hu b f - P m B b f)‖ ≤ 2 * η * ‖J μ f‖ := by
  refine (J_mono μ (by positivity) (close_pt m B u hu h0 hη b f)).trans ?_
  have := contr (J μ) (E m B u hu) (symm m B u t hu ht μ hμ) (fun b f => avg_idem m (B b) (u b) (hu b) f) b (ab f)
  rw [J_ab] at this
  have h2 : η * (1 + η) ≤ 2 * η := by nlinarith
  exact mul_le_mul h2 this (norm_nonneg _) (by positivity)

include hu in
lemma P_le (b : β) (f : C(ι → X, ℂ)) : ‖J μ (P m B b f)‖ ≤ 3 * ‖J μ f‖ := by
  have e : P m B b f = E m B u hu b f - (E m B u hu b f - P m B b f) := by abel
  rw [e, map_sub]
  have a1 := contr (J μ) (E m B u hu) (symm m B u t hu ht μ hμ) (fun b f => avg_idem m (B b) (u b) (hu b) f) b f
  have a2 := close m B u t hu ht μ hμ h0 h1 hη b f
  have a3 : 2 * η * ‖J μ f‖ ≤ 2 * ‖J μ f‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith)

end Norms

variable (w : C(ι → X, ℝ)) (hw : ∀ U, 0 < w U) (hμw : ∀ F : C(ι → X, ℂ), ∫ U, F U ∂μ = ∫ U, F U * (w U : ℂ) ∂(Measure.pi fun _ : ι => m))

include hμw in
/-- The product averages commute. -/
lemma P_comm (a b : β) (f : C(ι → X, ℂ)) : J μ (P m B a (P m B b f)) = J μ (P m B b (P m B a f)) := by
  let π := Measure.pi fun _ : ι => m
  have h := comm m B (fun _ => ∅) (fun _ => 1) (fun _ => 1) (fun _ _ => one_pos) (fun _ => one_dep _) (fun _ => one_dep _) π (pi_one m) a b
    (by rintro (⟨e, h, -⟩ | ⟨e, h, -⟩) <;> exact h) f
  set z := P m B a (P m B b f) - P m B b (P m B a f) with hz
  have h2 : ‖J π z‖ ^ 2 = 0 := by
    rw [hz, map_sub, sub_eq_zero.2 h, norm_zero]; norm_num
  rw [J_norm] at h2
  have h3 : ∀ᵐ U ∂π, z U = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg ‖z U‖) (int_cont _ (by fun_prop))).1 h2
    filter_upwards [this] with U hU
    simpa using hU
  have h4 : ‖J μ z‖ ^ 2 = 0 := by
    rw [sq_w m μ w hμw]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3] with U hU
    simp [hU]
  rw [← sub_eq_zero, ← map_sub]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

include ht hμ h0 h1 hη hμw in
/-- **Two averages nearly commute**, with an error measured by the fluctuations over the two boxes. -/
lemma commutator (a b : β) (f : C(ι → X, ℂ)) :
    ‖J μ (E m B u hu b (E m B u hu a f) - E m B u hu a (E m B u hu b f))‖ ≤
      16 * η * (4 * ‖J μ (f - E m B u hu a f)‖ + 12 * ‖J μ (f - E m B u hu b f)‖) := by
  have cE : ∀ b f, ‖J μ (E m B u hu b f)‖ ≤ ‖J μ f‖ :=
    contr (J μ) (E m B u hu) (symm m B u t hu ht μ hμ) (fun b f => avg_idem m (B b) (u b) (hu b) f)
  have cP := P_le m B u t hu ht μ hμ h0 h1 hη
  have cl := close m B u t hu ht μ hμ h0 h1 hη
  have z0 : ∀ b x y, J μ x = J μ y → J μ (E m B u hu b x) = J μ (E m B u hu b y) := fun b x y h => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have := cE b (x - y)
    rw [map_sub (J μ) x y, h, sub_self, norm_zero] at this
    exact norm_le_zero_iff.1 this
  set q := P m B a (P m B b f) with hq
  set k := f - q with hk
  have qa : E m B u hu a q = q := avg_off m (B a) (u a) (hu a) (Eoff m B (fun _ => 1) (fun _ _ => one_pos) a _)
  have qb : J μ (E m B u hu b q) = J μ q := by
    have h2 := P_comm m B μ w hμw a b f
    rw [z0 b _ _ h2, h2]
    congr 1
    exact avg_off m (B b) (u b) (hu b) (Eoff m B (fun _ => 1) (fun _ _ => one_pos) b _)
  have c0 : J μ (E m B u hu b (E m B u hu a q) - E m B u hu a (E m B u hu b q)) = 0 := by
    rw [map_sub, qa, z0 a _ _ qb, qa, qb, sub_self]
  have kn : ‖J μ k‖ ≤ 4 * ‖J μ (f - E m B u hu a f)‖ + 12 * ‖J μ (f - E m B u hu b f)‖ := by
    have one : ∀ b, ‖J μ (f - P m B b f)‖ ≤ 4 * ‖J μ (f - E m B u hu b f)‖ := fun b => by
      have e : f - P m B b f = (f - E m B u hu b f) - P m B b (f - E m B u hu b f) := by
        rw [map_sub, show P m B b (E m B u hu b f) = E m B u hu b f from avg_off m (B b) _ _ (Eoff m B u hu b f)]; abel
      rw [e, map_sub]
      exact (norm_sub_le _ _).trans (by linarith [cP b (f - E m B u hu b f)])
    have e : k = (f - P m B a f) + P m B a (f - P m B b f) := by rw [hk, hq, map_sub]; abel
    rw [e, map_add]
    exact (norm_add_le _ _).trans (by linarith [one a, one b, cP a (f - P m B b f)])
  have ek : E m B u hu b (E m B u hu a f) - E m B u hu a (E m B u hu b f) =
      (E m B u hu b (E m B u hu a k) - E m B u hu a (E m B u hu b k)) + (E m B u hu b (E m B u hu a q) - E m B u hu a (E m B u hu b q)) := by
    simp only [hk, map_sub]; abel
  rw [ek, map_add, c0, add_zero]
  have e5 : J μ (E m B u hu b (E m B u hu a k) - E m B u hu a (E m B u hu b k)) =
      J μ (E m B u hu b (E m B u hu a k) - P m B b (E m B u hu a k)) + J μ (P m B b (E m B u hu a k - P m B a k)) -
      (J μ (E m B u hu a (E m B u hu b k) - P m B a (E m B u hu b k)) + J μ (P m B a (E m B u hu b k - P m B b k))) := by
    have := P_comm m B μ w hμw a b k
    simp only [map_sub]
    rw [this]; abel
  rw [e5]
  have n0 : ∀ x y : Lp ℂ 2 μ, ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le
  have b1 : ∀ a b, ‖J μ (E m B u hu b (E m B u hu a k) - P m B b (E m B u hu a k))‖ ≤ 2 * η * ‖J μ k‖ := fun a b =>
    (cl b _).trans (mul_le_mul_of_nonneg_left (cE a k) (by positivity))
  have b2 : ∀ a b, ‖J μ (P m B b (E m B u hu a k - P m B a k))‖ ≤ 6 * η * ‖J μ k‖ := fun a b =>
    (cP b _).trans (by linarith [cl a k])
  refine (norm_sub_le _ _).trans (((add_le_add (n0 _ _) (n0 _ _)).trans ?_).trans (mul_le_mul_of_nonneg_left kn (by positivity)))
  linarith [b1 a b, b2 a b, b1 b a, b2 b a]

include ht hμ h0 h1 hη hμw in
/-- Fluctuations over two boxes are nearly nonnegatively correlated. -/
lemma pair (a b : β) (f : C(ι → X, ℂ)) :
    -(224 * η * (‖J μ (f - E m B u hu a f)‖ ^ 2 + ‖J μ (f - E m B u hu b f)‖ ^ 2)) ≤
      (⟪J μ (f - E m B u hu a f), J μ (f - E m B u hu b f)⟫_ℂ).re := by
  have hs := symm m B u t hu ht μ hμ
  have hi : ∀ b f, E m B u hu b (E m B u hu b f) = E m B u hu b f := fun b f => avg_idem m (B b) (u b) (hu b) f
  have hc := commutator m B u t hu ht μ hμ h0 h1 hη w hμw a b f
  set g := f - E m B u hu b f with hg
  set h := f - E m B u hu a f with hh
  set c := E m B u hu b (E m B u hu a f) - E m B u hu a (E m B u hu b f) with hcc
  have e1 : h - E m B u hu b h = (g - E m B u hu a g) + c := by simp only [hg, hh, hcc, map_sub]; abel
  have e2 : ⟪J μ h, J μ g⟫_ℂ = ⟪J μ (h - E m B u hu b h), J μ g⟫_ℂ := Patch.inn (J μ) (E m B u hu) hs hi b h f
  have e3 : ⟪J μ g, J μ (g - E m B u hu a g)⟫_ℂ = ⟪J μ (g - E m B u hu a g), J μ (g - E m B u hu a g)⟫_ℂ :=
    Patch.inn (J μ) (E m B u hu) hs hi a g g
  rw [e2, e1, map_add, inner_add_left, Complex.add_re, ← inner_conj_symm (J μ (g - E m B u hu a g)), e3, Complex.conj_re, Patch.self_re]
  have e4 : |(⟪J μ c, J μ g⟫_ℂ).re| ≤ ‖J μ c‖ * ‖J μ g‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have e5 := neg_abs_le (⟪J μ c, J μ g⟫_ℂ).re
  have e6 := mul_le_mul_of_nonneg_right hc (norm_nonneg (J μ g))
  have e7 : (4 * ‖J μ h‖ + 12 * ‖J μ g‖) * ‖J μ g‖ ≤ 14 * (‖J μ h‖ ^ 2 + ‖J μ g‖ ^ 2) := by
    nlinarith [sq_nonneg (‖J μ h‖ - ‖J μ g‖), sq_nonneg ‖J μ h‖]
  have e8 := mul_le_mul_of_nonneg_left e7 (by positivity : 0 ≤ 16 * η)
  nlinarith [sq_nonneg ‖J μ (g - E m B u hu a g)‖]

include huD ht hμ h0 h1 hη hμw in
open Classical in
/-- **Any set of boxes passes**, when the weights vary little. -/
theorem every_patch {G : ℕ} (hG : ∀ b, (Finset.univ.filter fun a => R B D a b).card ≤ G) (A : Finset β) (f : C(ι → X, ℂ)) :
    (1 - 448 * η * G) * ∑ b ∈ A, ‖J μ (f - E m B u hu b f)‖ ^ 2 ≤ ‖∑ b ∈ A, J μ (f - E m B u hu b f)‖ ^ 2 := by
  let x : β → Lp ℂ 2 μ := fun b => J μ (f - E m B u hu b f)
  have pt : ∀ b v, (if b = v then ‖x b‖ ^ 2 else 0) - (if R B D b v then 224 * η * (‖x b‖ ^ 2 + ‖x v‖ ^ 2) else 0) ≤ (⟪x b, x v⟫_ℂ).re := fun b v => by
    by_cases hbv : b = v
    · subst hbv
      rw [if_pos rfl, Patch.self_re]
      have : 0 ≤ (if R B D b b then 224 * η * (‖x b‖ ^ 2 + ‖x b‖ ^ 2) else 0) := by split_ifs <;> positivity
      linarith
    · rw [if_neg hbv, zero_sub]
      by_cases hr : R B D b v
      · rw [if_pos hr]; exact pair m B u t hu ht μ hμ h0 h1 hη w hμw b v f
      · rw [if_neg hr, neg_zero]; exact far_nonneg m B D u t hu huD ht μ hμ b v hr f
  have s1 : ∑ b ∈ A, ∑ v ∈ A, (if R B D b v then 224 * η * (‖x b‖ ^ 2 + ‖x v‖ ^ 2) else 0) ≤ 448 * η * G * ∑ b ∈ A, ‖x b‖ ^ 2 := by
    have c1 : ∀ b, ∑ v ∈ A, (if R B D b v then 224 * η * ‖x b‖ ^ 2 else 0) ≤ 224 * η * G * ‖x b‖ ^ 2 := fun b => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : ((A.filter fun v => R B D b v).card : ℝ) ≤ G := by
        refine Nat.cast_le.2 ((Finset.card_le_card fun v hv => ?_).trans (hG b))
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, R_symm B D _ _ (Finset.mem_filter.1 hv).2⟩
      have p : 0 ≤ 224 * η * ‖x b‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this p]
    have c2 : ∀ b v, (if R B D b v then 224 * η * (‖x b‖ ^ 2 + ‖x v‖ ^ 2) else 0) =
        (if R B D b v then 224 * η * ‖x b‖ ^ 2 else 0) + (if R B D v b then 224 * η * ‖x v‖ ^ 2 else 0) := fun b v => by
      by_cases h : R B D b v
      · rw [if_pos h, if_pos h, if_pos (R_symm B D _ _ h)]; ring
      · rw [if_neg h, if_neg h, if_neg fun h' => h (R_symm B D _ _ h'), add_zero]
    simp_rw [c2, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun b v => if R B D v b then 224 * η * ‖x v‖ ^ 2 else 0)]
    have c3 := Finset.sum_le_sum fun b (_ : b ∈ A) => c1 b
    rw [← Finset.mul_sum] at c3
    linarith
  have s2 : ∑ b ∈ A, ∑ v ∈ A, (if b = v then ‖x b‖ ^ 2 else 0) = ∑ b ∈ A, ‖x b‖ ^ 2 :=
    Finset.sum_congr rfl fun b hb => by rw [Finset.sum_ite_eq, if_pos hb]
  have s3 := Finset.sum_le_sum fun b (_ : b ∈ A) => Finset.sum_le_sum fun v (_ : v ∈ A) => pt b v
  simp_rw [Finset.sum_sub_distrib] at s3
  rw [s2, ← Patch.norm_sum_sq] at s3
  change _ * ∑ b ∈ A, ‖x b‖ ^ 2 ≤ ‖∑ b ∈ A, x b‖ ^ 2
  linarith

end YMGap.Near
end
#print axioms YMGap.Near.every_patch

import YMGap.LongTime
import YMGap.Stretch
import YMGap.HalfIff

/-! # From the patch inequality to the gap

The variance inequality on lattices that are long in time bounds all excited eigenvalues of the transfer matrix, with a rate per block that depends on
the block radius and the constant only. With a bound on one box number this gives the Clay problem. -/

open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter Function YMGap.BoxAvg YMGap.BoxDecay Syl
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped Topology InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Bridge
open YMGap.Stretch YMGap.LongTime YMGap.TwoTime

variable {d : ℕ} {G : UGroup d}

lemma factor_pos (R : ℕ) {K : ℝ} (hK : 0 < K) : 0 < factor R K ∧ factor R K < 1 := by
  unfold factor
  have : (0 : ℝ) < ((4 * R + 7) ^ 4 : ℕ) := by positivity
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

lemma stride_pos (R : ℕ) : 0 < stride R := by unfold stride; positivity

/-- The gap per block. -/
def rate (R : ℕ) (K : ℝ) : ℝ := -Real.log (Real.sqrt (factor R K)) / stride R

lemma rate_pos (R : ℕ) {K : ℝ} (hK : 0 < K) : 0 < rate R K := by
  have h := factor_pos R hK
  refine div_pos (neg_pos.2 (Real.log_neg (Real.sqrt_pos.2 h.1) ?_)) (by exact_mod_cast stride_pos R)
  rw [Real.sqrt_lt' one_pos]; simpa using h.2

section Slices
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

lemma slice_cont {n : ℕ} [NeZero n] (t : ZMod n) : Continuous fun U : GaugeConfig G (RTorus n S) => sliceV U t :=
  continuous_pi fun e => continuous_apply (⟨site t e.1, e.2.succ⟩ : Link (RTorus n S))

/-- A function of one time slice, as a function of all links. -/
def at' {n : ℕ} [NeZero n] (a : C(SConfigG G S, ℝ)) (t : ZMod n) : C(GaugeConfig G (RTorus n S), ℂ) :=
  ⟨fun U => (a (sliceV U t) : ℂ), Complex.continuous_ofReal.comp (a.continuous.comp (slice_cont t))⟩

lemma at_dep {n : ℕ} [NeZero n] (a : C(SConfigG G S, ℝ)) (t : ZMod n) : Dep {e | e.site.1 = t} (at' (G := G) a t) := fun U V h => by
  change (a (sliceV U t) : ℂ) = (a (sliceV V t) : ℂ)
  rw [show sliceV U t = sliceV V t from funext fun e => h _ rfl]

/-- The quotients of integrals are expectations. -/
lemma quot {β : ℝ} (hβ : 0 ≤ β) {a b : SConfigG G S → ℝ} (ha : Measurable a) (hb : Measurable b) {A B : ℝ} (hA : ∀ x, |a x| ≤ A) (hB : ∀ x, |b x| ≤ B)
    (n r : ℕ) : I β n r a b / I (G := G) (S := S) β n r 1 1 =
      ∫ U, a (sliceV U 0) * b (sliceV U ((n + 1 : ℕ) : ZMod (n + 1 + r + 1))) ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) S) β) := by
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus (n + 1 + r + 1) S) hβ
  have h1 := two_time (G := G) (S := S) hβ (a := 1) (b := 1) measurable_const measurable_const (A := 1) (B := 1) (fun _ => by simp) (fun _ => by simp) n r
  have z := partition_pos (G := G) (Site := RTorus (n + 1 + r + 1) S) hβ
  simp only [Pi.one_apply, mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
  have e1 : partitionG G (Site := RTorus (n + 1 + r + 1) S) β = I (G := G) (S := S) β n r 1 1 := by
    change 1 = _⁻¹ * I (G := G) (S := S) β n r 1 1 at h1
    field_simp at h1; exact h1
  rw [two_time hβ ha hb hA hB n r, ← e1, div_eq_inv_mul]; rfl

end Slices

variable {Q : Fin 3 → ℕ} [∀ k, NeZero (Q k)] {D : ℕ} [NeZero D]

/-- The variance inequality with one constant on lattices of one shape in space, for infinitely many lengths in time. -/
def LongVariance (G : UGroup d) (Q : Fin 3 → ℕ) [∀ k, NeZero (Q k)] (D : ℕ) [NeZero D] (β : ℝ) (R : ℕ) (K : ℝ) : Prop :=
  ∃ᶠ q : ℕ in atTop, Variance (Fin.cons (q + 1) Q) D G ((q + 1) * D) (fun k => Q k * D) β R K

lemma sides (q : ℕ) (i : Fin 4) : side ((q + 1) * D) (fun k => Q k * D) i = (Fin.cons (q + 1) Q : Fin 4 → ℕ) i * D := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- **The variance inequality bounds every excited eigenvalue.** -/
theorem excited_of_variance {β : ℝ} {hβ : 0 ≤ β} {R : ℕ} {K : ℝ} (hK : 0 < K) (hV : LongVariance G Q D β R K)
    (B : Basis G (fun k => Q k * D) hβ) {i : B.ι} (hi : i ≠ B.j) : B.μ i / B.μ B.j ≤ Real.exp (-(rate R K / D)) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hf := factor_pos R hK
  have hs := stride_pos R
  have key := excited_le B (θ := Real.sqrt (factor R K)) (Real.sqrt_nonneg _) (Q := stride R * D) (s := 0) (Nat.mul_pos hs hD) (fun a => by
    refine ⟨‖a‖ ^ 2, fun k => frequently_atTop.2 fun r0 => ?_⟩
    set n := k * (stride R * D) + 0 with hn
    obtain ⟨q, hq, hv⟩ := frequently_atTop.1 hV (r0 + 3 * n + 10)
    have big : r0 + 3 * n + 10 ≤ (q + 1) * D := by nlinarith
    obtain ⟨r, hr⟩ : ∃ r, n + 1 + r + 1 = (q + 1) * D := ⟨(q + 1) * D - (n + 2), by omega⟩
    refine ⟨r, by omega, ?_⟩
    have tr : ∀ (N M : ℕ) (_ : N = M) [NeZero N] [NeZero M], (∀ i, side M (fun k => Q k * D) i = (Fin.cons (q + 1) Q : Fin 4 → ℕ) i * D) →
        Variance (Fin.cons (q + 1) Q) D G M (fun k => Q k * D) β R K →
        (∀ i, side N (fun k => Q k * D) i = (Fin.cons (q + 1) Q : Fin 4 → ℕ) i * D) ∧ Variance (Fin.cons (q + 1) Q) D G N (fun k => Q k * D) β R K := by
      rintro N _ rfl _ _ h1 h2; exact ⟨h1, h2⟩
    obtain ⟨v1, v2⟩ := tr _ _ hr (sides q) hv
    have bd : ∀ x, |a x| ≤ ‖a‖ := fun x => by rw [← Real.norm_eq_abs]; exact a.norm_coe_le_norm x
    have b1 : ∀ x : SConfigG G (fun k => Q k * D), |(1 : SConfigG G (fun k => Q k * D) → ℝ) x| ≤ 1 := fun _ => by simp
    have m1 : Measurable (1 : SConfigG G (fun k => Q k * D) → ℝ) := measurable_const
    have ma := a.continuous.measurable
    rw [quot hβ ma ma bd bd, quot hβ ma m1 bd b1, quot hβ m1 ma b1 bd]
    simp only [Pi.one_apply, mul_one, one_mul]
    have sq : ∀ (t : ZMod (n + 1 + r + 1)) U, ‖at' (G := G) a t U‖ ^ 2 ≤ ‖a‖ ^ 2 := fun t U => by
      change ‖((a (sliceV U t) : ℝ) : ℂ)‖ ^ 2 ≤ _
      rw [Complex.norm_real]
      exact pow_le_pow_left₀ (norm_nonneg _) (a.norm_coe_le_norm _) 2
    have far : k * (stride R * D) < (((n + 1 : ℕ) : ZMod (n + 1 + r + 1)) - 0).valMinAbs.natAbs := by
      rw [sub_zero, ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]; omega
    have dec := slices_decay (Fin.cons (q + 1) Q) D v1 hD hβ hK.le v2 (sq_nonneg ‖a‖) (sq _) (sq _) (at_dep a ((n + 1 : ℕ) : ZMod (n + 1 + r + 1))) (at_dep a (0 : ZMod (n + 1 + r + 1))) far
    have c1 : ∫ U, at' (G := G) a ((n + 1 : ℕ) : ZMod (n + 1 + r + 1)) U * at' a (0 : ZMod (n + 1 + r + 1)) U ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) (fun k => Q k * D)) β) =
        ((∫ U, a (sliceV U 0) * a (sliceV U ((n + 1 : ℕ) : ZMod (n + 1 + r + 1))) ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) (fun k => Q k * D)) β) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      change ((a _ : ℝ) : ℂ) * ((a _ : ℝ) : ℂ) = _
      rw [mul_comm, ← Complex.ofReal_mul]
    have c2 : ∀ t : ZMod (n + 1 + r + 1), ∫ U, at' (G := G) a t U ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) (fun k => Q k * D)) β) =
        ((∫ U, a (sliceV U t) ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) (fun k => Q k * D)) β) : ℝ) : ℂ) := fun t => by
      rw [← integral_complex_ofReal]; rfl
    rw [c1, c2, c2, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at dec
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
    rw [← sq_abs, mul_pow, pow_right_comm (Real.sqrt (factor R K)) k 2, Real.sq_sqrt hf.1.le, show ∀ x y z : ℝ, x - y * z = x - z * y from fun x y z => by ring]
    exact dec) hi
  have x0 : 0 ≤ B.μ i / B.μ B.j := div_nonneg (B.nn i) B.top.le
  refine le_of_pow_le_pow_left₀ (Nat.mul_pos hs hD).ne' (Real.exp_pos _).le (key.trans_eq ?_)
  rw [← Real.exp_nat_mul]
  have hs0 : (stride R : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [show ((stride R * D : ℕ) : ℝ) * -(rate R K / D) = Real.log (Real.sqrt (factor R K)) by unfold rate; push_cast; field_simp]
  exact (Real.exp_log (Real.sqrt_pos.2 hf.1)).symm

/-- A bound on the excited eigenvalues is a gap in the sense of `Half`. -/
lemma gap_of_top {f : ℕ → ℝ} {ι : Type} {μ : ι → ℝ} {j : ι} (nn : ∀ i, 0 ≤ μ i) (top : 0 < μ j) (hs : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (f t)) {m : ℝ}
    (hr : ∀ i, i ≠ j → μ i / μ j ≤ Real.exp (-m)) : Half.Gap f m := by
  classical
  have r0 : ∀ i, 0 ≤ μ i / μ j := fun i => div_nonneg (nn i) top.le
  have hs' : ∀ t, 2 ≤ t → HasSum (fun i => (μ i / μ j) ^ t) (f t / μ j ^ t) := fun t ht => by simpa only [div_pow] using (hs t ht).div_const (μ j ^ t)
  have one : ∀ t, 2 ≤ t → 1 ≤ f t / μ j ^ t := fun t ht => by
    have := le_hasSum (hs' t ht) j (fun k _ => pow_nonneg (r0 k) _)
    rwa [div_self top.ne', one_pow] at this
  have fp : ∀ t, 2 ≤ t → 0 < f t := fun t ht => by
    have := lt_of_lt_of_le one_pos (one t ht)
    exact (div_pos_iff_of_pos_right (pow_pos top t)).1 this
  refine ⟨2 * Real.exp (m * 2) * (f 2 / μ j ^ 2), fun t h2 => ?_⟩
  set q := Real.exp (-(m * t)) * Real.exp (m * 2) with hq
  have hq0 : 0 < q := by positivity
  have h1 : f t / μ j ^ t ≤ q * (f 2 / μ j ^ 2) + 1 := by
    refine hasSum_le (fun i => ?_) (hs' t h2) (((hs' 2 le_rfl).mul_left q).add (hasSum_ite_eq j 1))
    by_cases hi : i = j
    · simp [hi, div_self top.ne', hq0.le]
    · simp only [hi, if_false, add_zero]
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h2
      have h3 : (μ i / μ j) ^ u ≤ q := by
        refine (pow_le_pow_left₀ (r0 i) (hr i hi) u).trans_eq ?_
        rw [← Real.exp_nat_mul, hq, ← Real.exp_add]; congr 1; push_cast; ring
      rw [pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (r0 i) 2)
  have e : Af f t = 2 * Real.log (f t / μ j ^ t) - Real.log (f (2 * t) / μ j ^ (2 * t)) := by
    rw [Af, Real.log_div (fp t h2).ne' (pow_pos top _).ne', Real.log_div (fp _ (by omega)).ne' (pow_pos top _).ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [e, show 2 * Real.exp (m * 2) * (f 2 / μ j ^ 2) * Real.exp (-(m * t)) = 2 * (q * (f 2 / μ j ^ 2)) by rw [hq]; ring]
  linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (one t h2)), Real.log_nonneg (one (2 * t) (by omega))]

/-- **The bridge.** The variance inequality on long lattices gives a gap, per lattice unit at least `rate R K / D`. -/
theorem gap_of_variance {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {K : ℝ} (hK : 0 < K) (hV : LongVariance G Q D β R K) :
    Half.Gap (fun t => ZqG G β (Fin.cons t fun k => Q k * D)) (rate R K / D) := by
  obtain ⟨B⟩ := exists_basis (G := G) (S := fun k => Q k * D) hβ
  refine gap_of_top B.nn B.top (fun t ht => ?_) fun i hi => excited_of_variance hK hV B hi
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  rw [← partition_rtorus_eq_Zq, partition_eq_trace (n := m + 1) hβ]
  exact B.sum m

open Classical in
/-- **The patch inequality with weights, on a stretched lattice.** See `Weight.WeightedOn`. -/
def WeightedOn (P : Fin 4 → ℕ) [∀ i, NeZero (P i)] (D : ℕ) (G : UGroup d) (n : ℕ) [NeZero n] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) (R N : ℕ) (δ : ℝ) : Prop :=
  ∃ (c : Grid P → Grid P → ℝ) (a δ' ε : ℝ), 0 < a ∧ (∀ s, (Finset.univ.filter fun b => c s b ≠ 0).card ≤ N) ∧ (∀ b, Weight.ovl c b b = a) ∧
    (∀ b, ∑ v ∈ Finset.univ.filter (fun v => b ≠ v ∧ BoxDecay.R (box (n := n) (S := S) P D R) (big P D R) b v), (a - Weight.ovl c b v) ≤ δ') ∧
    δ' / a + δ ≤ ε ∧ ∀ f : C(GaugeConfig G (RTorus n S), ℂ),
      ε * (a * ∑ b, ∫ U, ‖(f - avg (haarG G) (box P D R b) (wt β (box P D R b)) (fun _ => Real.exp_pos _) f) U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)) ≤
        ∑ s, ∫ U, ‖(∑ b, (c s b : ℂ) • (f - avg (haarG G) (box P D R b) (wt β (box P D R b)) (fun _ => Real.exp_pos _) f)) U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)

/-- Weighted patches give the variance inequality. -/
theorem variance_of_weighted (P : Fin 4 → ℕ) [∀ i, NeZero (P i)] {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (hs : ∀ i, side n S i = P i * D)
    {β : ℝ} (hβ : 0 ≤ β) {R N : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) (h : WeightedOn P D G n S β R N δ) : Variance P D G n S β R (2 / min δ 1) := by
  classical
  intro F F' hF'
  have hD : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  obtain ⟨c, a, d', ε, a0, -, ha, hd, he, hp⟩ := h
  have key := Weight.patch_variance (haarG G) (box P D R) (big P D R) (fun w => wt β (box P D R w)) (fun w => rest β (box P D R w))
    (fun w U => Real.exp_pos _) (wt_dep P D β R) (fun w => rest_dep β _) (ymMeasureG G (Site := RTorus n S) β) (fun w F => law_split hβ _ F)
    ⟨fun U => boltz β U / partitionG G (Site := RTorus n S) β, (continuous_boltz β).div_const _⟩
    (fun U => div_pos (Real.exp_pos _) (partition_pos hβ)) (law_int hβ) (cover P D hs hD hR) c a0 ha (fun b => by convert hd b) (ε := ε)
    (by rw [← div_lt_iff₀ a0]; linarith)
    (fun f => by
      simp_rw [← map_smul, ← map_sum, J_norm]
      exact hp f) F F' hF'
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => integral_nonneg fun U => sq_nonneg _))
  exact div_le_div_of_nonneg_left (by norm_num) (lt_min hδ one_pos) (min_le_min_right _ (by linarith))

variable {g : GaugeGroup}

instance (n : ℕ+) : NeZero (n : ℕ) := ⟨n.pos.ne'⟩

/-- **The long patch inequality**: for infinitely many periods and meshes there is a spatial box of side `4n = q D`, of bounded physical size, such that the weighted patch
inequality holds on lattices of this shape with infinitely many lengths in time, and 64 times the box number at `n`, plus 4, is at most the rate times the number of blocks in `n`.
Open at weak coupling. -/
def LongPatch (run : Construction g) : Prop :=
  ∃ (ell δ : ℝ) (R M : ℕ), 0 < ell ∧ 0 < δ ∧ 1 ≤ R ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ (n : ℕ) (q D : ℕ+), 128 ≤ n ∧ 4 * n = q * D ∧
    run.family.mesh N * (2 * n : ℕ) ≤ ell ∧
    (∃ᶠ t : ℕ in atTop, WeightedOn (Fin.cons (t + 1) fun _ : Fin 3 => (q : ℕ)) D (PublicBridge.toUGroup g) ((t + 1) * D) (fun _ => (q : ℕ) * D) (run.family.beta N p) R M δ) ∧
    64 * Level.number g (run.family.beta N p) n + 4 ≤ rate R (2 / min δ 1) / D * n

theorem box_of_long {B : Maxwell.Reference g} {run : Construction g} (hR : run.Realizes B) (h : LongPatch run) : Clay.BoxInequality run := by
  obtain ⟨ell, δ, R, M, hl, hδ, hR1, h⟩ := h
  refine ⟨ell, hl, h.mono fun p hp => hp.mono fun N ⟨n, q, D, h1, h2, h3, h4, h5⟩ => ⟨2 * n, by omega, h3, ?_⟩⟩
  have hβ := (SeedPublic.beta_pos hR.1 N p).le
  have hK : 0 < 2 / min δ 1 := div_pos two_pos (lt_min hδ one_pos)
  have gap := gap_of_variance (G := PublicBridge.toUGroup g) (Q := fun _ => (q : ℕ)) (D := D) hβ hK
    (h4.mono fun t ht => variance_of_weighted _ (sides t) hβ hR1 hδ ht)
  have e : (fun t => ZqG (PublicBridge.toUGroup g) (run.family.beta N p) (Fin.cons t fun _ : Fin 3 => (q : ℕ) * D)) = Half.column g (run.family.beta N p) n := by
    funext t
    unfold Half.column SylWilson.Zw
    congr 1
    rw [← h2]
    funext i; fin_cases i <;> rfl
  rw [e] at gap
  change Level.number g _ (2 * n) ≤ 0.058
  rw [Half.number_column]
  refine Half.passes (Half.column_spec g hβ (by omega)) gap (by omega) ?_
  linarith [Half.half_le g hβ (n := n) (by omega)]

/-- **Existence and the long patch inequality give the Clay problem.** Neither is proved here. -/
theorem clay_of_long (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧ LongPatch run) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, hR, hc⟩ := h g hg
    exact ⟨B, run, hR, box_of_long hR hc⟩

end YMGap.Bridge
end
#print axioms YMGap.Bridge.gap_of_variance
#print axioms YMGap.Bridge.clay_of_long

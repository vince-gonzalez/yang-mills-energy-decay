import YMGap.Damp
import YMGap.Bridge

/-! # Rows: the bridge with one-dimensional blocks

The box in space has a bounded physical size. So a block may be a whole slab in time, a *row*. The blocks are then arranged on a circle and not on a
four-dimensional grid. The hypothesis follows from the one for boxes, with a constant times the number of blocks in space (`rows_of_boxes`), and with the gentle
averages of `Damp` the rate is much better. -/

open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter Function YMGap.BoxAvg YMGap.BoxDecay Syl
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YMGap.BoxWilson (near near.add near.neg near.mono near_zero near_one abs_near near_abs)
open scoped Topology InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Rows
open YMGap.Stretch YMGap.LongTime YMGap.TwoTime YMGap.Bridge

variable {d : ℕ} {G : UGroup d} {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {p : ℕ} [NeZero p] (D : ℕ)

/-- The links whose time is within `h` of the block `w`. -/
def band (h : ℤ) (w : ZMod p) : Set (Link (RTorus n S)) := {e | near h (e.site.1 - ((w.val * D : ℕ) : ZMod n))}
/-- A row of half-width `R` blocks. -/
def row (R : ℕ) (w : ZMod p) : Set (Link (RTorus n S)) := band D ((R * D : ℕ) : ℤ) w
/-- The same, and one more layer. -/
def wide (R : ℕ) (w : ZMod p) : Set (Link (RTorus n S)) := band D ((R * D : ℕ) + 1 : ℤ) w

lemma row_wide (R : ℕ) (w : ZMod p) : row (n := n) (S := S) D R w ⊆ wide D R w := fun _ h => near.mono h (by omega)

lemma time_near {pl : Plaquette (RTorus n S)} {e e' : Link (RTorus n S)} (h : e ∈ links pl) (h' : e' ∈ links pl) : near 1 (e.site.1 - e'.site.1) :=
  links_near h h' 0

lemma wt_dep (β : ℝ) (R : ℕ) (w : ZMod p) : Dep (wide D R w) (wt (G := G) (n := n) (S := S) β (row D R w)) := fun U V h => by
  classical
  change Real.exp _ = Real.exp _
  congr 3
  refine Finset.sum_congr rfl fun pl hp => term_dep pl U V fun e he => h e ?_
  obtain ⟨e', h1, h2⟩ := (Finset.mem_filter.1 hp).2
  have := (time_near he h1).add (show near _ _ from h2)
  rw [sub_add_sub_cancel] at this
  exact this.mono (by omega)

open Classical in
/-- Each row feels at most `4 R + 3` rows. -/
lemma degree (hs : n = p * D) (hD : 1 ≤ D) (R : ℕ) (w : ZMod p) :
    (Finset.univ.filter fun a => BoxDecay.R (row (n := n) (S := S) D R) (wide D R) a w).card ≤ 4 * R + 3 := by
  let I : Finset (ZMod p) := (Finset.Icc (-(2 * R + 1 : ℤ)) (2 * R + 1)).image fun j : ℤ => w + (j : ZMod p)
  have hI : I.card ≤ 4 * R + 3 := Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
  have hD0 : (1 : ℤ) ≤ D := by exact_mod_cast hD
  refine (Finset.card_le_card fun w' hw => ?_).trans hI
  have n1 : near ((R * D : ℕ) + 1 + (R * D : ℕ) : ℤ) (((w'.val * D : ℕ) : ZMod n) - ((w.val * D : ℕ) : ZMod n)) := by
    rcases (Finset.mem_filter.1 hw).2 with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · have := (near.neg h1).add (show near _ _ from h2)
      rwa [neg_sub, sub_add_sub_cancel] at this
    · have := (show near _ _ from h1).add (near.neg h2)
      rw [neg_sub] at this
      convert this using 1; ring
  obtain ⟨j, hj, e⟩ := n1
  have e2 : ((((w'.val * D : ℕ) : ℤ) - ((w.val * D : ℕ) : ℤ) - j : ℤ) : ZMod n) = 0 := by
    push_cast at e ⊢; rw [e, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e2
  have hs' : (n : ℤ) = p * D := by exact_mod_cast hs
  rw [hs'] at hc
  push_cast at hc
  have e3 : j = D * ((w'.val : ℤ) - w.val - p * c) := by linarith
  set z : ℤ := (w'.val : ℤ) - w.val - p * c with hz
  have b1 : |z| ≤ 2 * R + 1 := by
    rw [e3, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ D)] at hj
    push_cast at hj
    by_contra h
    have : (2 * R + 2 : ℤ) ≤ |z| := by omega
    nlinarith
  refine Finset.mem_image.2 ⟨z, Finset.mem_Icc.2 (abs_le.1 b1), ?_⟩
  rw [hz]
  push_cast
  rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

/-- The rows cover the lattice. -/
lemma cover (hs : n = p * D) (hD : 1 ≤ D) {R : ℕ} (hR : 1 ≤ R) (e : Link (RTorus n S)) : ∃ w : ZMod p, e ∈ row D R w := by
  refine ⟨((e.site.1.val / D : ℕ) : ZMod p), ((e.site.1.val % D : ℕ) : ℤ), ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.mod_lt e.site.1.val hD).le.trans (Nat.le_mul_of_pos_left _ hR)
  · have h1 : e.site.1.val / D < p := by
      rw [Nat.div_lt_iff_lt_mul hD, ← hs]; exact ZMod.val_lt _
    have h2 : e.site.1 = ((e.site.1.val / D * D : ℕ) : ZMod n) + ((e.site.1.val % D : ℕ) : ZMod n) := by
      rw [← Nat.cast_add, mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Int.cast_natCast]
    nth_rw 1 [h2]; ring

/-- **The variance inequality for rows.** -/
def RowVariance (p : ℕ) [NeZero p] (D : ℕ) (G : UGroup d) (n : ℕ) [NeZero n] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) (R : ℕ) (K : ℝ) : Prop :=
  ∀ (F : C(GaugeConfig G (RTorus n S), ℂ)) (F' : ZMod p → C(GaugeConfig G (RTorus n S), ℂ)), (∀ w, Dep (row D R w)ᶜ (F' w)) →
    ∫ U, ‖F U - ∫ V, F V ∂(ymMeasureG G (Site := RTorus n S) β)‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β) ≤
      K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)

/-- **Boxes give rows**, with the constant times the number of boxes in a row. -/
theorem rows_of_boxes (P : Fin 4 → ℕ) [∀ i, NeZero (P i)] {β : ℝ} {R : ℕ} {K : ℝ} (h : Variance P D G n S β R K) :
    RowVariance (P 0) D G n S β R (K * ∏ i : Fin 3, (P i.succ : ℝ)) := fun F F' hF' => by
  classical
  refine (h F (fun w => F' (w 0)) fun w => (hF' (w 0)).mono fun e he hb => he (hb 0)).trans_eq ?_
  rw [mul_assoc]
  congr 1
  set g : ZMod (P 0) → ℝ := fun w => ∫ U, ‖F U - F' w U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)
  change ∑ w : Grid P, g (w 0) = (∏ i : Fin 3, (P i.succ : ℝ)) * ∑ w, g w
  rw [← (Fin.consEquiv fun i => ZMod (P i)).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : ∀ x : (i : Fin 3) → ZMod (P i.succ), g ((Fin.consEquiv fun i => ZMod (P i)) (a, x) 0) = g a := fun x => rfl
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
  simp_rw [ZMod.card]
  push_cast; rfl

/-- The loss of one pass over the rows. -/
def loss (R : ℕ) (K : ℝ) : ℝ := Damp.cost K (1 / (4 * R + 3 : ℕ)) (4 * R + 3)
/-- The factor per pass. -/
def rfactor (R : ℕ) (K : ℝ) : ℝ := loss R K / (1 + loss R K)
/-- The number of blocks per pass. -/
def rstride (R : ℕ) : ℕ := (4 * R + 3 + 1) * (2 * R + 1)

lemma loss_eq (R : ℕ) (K : ℝ) : loss R K = 4 * K * (4 * R + 3) ^ 2 / (8 * R + 5) := by
  unfold loss Damp.cost
  push_cast
  have h1 : (4 * R + 3 : ℝ) ≠ 0 := by positivity
  have h2 : (8 * R + 5 : ℝ) ≠ 0 := by positivity
  have e : 2 * (1 / (4 * R + 3 : ℝ)) - (1 / (4 * R + 3 : ℝ)) ^ 2 = (8 * R + 5) / (4 * R + 3) ^ 2 := by field_simp; ring
  rw [e, one_div, inv_mul_cancel₀ h1]
  field_simp; ring

lemma loss_pos (R : ℕ) {K : ℝ} (hK : 0 < K) : 0 < loss R K := by rw [loss_eq]; positivity
lemma rfactor_pos (R : ℕ) {K : ℝ} (hK : 0 < K) : 0 < rfactor R K ∧ rfactor R K < 1 := by
  have := loss_pos R hK
  unfold rfactor
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
lemma rstride_pos (R : ℕ) : 0 < rstride R := by unfold rstride; positivity

/-- The gap per block. -/
def rrate (R : ℕ) (K : ℝ) : ℝ := -Real.log (Real.sqrt (rfactor R K)) / rstride R

/-- **Decay between two time slices from rows.** -/
theorem rows_decay (hs : n = p * D) (hD : 1 ≤ D) {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {K : ℝ} (hK : 0 ≤ K) (hV : RowVariance p D G n S β R K)
    {A f : C(GaugeConfig G (RTorus n S), ℂ)} {M : ℝ} (hM : 0 ≤ M) (bA : ∀ U, ‖A U‖ ^ 2 ≤ M) (bf : ∀ U, ‖f U‖ ^ 2 ≤ M) {t s : ZMod n}
    (dA : Dep {e | e.site.1 = s} A) (df : Dep {e | e.site.1 = t} f) {k : ℕ} (hk : k * (rstride R * D) < (s - t).valMinAbs.natAbs) :
    ‖∫ U, A U * f U ∂(ymMeasureG G (Site := RTorus n S) β) -
      (∫ U, A U ∂(ymMeasureG G (Site := RTorus n S) β)) * ∫ U, f U ∂(ymMeasureG G (Site := RTorus n S) β)‖ ^ 2 ≤ M ^ 2 * rfactor R K ^ k := by
  classical
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  set μ := ymMeasureG G (Site := RTorus n S) β with hμ
  have sq_le : ∀ F : C(GaugeConfig G (RTorus n S), ℂ), (∀ U, ‖F U‖ ^ 2 ≤ M) → ‖J μ F‖ ^ 2 ≤ M := fun F hF => by
    rw [J_norm]
    refine (integral_mono (int_cont μ (F.continuous.norm.pow 2)) (integrable_const M) hF).trans_eq ?_
    simp
  have g1 : (1 : ℝ) ≤ (4 * R + 3 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 4 * R + 3)
  refine Damp.decay (haarG G) (row (p := p) D R) (wide D R) (row_wide D R) (fun w => wt β (row D R w)) (fun w => rest β (row D R w))
    (fun w U => Real.exp_pos _) (wt_dep D β R) (fun w => rest_dep β _) μ (fun w F => law_split hβ _ F) (1 / (4 * R + 3 : ℕ)) (fun e => (e.site.1 - t).valMinAbs.natAbs)
    ((2 * R + 1) * D) ?_ (by positivity) ((div_le_one (by linarith)).2 g1) (G := 4 * R + 3) (degree D hs hD R) hK hV hM (sq_le f bf) (sq_le A bA) (h := 0) (k := k)
    (df.mono fun e (he : e.site.1 = t) => by simp [he]) dA ?_
  · rintro w h ⟨e, he, h2⟩ e' he'
    refine abs_near ?_
    have := ((show near _ _ from he').add (near.neg he)).add (near_abs h2)
    rw [show e'.site.1 - ((w.val * D : ℕ) : ZMod n) + -(e.site.1 - ((w.val * D : ℕ) : ZMod n)) + (e.site.1 - t) = e'.site.1 - t by ring] at this
    have hD0 : (1 : ℤ) ≤ D := by exact_mod_cast hD
    refine this.mono ?_
    push_cast
    linarith
  · intro e he
    have : e.site.1 = s := he
    rw [this, zero_add]
    refine lt_of_eq_of_lt ?_ hk
    unfold rstride; ring

/-- The variance inequality for rows with one constant on one box in space, for infinitely many lengths in time. -/
def LongRows (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (D : ℕ) [NeZero D] (β : ℝ) (R : ℕ) (K : ℝ) : Prop :=
  ∃ᶠ q : ℕ in atTop, RowVariance (q + 1) D G ((q + 1) * D) S β R K

variable {D} [NeZero D]

/-- **The row inequality bounds every excited eigenvalue.** -/
theorem excited_of_rows {β : ℝ} {hβ : 0 ≤ β} {R : ℕ} {K : ℝ} (hK : 0 < K) (hV : LongRows G S D β R K)
    (B : Basis G S hβ) {i : B.ι} (hi : i ≠ B.j) : B.μ i / B.μ B.j ≤ Real.exp (-(rrate R K / D)) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hf := rfactor_pos R hK
  have hs := rstride_pos R
  have key := excited_le B (θ := Real.sqrt (rfactor R K)) (Real.sqrt_nonneg _) (Q := rstride R * D) (s := 0) (Nat.mul_pos hs hD) (fun a => by
    refine ⟨‖a‖ ^ 2, fun k => frequently_atTop.2 fun r0 => ?_⟩
    set n := k * (rstride R * D) + 0 with hn
    obtain ⟨q, hq, hv⟩ := frequently_atTop.1 hV (r0 + 3 * n + 10)
    have big : r0 + 3 * n + 10 ≤ (q + 1) * D := by nlinarith
    obtain ⟨r, hr⟩ : ∃ r, n + 1 + r + 1 = (q + 1) * D := ⟨(q + 1) * D - (n + 2), by omega⟩
    refine ⟨r, by omega, ?_⟩
    have tr : ∀ (N M : ℕ) (_ : N = M) [NeZero N] [NeZero M], RowVariance (q + 1) D G M S β R K → RowVariance (q + 1) D G N S β R K := by
      rintro N _ rfl _ _ h2; exact h2
    have v2 := tr _ _ hr hv
    have bd : ∀ x, |a x| ≤ ‖a‖ := fun x => by rw [← Real.norm_eq_abs]; exact a.norm_coe_le_norm x
    have b1 : ∀ x : SConfigG G S, |(1 : SConfigG G S → ℝ) x| ≤ 1 := fun _ => by simp
    have m1 : Measurable (1 : SConfigG G S → ℝ) := measurable_const
    have ma := a.continuous.measurable
    rw [quot hβ ma ma bd bd, quot hβ ma m1 bd b1, quot hβ m1 ma b1 bd]
    simp only [Pi.one_apply, mul_one, one_mul]
    have sq : ∀ (t : ZMod (n + 1 + r + 1)) U, ‖at' (G := G) a t U‖ ^ 2 ≤ ‖a‖ ^ 2 := fun t U => by
      change ‖((a (sliceV U t) : ℝ) : ℂ)‖ ^ 2 ≤ _
      rw [Complex.norm_real]
      exact pow_le_pow_left₀ (norm_nonneg _) (a.norm_coe_le_norm _) 2
    have far : k * (rstride R * D) < (((n + 1 : ℕ) : ZMod (n + 1 + r + 1)) - 0).valMinAbs.natAbs := by
      rw [sub_zero, ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]; omega
    have dec := rows_decay D hr hD hβ hK.le v2 (sq_nonneg ‖a‖) (sq _) (sq _) (at_dep a ((n + 1 : ℕ) : ZMod (n + 1 + r + 1))) (at_dep a (0 : ZMod (n + 1 + r + 1))) far
    have c1 : ∫ U, at' (G := G) a ((n + 1 : ℕ) : ZMod (n + 1 + r + 1)) U * at' a (0 : ZMod (n + 1 + r + 1)) U ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) S) β) =
        ((∫ U, a (sliceV U 0) * a (sliceV U ((n + 1 : ℕ) : ZMod (n + 1 + r + 1))) ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) S) β) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      change ((a _ : ℝ) : ℂ) * ((a _ : ℝ) : ℂ) = _
      rw [mul_comm, ← Complex.ofReal_mul]
    have c2 : ∀ t : ZMod (n + 1 + r + 1), ∫ U, at' (G := G) a t U ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) S) β) =
        ((∫ U, a (sliceV U t) ∂(ymMeasureG G (Site := RTorus (n + 1 + r + 1) S) β) : ℝ) : ℂ) := fun t => by
      rw [← integral_complex_ofReal]; rfl
    rw [c1, c2, c2, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at dec
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
    rw [← sq_abs, mul_pow, pow_right_comm (Real.sqrt (rfactor R K)) k 2, Real.sq_sqrt hf.1.le, show ∀ x y z : ℝ, x - y * z = x - z * y from fun x y z => by ring]
    exact dec) hi
  have x0 : 0 ≤ B.μ i / B.μ B.j := div_nonneg (B.nn i) B.top.le
  refine le_of_pow_le_pow_left₀ (Nat.mul_pos hs hD).ne' (Real.exp_pos _).le (key.trans_eq ?_)
  rw [← Real.exp_nat_mul]
  have hs0 : (rstride R : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [show ((rstride R * D : ℕ) : ℝ) * -(rrate R K / D) = Real.log (Real.sqrt (rfactor R K)) by unfold rrate; push_cast; field_simp]
  exact (Real.exp_log (Real.sqrt_pos.2 hf.1)).symm

/-- **The bridge for rows.** -/
theorem gap_of_rows {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {K : ℝ} (hK : 0 < K) (hV : LongRows G S D β R K) :
    Half.Gap (fun t => ZqG G β (Fin.cons t S)) (rrate R K / D) := by
  obtain ⟨B⟩ := exists_basis (G := G) (S := S) hβ
  refine gap_of_top B.nn B.top (fun t ht => ?_) fun i hi => excited_of_rows hK hV B hi
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  rw [← partition_rtorus_eq_Zq, partition_eq_trace (n := m + 1) hβ]
  exact B.sum m

open Classical in
/-- **The patch inequality for rows.** A patch is a set of weights on at most `N` rows. -/
def RowPatch (p : ℕ) [NeZero p] (D : ℕ) (G : UGroup d) (n : ℕ) [NeZero n] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) (R N : ℕ) (δ : ℝ) : Prop :=
  ∃ (c : ZMod p → ZMod p → ℝ) (a δ' ε : ℝ), 0 < a ∧ (∀ s, (Finset.univ.filter fun b => c s b ≠ 0).card ≤ N) ∧ (∀ b, Weight.ovl c b b = a) ∧
    (∀ b, ∑ v ∈ Finset.univ.filter (fun v : ZMod p => b ≠ v ∧ BoxDecay.R (row (n := n) (S := S) D R) (wide D R) b v), (a - Weight.ovl c b v) ≤ δ') ∧
    δ' / a + δ ≤ ε ∧ ∀ f : C(GaugeConfig G (RTorus n S), ℂ),
      ε * (a * ∑ b : ZMod p, ∫ U, ‖(f - avg (haarG G) (row D R b) (wt β (row D R b)) (fun _ => Real.exp_pos _) f) U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)) ≤
        ∑ s : ZMod p, ∫ U, ‖(∑ b : ZMod p, (c s b : ℂ) • (f - avg (haarG G) (row D R b) (wt β (row D R b)) (fun _ => Real.exp_pos _) f)) U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)

/-- Patches of rows give the variance inequality for rows. -/
theorem variance_of_patch (hs : n = p * D) {β : ℝ} (hβ : 0 ≤ β) {R N : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) (h : RowPatch p D G n S β R N δ) :
    RowVariance p D G n S β R (2 / min δ 1) := by
  classical
  intro F F' hF'
  have hD : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  obtain ⟨c, a, d', ε, a0, -, ha, hd, he, hp⟩ := h
  have key := Weight.patch_variance (haarG G) (row (p := p) D R) (wide D R) (fun w => wt β (row D R w)) (fun w => rest β (row D R w))
    (fun w U => Real.exp_pos _) (wt_dep D β R) (fun w => rest_dep β _) (ymMeasureG G (Site := RTorus n S) β) (fun w F => law_split hβ _ F)
    ⟨fun U => boltz β U / partitionG G (Site := RTorus n S) β, (continuous_boltz β).div_const _⟩
    (fun U => div_pos (Real.exp_pos _) (partition_pos hβ)) (law_int hβ) (cover D hs hD hR) c a0 ha (fun b => by convert hd b) (ε := ε)
    (by rw [← div_lt_iff₀ a0]; linarith)
    (fun f => by
      simp_rw [← map_smul, ← map_sum, J_norm]
      exact hp f) F F' hF'
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => integral_nonneg fun U => sq_nonneg _))
  exact div_le_div_of_nonneg_left (by norm_num) (lt_min hδ one_pos) (min_le_min_right _ (by linarith))

variable {g : GaugeGroup}

/-- **The row inequality**, with a bound on one box number, at infinitely many periods and meshes. Open at weak coupling. -/
def RowInequality (run : Construction g) : Prop :=
  ∃ (ell δ : ℝ) (R M : ℕ), 0 < ell ∧ 0 < δ ∧ 1 ≤ R ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ (n D : ℕ+), 128 ≤ (n : ℕ) ∧
    run.family.mesh N * (2 * n : ℕ) ≤ ell ∧
    (∃ᶠ t : ℕ in atTop, RowPatch (t + 1) D (PublicBridge.toUGroup g) ((t + 1) * D) (fun _ => ((4 * n : ℕ+) : ℕ)) (run.family.beta N p) R M δ) ∧
    64 * Level.number g (run.family.beta N p) n + 4 ≤ rrate R (2 / min δ 1) / D * n

theorem box_of_rows {B : Maxwell.Reference g} {run : Construction g} (hR : run.Realizes B) (h : RowInequality run) : Clay.BoxInequality run := by
  obtain ⟨ell, δ, R, M, hl, hδ, hR1, h⟩ := h
  refine ⟨ell, hl, h.mono fun p hp => hp.mono fun N ⟨n, D, h1, h3, h4, h5⟩ => ⟨2 * n, by omega, h3, ?_⟩⟩
  have hβ := (SeedPublic.beta_pos hR.1 N p).le
  have hK : 0 < 2 / min δ 1 := div_pos two_pos (lt_min hδ one_pos)
  have gap := gap_of_rows (G := PublicBridge.toUGroup g) (S := fun _ => ((4 * n : ℕ+) : ℕ)) (D := D) hβ hK
    (h4.mono fun t ht => variance_of_patch rfl hβ hR1 hδ ht)
  have e : (fun t => ZqG (PublicBridge.toUGroup g) (run.family.beta N p) (Fin.cons t fun _ : Fin 3 => ((4 * n : ℕ+) : ℕ))) = Half.column g (run.family.beta N p) n := by
    funext t
    unfold Half.column SylWilson.Zw
    congr 1
    funext i; fin_cases i <;> rfl
  rw [e] at gap
  change Level.number g _ (2 * n) ≤ 0.058
  rw [Half.number_column]
  refine Half.passes (Half.column_spec g hβ (by omega)) gap (by omega) ?_
  linarith [Half.half_le g hβ (n := n) (by omega)]

/-- **Existence and the row inequality give the Clay problem.** Neither is proved here. -/
theorem clay_of_rows (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧ RowInequality run) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, hR, hc⟩ := h g hg
    exact ⟨B, run, hR, box_of_rows hR hc⟩

end YMGap.Rows
end
#print axioms YMGap.Rows.rows_of_boxes
#print axioms YMGap.Rows.gap_of_rows
#print axioms YMGap.Rows.clay_of_rows

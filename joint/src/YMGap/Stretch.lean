import YMGap.Slab
import YMGap.WeightKnabe
import YangMillsMassGap.R5_Wilson

/-! # Decay on lattices stretched in time

The boxes, the weights and the decay of `Slab` and `Rate`, on a periodic lattice with four independent sides. Each side is a number of blocks times the
block length `D`. -/

open MeasureTheory Set Filter Function YMGap.BoxAvg YMGap.BoxDecay
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YMGap.BoxWilson (near near.add near.neg near.mono near_zero near_one abs_near near_abs)
open scoped Topology InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Stretch

variable {d : ℕ} {G : UGroup d} {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- The sides of the lattice. -/
abbrev side (n : ℕ) (S : Fin 3 → ℕ) : Fin 4 → ℕ := Fin.cons n S

/-- The coordinates of a site. Direction `0` is time. -/
def co (x : RTorus n S) (i : Fin 4) : ZMod (side n S i) := rq n S x i

lemma co_shift (x : RTorus n S) (j i : Fin 4) : co (Lattice4D.shift x j) i = co x i ∨ co (Lattice4D.shift x j) i = co x i + 1 := by
  have h : co (Lattice4D.shift x j) i = co x i + if i = j then 1 else 0 := congrFun (rq_shift x j) i
  by_cases hi : i = j
  · right; rw [h, if_pos hi]
  · left; rw [h, if_neg hi, add_zero]

/-- The grid of blocks, with `P i` blocks in direction `i`. -/
abbrev Grid (P : Fin 4 → ℕ) := (i : Fin 4) → ZMod (P i)

variable (P : Fin 4 → ℕ) [∀ i, NeZero (P i)] (D : ℕ)

/-- The links whose sites are within `h` of a grid point. -/
def ball (h : ℤ) (w : Grid P) : Set (Link (RTorus n S)) := {e | ∀ i, near h (co e.site i - (((w i).val * D : ℕ) : ZMod (side n S i)))}

/-- The links of a box of radius `R` blocks. -/
def box (R : ℕ) (w : Grid P) : Set (Link (RTorus n S)) := ball P D ((R * D : ℕ) : ℤ) w
/-- The same, and one more layer. -/
def big (R : ℕ) (w : Grid P) : Set (Link (RTorus n S)) := ball P D ((R * D : ℕ) + 1 : ℤ) w

lemma box_big (R : ℕ) (w : Grid P) : box (n := n) (S := S) P D R w ⊆ big P D R w := fun _ h i => (h i).mono (by omega)

/-- The four links of a plaquette. -/
def links (p : Plaquette (RTorus n S)) : Set (Link (RTorus n S)) :=
  {⟨p.site, p.dir1⟩, ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩, ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩, ⟨p.site, p.dir2⟩}

lemma links_near {p : Plaquette (RTorus n S)} {e e' : Link (RTorus n S)} (h : e ∈ links p) (h' : e' ∈ links p) (i : Fin 4) :
    near 1 (co e.site i - co e'.site i) := by
  have k : ∀ {e : Link (RTorus n S)}, e ∈ links p → co e.site i = co p.site i ∨ co e.site i = co p.site i + 1 := fun {e} h => by
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact co_shift _ _ _
    · exact co_shift _ _ _
    · exact Or.inl rfl
  rcases k h with h | h <;> rcases k h' with h' | h' <;> rw [h, h']
  · rw [sub_self]; exact near_zero.mono (by norm_num)
  · rw [show co p.site i - (co p.site i + 1) = -1 by ring]; exact near_one.neg
  · rw [show co p.site i + 1 - co p.site i = 1 by ring]; exact near_one
  · rw [sub_self]; exact near_zero.mono (by norm_num)

lemma term_dep (p : Plaquette (RTorus n S)) : Dep (links p) fun U : GaugeConfig G (RTorus n S) => plaqTerm U p := fun U V h => by
  simp only [plaqTerm, plaquetteHolonomy]
  rw [h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr (Or.inl rfl))), h _ (Or.inr (Or.inr (Or.inr rfl)))]

variable (β : ℝ)

open Classical in
/-- The weight of the plaquettes that touch a set of links. -/
def wt (B : Set (Link (RTorus n S))) : C(GaugeConfig G (RTorus n S), ℝ) :=
  ⟨fun U => Real.exp (-(β * ∑ p ∈ Finset.univ.filter (fun p => (links p ∩ B).Nonempty), plaqTerm U p)),
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_plaqTerm p)).neg⟩

open Classical in
/-- The weight of the other plaquettes, normalized. -/
def rest (B : Set (Link (RTorus n S))) : C(GaugeConfig G (RTorus n S), ℝ) :=
  ⟨fun U => Real.exp (-(β * ∑ p ∈ Finset.univ.filter (fun p => ¬ (links p ∩ B).Nonempty), plaqTerm U p)) / partitionG G (Site := RTorus n S) β,
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_plaqTerm p)).neg).div_const _⟩

lemma split (B : Set (Link (RTorus n S))) (U : GaugeConfig G (RTorus n S)) : wt β B U * rest β B U = boltz β U / partitionG G (Site := RTorus n S) β := by
  classical
  change Real.exp _ * (Real.exp _ / _) = _
  rw [← mul_div_assoc, ← Real.exp_add, ← neg_add, ← mul_add, Finset.sum_filter_add_sum_filter_not]
  rfl

lemma wt_dep (R : ℕ) (w : Grid P) : Dep (big P D R w) (wt (G := G) (n := n) (S := S) β (box P D R w)) := fun U V h => by
  classical
  change Real.exp _ = Real.exp _
  congr 3
  refine Finset.sum_congr rfl fun p hp => term_dep p U V fun e he => h e fun i => ?_
  obtain ⟨e', h1, h2⟩ := (Finset.mem_filter.1 hp).2
  have := (links_near he h1 i).add (h2 i)
  rw [sub_add_sub_cancel] at this
  exact this.mono (by omega)

lemma rest_dep (B : Set (Link (RTorus n S))) : Dep Bᶜ (rest (G := G) β B) := fun U V h => by
  classical
  change Real.exp _ / _ = Real.exp _ / _
  congr 4
  exact Finset.sum_congr rfl fun p hp => term_dep p U V fun e he => h e fun h2 => (Finset.mem_filter.1 hp).2 ⟨e, he, h2⟩

lemma law_int {β : ℝ} (hβ : 0 ≤ β) (F : C(GaugeConfig G (RTorus n S), ℂ)) : ∫ U, F U ∂(ymMeasureG G (Site := RTorus n S) β) =
    ∫ U, F U * ((boltz β U / partitionG G (Site := RTorus n S) β : ℝ) : ℂ) ∂(Measure.pi fun _ => haarG G) := by
  have hw : Measurable fun U : GaugeConfig G (RTorus n S) => ENNReal.ofReal (boltz β U) := ENNReal.measurable_ofReal.comp (continuous_boltz β).measurable
  rw [ymMeasureG, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (partition_pos (Site := RTorus n S) hβ).le, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ boltz β U from (Real.exp_pos _).le), smul_smul, Complex.real_smul, mul_comm, div_eq_inv_mul]

lemma law_split {β : ℝ} (hβ : 0 ≤ β) (B : Set (Link (RTorus n S))) (F : C(GaugeConfig G (RTorus n S), ℂ)) :
    ∫ U, F U ∂(ymMeasureG G (Site := RTorus n S) β) = ∫ U, F U * ((wt β B U * rest β B U : ℝ) : ℂ) ∂(Measure.pi fun _ => haarG G) := by
  rw [law_int hβ]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [split]

open Classical in
/-- Each box feels a bounded number of boxes. -/
lemma degree (hs : ∀ i, side n S i = P i * D) (hD : 1 ≤ D) (R : ℕ) (w : Grid P) :
    (Finset.univ.filter fun a => BoxDecay.R (box (n := n) (S := S) P D R) (big P D R) a w).card ≤ (4 * R + 7) ^ 4 := by
  let I : (i : Fin 4) → Finset (ZMod (P i)) := fun i => (Finset.Icc (-(2 * R + 3 : ℤ)) (2 * R + 3)).image fun j : ℤ => w i + (j : ZMod (P i))
  have hI : ∀ i, (I i).card ≤ 4 * R + 7 := fun i => Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
  have hD0 : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have sub : (Finset.univ.filter fun a => BoxDecay.R (box (n := n) (S := S) P D R) (big P D R) a w) ⊆ Fintype.piFinset I := fun w' hw => by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have n1 : near ((R * D : ℕ) + 1 + (R * D : ℕ) : ℤ) ((((w' i).val * D : ℕ) : ZMod (side n S i)) - (((w i).val * D : ℕ) : ZMod (side n S i))) := by
      rcases (Finset.mem_filter.1 hw).2 with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · have := (h1 i).neg.add (h2 i)
        rwa [neg_sub, sub_add_sub_cancel] at this
      · have := ((h1 i).add (h2 i).neg)
        rw [neg_sub] at this
        convert this using 1; ring
    obtain ⟨j, hj, e⟩ := n1
    have e2 : (((((w' i).val * D : ℕ) : ℤ) - (((w i).val * D : ℕ) : ℤ) - j : ℤ) : ZMod (side n S i)) = 0 := by
      push_cast at e ⊢; rw [e, sub_self]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e2
    rw [hs i] at hc
    push_cast at hc
    have e3 : j = D * (((w' i).val : ℤ) - (w i).val - P i * c) := by linarith
    set z : ℤ := ((w' i).val : ℤ) - (w i).val - P i * c with hz
    have b1 : |z| ≤ 2 * R + 3 := by
      rw [e3, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ D)] at hj
      push_cast at hj
      by_contra h
      have : (2 * R + 4 : ℤ) ≤ |z| := by omega
      nlinarith
    refine Finset.mem_image.2 ⟨z, Finset.mem_Icc.2 (abs_le.1 b1), ?_⟩
    rw [hz]
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  refine (Finset.card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod' fun i _ => hI i).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The boxes cover the lattice. -/
lemma cover (hs : ∀ i, side n S i = P i * D) (hD : 1 ≤ D) {R : ℕ} (hR : 1 ≤ R) (e : Link (RTorus n S)) : ∃ w, e ∈ box P D R w := by
  refine ⟨fun i => (((co e.site i).val / D : ℕ) : ZMod (P i)), fun i => ⟨(((co e.site i).val % D : ℕ) : ℤ), ?_, ?_⟩⟩
  · rw [abs_of_nonneg (by positivity)]
    have h1 := (Nat.mod_lt (co e.site i).val hD).le
    have h2 : D ≤ R * D := Nat.le_mul_of_pos_left _ hR
    exact_mod_cast h1.trans h2
  · have h1 : (co e.site i).val / D < P i := by
      rw [Nat.div_lt_iff_lt_mul hD, ← hs i]; exact ZMod.val_lt _
    have h2 : co e.site i = (((co e.site i).val / D * D : ℕ) : ZMod (side n S i)) + (((co e.site i).val % D : ℕ) : ZMod (side n S i)) := by
      rw [← Nat.cast_add, mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Int.cast_natCast]
    nth_rw 1 [h2]; ring

/-- **The variance inequality** on a stretched lattice. -/
def Variance (G : UGroup d) (n : ℕ) [NeZero n] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) (R : ℕ) (K : ℝ) : Prop :=
  ∀ (F : C(GaugeConfig G (RTorus n S), ℂ)) (F' : Grid P → C(GaugeConfig G (RTorus n S), ℂ)), (∀ w, Dep (box P D R w)ᶜ (F' w)) →
    ∫ U, ‖F U - ∫ V, F V ∂(ymMeasureG G (Site := RTorus n S) β)‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β) ≤
      K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)

/-- The factor per step. -/
def factor (R : ℕ) (K : ℝ) : ℝ := K * ((4 * R + 7) ^ 4 : ℕ) ^ 2 / (1 + K * ((4 * R + 7) ^ 4 : ℕ) ^ 2)
/-- The number of blocks per step. -/
def stride (R : ℕ) : ℕ := ((4 * R + 7) ^ 4 + 1) * (2 * R + 1)

/-- **Decay between two time slices**, for bounded functions. -/
theorem slices_decay (hs : ∀ i, side n S i = P i * D) (hD : 1 ≤ D) {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} {K : ℝ} (hK : 0 ≤ K) (hV : Variance P D G n S β R K)
    {A f : C(GaugeConfig G (RTorus n S), ℂ)} {M : ℝ} (hM : 0 ≤ M) (bA : ∀ U, ‖A U‖ ^ 2 ≤ M) (bf : ∀ U, ‖f U‖ ^ 2 ≤ M) {t s : ZMod n}
    (dA : Dep {e | e.site.1 = s} A) (df : Dep {e | e.site.1 = t} f) {k : ℕ} (hk : k * (stride R * D) < (s - t).valMinAbs.natAbs) :
    ‖∫ U, A U * f U ∂(ymMeasureG G (Site := RTorus n S) β) -
      (∫ U, A U ∂(ymMeasureG G (Site := RTorus n S) β)) * ∫ U, f U ∂(ymMeasureG G (Site := RTorus n S) β)‖ ^ 2 ≤ M ^ 2 * factor R K ^ k := by
  classical
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  set μ := ymMeasureG G (Site := RTorus n S) β with hμ
  have sq_le : ∀ F : C(GaugeConfig G (RTorus n S), ℂ), (∀ U, ‖F U‖ ^ 2 ≤ M) → ‖J μ F‖ ^ 2 ≤ M := fun F hF => by
    rw [J_norm]
    refine (integral_mono (int_cont μ (F.continuous.norm.pow 2)) (integrable_const M) hF).trans_eq ?_
    simp
  have cs : ∀ F : C(GaugeConfig G (RTorus n S), ℂ), ‖∫ U, (A * F) U ∂μ‖ ^ 2 ≤ M * ∫ U, ‖F U‖ ^ 2 ∂μ := fun F => by
    have e1 : ∫ U, (A * F) U ∂μ = ⟪J μ (star F), J μ A⟫_ℂ := by rw [J_inner, star_star]
    have e2 : ‖J μ (star F)‖ ^ 2 = ∫ U, ‖F U‖ ^ 2 ∂μ := by rw [J_norm]; simp
    rw [e1, ← e2]
    calc _ ≤ (‖J μ (star F)‖ * ‖J μ A‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖J μ A‖ ^ 2 * ‖J μ (star F)‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (sq_le A bA) (sq_nonneg _)
  refine Slab.decay (haarG G) (box P D R) (big P D R) (box_big P D R) (fun w => wt β (box P D R w)) (fun w => rest β (box P D R w))
    (fun w U => Real.exp_pos _) (wt_dep P D β R) (fun w => rest_dep β _) μ (fun w F => law_split hβ _ F) (fun e => (e.site.1 - t).valMinAbs.natAbs)
    ((2 * R + 1) * D) ?_ (G := (4 * R + 7) ^ 4) (degree P D hs hD R) hK hV hM (A := A) (f := f) rfl (sq_le f bf) (h := 0) (k := k)
    (df.mono fun e (he : e.site.1 = t) => by simp [he]) (Z0 := ∅) (fun F _ => cs F) dA ?_
  · rintro w h ⟨e, he, h2⟩ e' he'
    refine abs_near ?_
    have := ((he' 0).add (he 0).neg).add (near_abs h2)
    have e0 : ∀ e : Link (RTorus n S), co e.site 0 = e.site.1 := fun _ => rfl
    rw [e0, e0] at this
    change near _ (e'.site.1 - (((w 0).val * D : ℕ) : ZMod n) + -(e.site.1 - (((w 0).val * D : ℕ) : ZMod n)) + (e.site.1 - t)) at this
    rw [show e'.site.1 - (((w 0).val * D : ℕ) : ZMod n) + -(e.site.1 - (((w 0).val * D : ℕ) : ZMod n)) + (e.site.1 - t) = e'.site.1 - t by ring] at this
    have hD0 : (1 : ℤ) ≤ D := by exact_mod_cast hD
    refine this.mono ?_
    push_cast
    linarith
  · rintro e (he | he)
    · have : e.site.1 = s := he
      rw [this, zero_add]
      refine lt_of_eq_of_lt ?_ hk
      unfold stride; ring
    · exact absurd he (Set.notMem_empty e)

end YMGap.Stretch
end
#print axioms YMGap.Stretch.slices_decay

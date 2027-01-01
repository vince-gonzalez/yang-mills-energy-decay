import YMGap.Definitions
import YMGap.BoxDecay

open OpenAI YangMills
open MeasureTheory Set Filter Function YMGap.BoxAvg
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.BoxWilson

section Group
variable (g : GaugeGroup)

lemma unit_compact (n : ℕ) : IsCompact {A : Matrix (Fin n) (Fin n) ℂ | A ∈ Matrix.unitaryGroup (Fin n) ℂ} := by
  have h1 : IsCompact (Set.pi univ fun _ : Fin n => Set.pi univ fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine h1.of_isClosed_subset ?_ fun A hA i _ j _ => ?_
  · have h2 : {A : Matrix (Fin n) (Fin n) ℂ | A ∈ Matrix.unitaryGroup (Fin n) ℂ} = {A : Matrix (Fin n) (Fin n) ℂ | A * star A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff
    rw [h2]
    have c : Continuous fun A : Matrix (Fin n) (Fin n) ℂ => A * star A := by
      change Continuous fun A : Matrix (Fin n) (Fin n) ℂ => A * A.conjTranspose
      fun_prop
    exact isClosed_eq c continuous_const
  · rw [mem_closedBall_zero_iff]; exact entry_norm_bound_of_unitary hA i j

instance : CompactSpace (UnitaryRepresentation g.n) := isCompact_iff_compactSpace.1 (unit_compact (g.n + 1))

instance : CompactSpace g.image := isCompact_iff_compactSpace.1 g.imageClosed.isCompact

instance : SecondCountableTopology g.image := by
  have h0 : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ))
  have h1 : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  exact TopologicalSpace.Subtype.secondCountableTopology _

end Group

section Near
variable {l : ℕ}

/-- The class of an integer of size at most `h`. -/
def near (h : ℤ) (z : ZMod l) : Prop := ∃ j : ℤ, |j| ≤ h ∧ z = (j : ZMod l)

lemma near.add {h h' : ℤ} {z z' : ZMod l} (a : near h z) (b : near h' z') : near (h + h') (z + z') := by
  obtain ⟨j, hj, rfl⟩ := a
  obtain ⟨i, hi, rfl⟩ := b
  exact ⟨j + i, (abs_add_le _ _).trans (add_le_add hj hi), by push_cast; rfl⟩

lemma near.neg {h : ℤ} {z : ZMod l} (a : near h z) : near h (-z) := by
  obtain ⟨j, hj, rfl⟩ := a
  exact ⟨-j, by rwa [abs_neg], by push_cast; rfl⟩

lemma near.mono {h h' : ℤ} {z : ZMod l} (a : near h z) (b : h ≤ h') : near h' z := by
  obtain ⟨j, hj, e⟩ := a
  exact ⟨j, hj.trans b, e⟩

lemma near_zero : near 0 (0 : ZMod l) := ⟨0, by simp, by simp⟩

lemma near_one : near 1 (1 : ZMod l) := ⟨1, by simp, by simp⟩

lemma abs_near [NeZero l] {h : ℕ} {z : ZMod l} (a : near (h : ℤ) z) : z.valMinAbs.natAbs ≤ h := by
  obtain ⟨j, hj, e⟩ := a
  have h1 := ZMod.natAbs_min_of_le_div_two l z.valMinAbs j (by rw [ZMod.coe_valMinAbs, e]) (ZMod.natAbs_valMinAbs_le z)
  refine h1.trans ?_
  zify; exact hj

lemma near_abs [NeZero l] {h : ℕ} {z : ZMod l} (a : z.valMinAbs.natAbs ≤ h) : near (h : ℤ) z :=
  ⟨z.valMinAbs, by zify at a; exact a, (ZMod.coe_valMinAbs z).symm⟩

end Near

section Lattice
variable {g : GaugeGroup} {l P D : ℕ+}

/-- A site in the box of radius `R` units around a grid point. -/
def inb (l P D : ℕ+) (R : ℕ) (w : Axis → ZMod P.val) (s : Site l) : Prop :=
  ∀ a, ∃ j : ℤ, |j| ≤ (R * D.val : ℕ) ∧ s a = (((w a).val * D.val : ℕ) : ZMod l.val) + (j : ZMod l.val)

/-- The links of a box. -/
def box (l P D : ℕ+) (R : ℕ) (w : Axis → ZMod P.val) : Set (Site l × Axis) := {e | inb l P D R w e.1}

/-- The links of a box and one more layer. -/
def big (l P D : ℕ+) (R : ℕ) (w : Axis → ZMod P.val) : Set (Site l × Axis) :=
  {e | ∀ a, near ((R * D.val : ℕ) + 1 : ℤ) (e.1 a - (((w a).val * D.val : ℕ) : ZMod l.val))}

lemma inb_near {R : ℕ} {w : Axis → ZMod P.val} {s : Site l} (h : inb l P D R w s) (a : Axis) :
    near ((R * D.val : ℕ) : ℤ) (s a - (((w a).val * D.val : ℕ) : ZMod l.val)) := by
  obtain ⟨j, hj, e⟩ := h a
  exact ⟨j, hj, by rw [e]; ring⟩

lemma box_big (R : ℕ) (w : Axis → ZMod P.val) : box l P D R w ⊆ big l P D R w :=
  fun _ he a => (inb_near he a).mono (by omega)

lemma near_inb {R : ℕ} {w : Axis → ZMod P.val} {s : Site l} (h : ∀ a, near ((R * D.val : ℕ) : ℤ) (s a - (((w a).val * D.val : ℕ) : ZMod l.val))) :
    inb l P D R w s := fun a => by
  obtain ⟨j, hj, e⟩ := h a
  exact ⟨j, hj, by rw [← e]; ring⟩

/-- The four links of a plaquette. -/
def links (p : Site l × Directions) : Set (Site l × Axis) :=
  {(p.1, p.2.val.1), (p.1 + Pi.single p.2.val.1 1, p.2.val.2), (p.1 + Pi.single p.2.val.2 1, p.2.val.1), (p.1, p.2.val.2)}

lemma links_near {p : Site l × Directions} {e e' : Site l × Axis} (h : e ∈ links p) (h' : e' ∈ links p) (a : Axis) :
    near 1 (e.1 a - e'.1 a) := by
  have s : ∀ i : Axis, (Pi.single i 1 : Site l) a = 0 ∨ (Pi.single i 1 : Site l) a = 1 := fun i => by
    by_cases hi : a = i
    · subst hi; exact Or.inr (Pi.single_eq_same _ _)
    · exact Or.inl (Pi.single_eq_of_ne hi _)
  have k : ∀ {e : Site l × Axis}, e ∈ links p → e.1 a = p.1 a ∨ e.1 a = p.1 a + 1 := fun {e} h => by
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases s p.2.val.1 with h | h
      · left; change p.1 a + (Pi.single _ 1 : Site l) a = _; rw [h, add_zero]
      · right; change p.1 a + (Pi.single _ 1 : Site l) a = _; rw [h]
    · rcases s p.2.val.2 with h | h
      · left; change p.1 a + (Pi.single _ 1 : Site l) a = _; rw [h, add_zero]
      · right; change p.1 a + (Pi.single _ 1 : Site l) a = _; rw [h]
    · exact Or.inl rfl
  rcases k h with h | h <;> rcases k h' with h' | h' <;> rw [h, h']
  · rw [sub_self]; exact near_zero.mono (by norm_num)
  · rw [show p.1 a - (p.1 a + 1) = -1 by ring]; exact near_one.neg
  · rw [show p.1 a + 1 - p.1 a = 1 by ring]; exact near_one
  · rw [sub_self]; exact near_zero.mono (by norm_num)

/-- The energy of one plaquette. -/
def en (p : Site l × Directions) (U : Configuration g l) : ℝ :=
  1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ)

lemma en_dep (p : Site l × Directions) : Dep (links p) (en (g := g) p) := fun U V h => by
  unfold en plaquette
  rw [h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr (Or.inl rfl))), h _ (Or.inr (Or.inr (Or.inr rfl)))]

lemma en_cont (p : Site l × Directions) : Continuous (en (g := g) p) := by
  have h1 : Continuous fun U : Configuration g l => plaquette U p.1 p.2.val.1 p.2.val.2 := by
    unfold plaquette; fun_prop
  have h2 : Continuous fun U : Configuration g l => (plaquette U p.1 p.2.val.1 p.2.val.2).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp h1)
  exact continuous_const.sub ((Complex.continuous_re.comp h2.matrix_trace).div_const _)

open Classical in
/-- The weight of the plaquettes that touch a set of links. -/
def wt (β : ℝ) (S : Set (Site l × Axis)) : C(Configuration g l, ℝ) :=
  ⟨fun U => Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p : Site l × Directions => (links p ∩ S).Nonempty), en p U),
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => en_cont p))⟩

variable (haar : Measure g.image) (β : ℝ)

/-- The total weight. -/
def Z : ℝ := ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂(Measure.pi fun _ => haar)

open Classical in
/-- The weight of the other plaquettes, normalized. -/
def rest (S : Set (Site l × Axis)) : C(Configuration g l, ℝ) :=
  ⟨fun U => Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p : Site l × Directions => ¬ (links p ∩ S).Nonempty), en p U) / Z (l := l) haar β,
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => en_cont p))).div_const _⟩

lemma split (S : Set (Site l × Axis)) (U : Configuration g l) :
    wt β S U * rest haar β S U = Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β := by
  classical
  change Real.exp _ * (Real.exp _ / _) = _
  rw [← mul_div_assoc, ← Real.exp_add, ← mul_add]
  congr 3
  convert Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Site l × Directions => (links p ∩ S).Nonempty) (fun p => en p U) using 1
  rfl

lemma wt_dep (R : ℕ) (w : Axis → ZMod P.val) : Dep (big l P D R w) (wt (g := g) β (box l P D R w)) := fun U V h => by
  classical
  change Real.exp _ = Real.exp _
  congr 2
  refine Finset.sum_congr rfl fun p hp => en_dep p U V fun e he => h e fun a => ?_
  obtain ⟨e', h1, h2⟩ := (Finset.mem_filter.1 hp).2
  have := (links_near he h1 a).add (inb_near h2 a)
  rw [sub_add_sub_cancel] at this
  exact this.mono (by omega)

lemma rest_dep (S : Set (Site l × Axis)) : Dep Sᶜ (rest (g := g) haar β S) := fun U V h => by
  classical
  change Real.exp _ / _ = Real.exp _ / _
  congr 3
  exact Finset.sum_congr rfl fun p hp => en_dep p U V fun e he => h e fun h2 => (Finset.mem_filter.1 hp).2 ⟨e, he, h2⟩

variable [IsProbabilityMeasure haar]

lemma energy_cont : Continuous (wilsonEnergy (g := g) (l := l)) := continuous_finsetSum _ fun p _ => en_cont p

lemma Z_pos : 0 < Z (g := g) (l := l) haar β := by
  have hc : Continuous fun V : Configuration g l => Real.exp (-β * wilsonEnergy V) := Real.continuous_exp.comp (continuous_const.mul energy_cont)
  refine (integral_pos_iff_support_of_nonneg (fun V => (Real.exp_pos _).le) (int_cont _ hc)).2 ?_
  rw [show (support fun V : Configuration g l => Real.exp (-β * wilsonEnergy V)) = univ from eq_univ_of_forall fun V => (Real.exp_pos _).ne', measure_univ]
  exact one_pos

lemma law_int (F : C(Configuration g l, ℂ)) : ∫ U, F U ∂(wilsonLaw g l β haar) =
    ∫ U, F U * ((Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β : ℝ) : ℂ) ∂(Measure.pi fun _ => haar) := by
  have hc : Continuous fun U : Configuration g l => Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β :=
    (Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _
  change ∫ U, F U ∂((Measure.pi fun _ => haar).withDensity fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (Z_pos haar β).le), Complex.real_smul, mul_comm]

instance law_prob : IsProbabilityMeasure (wilsonLaw g l β haar) := by
  have hc : Continuous fun U : Configuration g l => Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β :=
    (Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _
  refine ⟨?_⟩
  change ((Measure.pi fun _ => haar).withDensity fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β)) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (int_cont _ hc) (Eventually.of_forall fun U => div_nonneg (Real.exp_pos _).le (Z_pos haar β).le),
    integral_div]
  change ENNReal.ofReal (Z (l := l) haar β / Z (l := l) haar β) = 1
  rw [div_self (Z_pos haar β).ne', ENNReal.ofReal_one]

open Classical in
/-- Each box feels a bounded number of boxes. -/
lemma degree (hl : l.val = P.val * D.val) (R : ℕ) (w : Axis → ZMod P.val) :
    (Finset.univ.filter fun a => YMGap.BoxDecay.R (box l P D R) (big l P D R) a w).card ≤ (4 * R + 7) ^ 4 := by
  have : NeZero l.val := ⟨l.pos.ne'⟩
  let I : Axis → Finset (ZMod P.val) := fun i => (Finset.Icc (-(2 * R + 3 : ℤ)) (2 * R + 3)).image fun j : ℤ => w i + (j : ZMod P.val)
  have hI : ∀ i, (I i).card ≤ 4 * R + 7 := fun i => Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
  have hD : (1 : ℤ) ≤ D.val := by exact_mod_cast D.pos
  have sub : (Finset.univ.filter fun a => YMGap.BoxDecay.R (box l P D R) (big l P D R) a w) ⊆ Fintype.piFinset I := fun w' hw => by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have n1 : near ((R * D.val : ℕ) + 1 + (R * D.val : ℕ) : ℤ) ((((w' i).val * D.val : ℕ) : ZMod l.val) - (((w i).val * D.val : ℕ) : ZMod l.val)) := by
      rcases (Finset.mem_filter.1 hw).2 with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · have := (h1 i).neg.add (inb_near h2 i)
        rwa [neg_sub, sub_add_sub_cancel] at this
      · have := ((h1 i).add (inb_near h2 i).neg)
        rw [neg_sub] at this
        convert this using 1; ring
    obtain ⟨j, hj, e⟩ := n1
    have e1 : ((((w' i).val * D.val : ℕ) : ℤ) - (((w i).val * D.val : ℕ) : ℤ) - j : ℤ) = ((((w' i).val * D.val : ℕ) : ℤ) - (((w i).val * D.val : ℕ) : ℤ) - j : ℤ) := rfl
    have e2 : (((((w' i).val * D.val : ℕ) : ℤ) - (((w i).val * D.val : ℕ) : ℤ) - j : ℤ) : ZMod l.val) = 0 := by
      push_cast at e ⊢; rw [e, sub_self]
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e2
    rw [hl] at hc
    push_cast at hc
    have e3 : j = D.val * (((w' i).val : ℤ) - (w i).val - P.val * c) := by linarith
    set z : ℤ := ((w' i).val : ℤ) - (w i).val - P.val * c with hz
    have b1 : |z| ≤ 2 * R + 3 := by
      rw [e3, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ D.val)] at hj
      push_cast at hj
      by_contra h
      have : (2 * R + 4 : ℤ) ≤ |z| := by omega
      nlinarith
    refine Finset.mem_image.2 ⟨z, Finset.mem_Icc.2 (abs_le.1 b1), ?_⟩
    have : NeZero P.val := ⟨P.pos.ne'⟩
    rw [hz]
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  refine (Finset.card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod' fun i _ => hI i).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable {haar β}

/-- **Two insertions far apart in time** are independent up to an exponentially small error. -/
lemma cov (hl : l.val = P.val * D.val) (R n k : ℕ) {K : ℝ} (hK : 0 ≤ K) {w0 w1 : Axis → ZMod P.val}
    (hP : ∀ (F : C(Configuration g l, ℂ)) (F' : (Axis → ZMod P.val) → C(Configuration g l, ℂ)),
      Dep (box l P D n w1) F → (∀ w, Dep (box l P D R w)ᶜ (F' w)) → ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g l β haar)‖ ^ 2 ∂(wilsonLaw g l β haar) ≤
        K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g l β haar))
    {A A' : C(Configuration g l, ℂ)} {x y : Site l} (hx : inb l P D 1 w0 x) (hy : inb l P D 1 w1 y)
    (h0 : ∀ F : C(Configuration g l, ℂ), Dep (box l P D R w0)ᶜ F → ‖∫ U, A U * F U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤ K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g l β haar))
    (h1 : ∀ F : C(Configuration g l, ℂ), Dep (box l P D R w1)ᶜ F → ‖∫ U, A' U * F U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤ K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g l β haar))
    (hA : Dep {e | near (D.val : ℤ) (e.1 timeAxis - x timeAxis)} A) (hA' : Dep {e | ∀ a, near (D.val : ℤ) (e.1 a - y a)} A')
    {c : ℤ} (hc : y timeAxis - x timeAxis = (c : ZMod l.val)) (c1 : ((n : ℤ) - 2) * D.val ≤ c) (c2 : c ≤ (n + 3) * D.val)
    (hn : k * (((4 * R + 7) ^ 4 + 1) * (2 * R + 1)) + (2 * R + 6) ≤ n) (hPn : 2 * (n + R + 5) ≤ P.val) :
    ‖∫ U, A U * A' U ∂(wilsonLaw g l β haar) - (∫ U, A U ∂(wilsonLaw g l β haar)) * ∫ U, A' U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤
      K ^ 2 * (K * ((4 * R + 7) ^ 4 : ℕ) ^ 2 / (1 + K * ((4 * R + 7) ^ 4 : ℕ) ^ 2)) ^ k := by
  classical
  have : NeZero l.val := ⟨l.pos.ne'⟩
  have : NeZero P.val := ⟨P.pos.ne'⟩
  have hD : 1 ≤ D.val := D.pos
  let τ : Site l × Axis → ℕ := fun e => Finset.univ.sup fun a => (e.1 a - y a).valMinAbs.natAbs
  have τle : ∀ e h, τ e ≤ h ↔ ∀ a, (e.1 a - y a).valMinAbs.natAbs ≤ h := fun e h => by simp [τ, Finset.sup_le_iff]
  have hD0 : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
  have hn0 : (k * (((4 * R + 7) ^ 4 + 1) * (2 * R + 1)) + (2 * R + 6) : ℤ) ≤ n := by exact_mod_cast hn
  have m0 := mul_le_mul_of_nonneg_right hn0 (by omega : (0 : ℤ) ≤ D.val)
  have hsub : {e | τ e ≤ (R + 2) * D.val + k * (((4 * R + 7) ^ 4 + 1) * ((2 * R + 1) * D.val))} ⊆ box l P D n w1 := fun e he => near_inb fun a => by
    have := (near_abs ((τle e _).1 he a)).add (inb_near hy a)
    rw [sub_add_sub_cancel] at this
    refine this.mono ?_
    push_cast
    nlinarith
  refine YMGap.BoxDecay.decay haar (box l P D R) (big l P D R) (box_big R) (fun w => wt β (box l P D R w)) (fun w => rest haar β (box l P D R w))
    (fun w U => Real.exp_pos _) (wt_dep β R) (fun w => rest_dep haar β _) (wilsonLaw g l β haar) (fun w F => ?_) τ ((2 * R + 1) * D.val) ?_
    (G := (4 * R + 7) ^ 4) (degree hl R) hK (fun F F' hF => hP F F' (hF.mono hsub)) hK (b0 := w0) (b1 := w1) h0 h1 hA (h := (R + 2) * D.val) (k := k) ?_ ?_ ?_
  · rw [law_int]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [split]
  · rintro w h ⟨e, he, h2⟩ e' he'
    refine (τle e' _).2 fun a => abs_near ?_
    have := ((he' a).add (inb_near he a).neg).add (near_abs ((τle e h).1 h2 a))
    rw [show e'.1 a - (((w a).val * D.val : ℕ) : ZMod l.val) + -(e.1 a - (((w a).val * D.val : ℕ) : ZMod l.val)) +
      (e.1 a - y a) = e'.1 a - y a by ring] at this
    refine this.mono ?_
    have : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
    push_cast
    linarith
  · refine hA'.mono fun e he => (τle e _).2 fun a => abs_near (near.mono (he a) ?_)
    push_cast
    nlinarith
  · intro e he
    refine (τle e _).2 fun a => abs_near ?_
    have := (he a).add (inb_near hy a).neg
    rw [show e.1 a - (((w1 a).val * D.val : ℕ) : ZMod l.val) + -(y a - (((w1 a).val * D.val : ℕ) : ZMod l.val)) =
      e.1 a - y a by ring] at this
    refine this.mono ?_
    have : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
    push_cast
    linarith
  · intro e he
    have n1 : near (((R + 1) * D.val : ℕ) : ℤ) (e.1 timeAxis - x timeAxis) := by
      rcases he with he | he
      · refine near.mono he ?_
        push_cast; nlinarith
      · have := (inb_near he timeAxis).add (inb_near hx timeAxis).neg
        rw [show e.1 timeAxis - (((w0 timeAxis).val * D.val : ℕ) : ZMod l.val) + -(x timeAxis - (((w0 timeAxis).val * D.val : ℕ) : ZMod l.val)) =
          e.1 timeAxis - x timeAxis by ring] at this
        refine this.mono ?_
        push_cast; linarith
    obtain ⟨j, hj, ej⟩ := n1
    have hD' : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
    push_cast at hj
    have hj' := abs_le.1 hj
    have hPn' : (2 * (n + R + 5) : ℤ) ≤ P.val := by exact_mod_cast hPn
    have hn' : (k * (((4 * R + 7) ^ 4 + 1) * (2 * R + 1)) + (2 * R + 6) : ℤ) ≤ n := by exact_mod_cast hn
    have m1 : (2 * (n + R + 5) : ℤ) * D.val ≤ P.val * D.val := mul_le_mul_of_nonneg_right hPn' (by omega)
    have m2 := mul_le_mul_of_nonneg_right hn' (by omega : (0 : ℤ) ≤ D.val)
    have v : (e.1 timeAxis - y timeAxis).valMinAbs = j - c := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [← ej, ← hc]; ring
      · rw [hl]; push_cast
        nlinarith [hj'.1, hj'.2]
      · rw [hl]; push_cast
        nlinarith [hj'.1, hj'.2, (Nat.cast_nonneg n : (0 : ℤ) ≤ n), (Nat.cast_nonneg R : (0 : ℤ) ≤ R), mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (by omega : (0 : ℤ) ≤ D.val), mul_nonneg (Nat.cast_nonneg R : (0 : ℤ) ≤ R) (by omega : (0 : ℤ) ≤ D.val)]
    refine lt_of_lt_of_le ?_ ((τle e (τ e)).1 le_rfl timeAxis)
    rw [v]
    zify
    have : (j - c) ≤ |j - c| := le_abs_self _
    have : -(j - c) ≤ |j - c| := neg_le_abs _
    nlinarith [hj'.1, hj'.2]

end Lattice
end YMGap.BoxWilson

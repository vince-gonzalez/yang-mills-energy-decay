import YMGap.Often

/-! # The Clay problem as one statement, and what is left of it

The target is written from section 4 of Jaffe and Witten, *Quantum Yang–Mills Theory*. For every compact group with a simple Lie
algebra it asks for one theory which is the continuum limit of the Wilson lattice in the sense of OpenAI's `Construction.Realizes`
(Wightman axioms, curvature fields, stress tensor, product expansion, short distances of asymptotic freedom), with no energy
in `(0, gap)` and with some energy in `(0, M)`, so that the mass is positive and finite. -/

noncomputable section
open OpenAI YangMills YangMills.Wilson
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Clay

variable {g : GaugeGroup}

/-- The mass is positive and finite. -/
def HasMass {C : WilsonFamily g} (T : Hierarchy C) : Prop :=
  ∃ gap M : ℝ, 0 < gap ∧ gap < M ∧ T.theory.energyMomentum.projection {q | 0 < time q ∧ time q < gap} = 0 ∧
    T.theory.energyMomentum.projection {q | 0 < time q ∧ time q < M} ≠ 0

/-- **The Clay problem.** -/
def YangMillsExistenceAndMassGap : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧
    ∃ (p : ℕ → ℕ) (hp : StrictMono p), HasMass (run.refine p hp).hierarchy

/-- The existence half, as OpenAI state it. -/
def Existence : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B

/-- One function of one variable tends to a constant exponentially fast. -/
def CurveDecays {C : WilsonFamily g} (T : Hierarchy C) : Prop :=
  ∃ (κ : ℝ) (m : ℂ) (A : ℝ), 0 < κ ∧ ∀ τ : ℝ, 1 ≤ τ →
    ‖T.correlation (some T.selected) ![energy T, energy T] (onLine τ) - m‖ ≤ A * Real.exp (-(κ * τ))

theorem hasMass_iff {B : Maxwell.Reference g} {C : WilsonFamily g} {lattice : WilsonData B C} {values : PeriodPointTable C}
    {volumes : ℕ → ℕ} {T : Hierarchy C} (L : ContinuumLimit lattice values volumes T) : HasMass T ↔ CurveDecays T := by
  obtain ⟨W⟩ := L.ward
  obtain ⟨P⟩ := L.vacuumSectors
  exact ⟨fun ⟨gap, _, h0, _, h1, _⟩ => (mass_gap_iff_energy_decay T L.reconstruction L.trace W P).1 ⟨gap, h0, h1⟩,
    mass_of_energy_decay T L.reconstruction L.trace W P⟩

/-- **The Clay problem is existence together with the decay of one function.** -/
theorem clay_iff_curve : YangMillsExistenceAndMassGap ↔
    ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g), run.Realizes B ∧
      ∃ (p : ℕ → ℕ) (hp : StrictMono p), CurveDecays (run.refine p hp).hierarchy := by
  refine forall₂_congr fun g _ => exists_congr fun B => exists_congr fun run => and_congr_right fun hR =>
    exists_congr fun p => exists_congr fun hp => ?_
  obtain ⟨_, _, _, h⟩ := hR.2
  exact hasMass_iff (h p hp)

/-- The open inequality: at infinitely many periods and meshes, one box of bounded physical size passes the test. -/
def BoxInequality {g : GaugeGroup} (run : Construction g) : Prop :=
  ∃ ell : ℝ, 0 < ell ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop,
    ∃ L : ℕ, 256 ≤ L ∧ run.family.mesh N * L ≤ ell ∧ Join.Box g (run.family.beta N p) L

/-- **Existence and the box inequality give the Clay problem.** Neither is proved here. -/
theorem clay_of_box (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g),
    run.Realizes B ∧ BoxInequality run) : YangMillsExistenceAndMassGap := by
  intro g hg
  obtain ⟨B, run, hR, ell, hell, hb⟩ := h g hg
  obtain ⟨p, hp, _, gap, M, _, _, _, h0, h1, h2, h3⟩ := Join.curve_of_often hR hell hb
  exact ⟨B, run, hR, p, hp, gap, M, h0, h1, h2, h3⟩

/-! ## The target is not met by observables that ignore the gauge field -/

section Guard
variable {B : Maxwell.Reference g} {C : WilsonFamily g} {lattice : WilsonData B C} {values : PeriodPointTable C}
  {volumes : ℕ → ℕ} {T : Hierarchy C}

lemma tp_last0 (r : ℝ) : ((Hierarchy.timePair r) 0) (Fin.last 3) = -(r / 2) := by
  simp only [Hierarchy.timePair, Fin.snoc_last]; rfl
lemma tp_last1 (r : ℝ) : ((Hierarchy.timePair r) 1) (Fin.last 3) = r / 2 := by
  simp only [Hierarchy.timePair, Fin.snoc_last]; rfl
lemma tp_cast (r : ℝ) (i : Fin 2) (a : Fin 3) : ((Hierarchy.timePair r) i) a.castSucc = 0 := by
  simp only [Hierarchy.timePair, Fin.snoc_castSucc]
lemma tp0 (r : ℝ) : (Hierarchy.timePair r) 0 = EuclideanSpace.single (Fin.last 3) (-(r / 2)) := by
  ext a; refine Fin.lastCases ?_ (fun a => ?_) a
  · rw [tp_last0, PiLp.single_apply, if_pos rfl]
  · rw [tp_cast, PiLp.single_apply, if_neg (Fin.castSucc_lt_last a).ne]
lemma tp1 (r : ℝ) : (Hierarchy.timePair r) 1 = EuclideanSpace.single (Fin.last 3) (r / 2) := by
  ext a; refine Fin.lastCases ?_ (fun a => ?_) a
  · rw [tp_last1, PiLp.single_apply, if_pos rfl]
  · rw [tp_cast, PiLp.single_apply, if_neg (Fin.castSucc_lt_last a).ne]

lemma smul_timePair (r : ℝ) : r • Hierarchy.timePair 1 = Hierarchy.timePair r := by
  ext i a
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul]
  refine Fin.lastCases ?_ (fun a => ?_) a
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [tp_last0, tp_last0]; ring
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      change r * ((Hierarchy.timePair 1) 1) (Fin.last 3) = ((Hierarchy.timePair r) 1) (Fin.last 3)
      rw [tp_last1, tp_last1]; ring
  · rw [tp_cast, tp_cast, mul_zero]

lemma timePair_sep {r : ℝ} (hr : 0 < r) : Hierarchy.timePair r ∈ separated 2 := by
  have h : (Hierarchy.timePair r) 0 ≠ (Hierarchy.timePair r) 1 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) (Fin.last 3)
    rw [tp_last0, tp_last1] at this
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij h | exact absurd hij.symm h

/-- **The lattice limit itself has the short-distance law of the trace anomaly**, not only the chosen vacuum. -/
theorem lattice_trace_law (L : ContinuumLimit lattice values volumes T) :
    Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2) •
      T.correlation none (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (Hierarchy.timePair r))
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 : ℝ) : ℂ)) := by
  obtain ⟨S, M⟩ := L.ultraviolet
  have hb := M.fixedFields.phaseBound 2 (fun _ => ⟨4, T.centeredTrace⟩) {Hierarchy.timePair 1} isCompact_singleton
    (singleton_subset_iff.2 (timePair_sep one_pos)) (1 / 2) (by norm_num)
  have hlog : Tendsto (fun r : ℝ => 2 * (Real.log r * r ^ (1 / 4 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 4) (by norm_num)).pow 2).const_mul 2
  have hdiff : Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2) •
      (T.correlation none (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (Hierarchy.timePair r) - T.traceTwo r)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlog
    filter_upwards [hb, self_mem_nhdsWithin] with r h1 hr
    have hr : 0 < r := hr
    have h2 := h1 _ (mem_singleton _) none (some T.selected)
    rw [smul_timePair] at h2
    have h3 : (∑ i : Fin 2, ((fun _ => ⟨4, T.centeredTrace⟩ : Fin 2 → T.Tag) i).1) = 8 := by simp
    rw [h3] at h2
    have h4 : (Real.log r * r ^ (1 / 4 : ℝ)) ^ 2 = Real.log r ^ 2 * r ^ (1 - 1 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / 4 : ℝ)), ← Real.rpow_mul hr.le]; norm_num
    rw [mul_comm (r ^ 8), mul_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _), Real.log_inv, neg_sq, h4]
    calc _ ≤ Real.log r ^ 2 * (2 * r ^ (1 - 1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have := hdiff.add L.trace.shortDistance
  rw [zero_add] at this
  refine this.congr fun r => ?_
  rw [← smul_add, sub_add_cancel]

/-- So the trace correlation of the lattice limit is not constant near zero. -/
theorem trace_not_constant (L : ContinuumLimit lattice values volumes T) (c : ℂ)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, T.correlation none (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (Hierarchy.timePair r) = c) : False := by
  have h8 : Tendsto (fun r : ℝ => r ^ 8 * (Real.log r⁻¹) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_log_mul_rpow_nhdsGT_zero (r := 4) (by norm_num)).pow 2
    rw [zero_pow two_ne_zero] at this
    refine this.congr' (eventually_mem_nhdsWithin.mono fun r _ => ?_)
    change (Real.log r * r ^ (4 : ℝ)) ^ 2 = r ^ 8 * (Real.log r⁻¹) ^ 2
    rw [Real.log_inv, neg_sq, mul_pow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h0 : Tendsto (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2) •
      T.correlation none (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (Hierarchy.timePair r)) (𝓝[>] 0) (𝓝 0) := by
    have := h8.smul_const c
    rw [zero_smul] at this
    exact this.congr' (h.mono fun r hr => by beta_reduce; rw [hr])
  have h1 := tendsto_nhds_unique h0 (lattice_trace_law L)
  have h2 := L.trace.amplitudePositive
  rw [← Complex.ofReal_zero, Complex.ofReal_inj] at h1
  exact h2.ne h1

/-- A site on the time axis, `k` steps from the origin. -/
def axisSite (C : WilsonFamily g) (N m : ℕ) (k : ℤ) : Site (C.period m * C.denominator N) :=
  Pi.single (Fin.last 3) (k : ZMod (C.period m * C.denominator N).val)

lemma place_axis (N m : ℕ) (k : ℤ) (h : 2 * |k| < (C.period m * C.denominator N).val) :
    C.place N m (axisSite C N m k) = EuclideanSpace.single (Fin.last 3) (C.mesh N * k) := by
  ext i
  change C.mesh N * (ZMod.valMinAbs (axisSite C N m k i) : ℝ) = _
  by_cases hi : i = Fin.last 3
  · subst hi
    have h1 := abs_lt.1 (show |2 * k| < ((C.period m * C.denominator N).val : ℤ) by rw [abs_mul]; simpa using h)
    have : ZMod.valMinAbs (k : ZMod (C.period m * C.denominator N).val) = k :=
      (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> linarith [h1.1, h1.2]⟩
    rw [axisSite, Pi.single_eq_same, this, PiLp.single_apply, if_pos rfl]
  · rw [axisSite, Pi.single_eq_of_ne hi, PiLp.single_apply, if_neg hi, ZMod.valMinAbs_zero, Int.cast_zero, mul_zero]

/-- Close to the two points of `timePair r` there are lattice sites, at every fine mesh. -/
lemma sites_near {m : ℕ} {r : ℝ} (hr : 0 < r) (hm : r < (C.period m).val) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ x : Fin 2 → Site (C.period m * C.denominator N),
      dist (nodePosition C N m x) (Hierarchy.timePair r) < δ := by
  have hD : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have h1 := hD.eventually_gt_atTop (2 / δ)
  have h2 := hD.eventually_gt_atTop (4 / ((C.period m).val - r))
  filter_upwards [h1, h2] with N hN hN'
  set D : ℝ := ((C.denominator N).val : ℝ) with hDdef
  have hD0 : 0 < D := by rw [hDdef]; exact_mod_cast (C.denominator N).pos
  have hmesh : C.mesh N = D⁻¹ := rfl
  have hpos : (0 : ℝ) < (C.period m).val - r := by linarith
  rw [div_lt_iff₀ hpos] at hN'
  rw [div_lt_iff₀ hδ] at hN
  have key : ∀ t : ℝ, |t| ≤ r / 2 → 2 * |⌊t * D⌋| < ((C.period m * C.denominator N).val : ℤ) ∧
      |C.mesh N * (⌊t * D⌋ : ℝ) - t| ≤ D⁻¹ := by
    intro t ht
    have a1 := Int.floor_le (t * D)
    have a2 := Int.lt_floor_add_one (t * D)
    have a3 := abs_le.1 ht
    constructor
    · have : (2 * |(⌊t * D⌋ : ℝ)|) < (C.period m).val * D := by
        have : |(⌊t * D⌋ : ℝ)| ≤ r / 2 * D + 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
        nlinarith
      have h' : ((2 * |⌊t * D⌋| : ℤ) : ℝ) < (((C.period m * C.denominator N).val : ℤ) : ℝ) := by
        push_cast [PNat.mul_coe]; exact this
      exact_mod_cast h'
    · have : C.mesh N * (⌊t * D⌋ : ℝ) - t = D⁻¹ * (⌊t * D⌋ - t * D) := by rw [hmesh]; field_simp
      rw [this, abs_mul, abs_of_pos (inv_pos.2 hD0)]
      exact mul_le_of_le_one_right (inv_pos.2 hD0).le (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨b1, b2⟩ := key (-(r / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])
  obtain ⟨c1, c2⟩ := key (r / 2) (by rw [abs_of_pos (by positivity)])
  refine ⟨![axisSite C N m ⌊-(r / 2) * D⌋, axisSite C N m ⌊r / 2 * D⌋], ?_⟩
  have d0 : dist (C.place N m (axisSite C N m ⌊-(r / 2) * D⌋)) ((Hierarchy.timePair r) 0) ≤ D⁻¹ := by
    rw [place_axis N m _ b1, tp0, PiLp.dist_single_same, Real.dist_eq]; exact b2
  have d1 : dist (C.place N m (axisSite C N m ⌊r / 2 * D⌋)) ((Hierarchy.timePair r) 1) ≤ D⁻¹ := by
    rw [place_axis N m _ c1, tp1, PiLp.dist_single_same, Real.dist_eq]; exact c2
  have hδ' : 2 * D⁻¹ < δ := by rw [← div_eq_mul_inv, div_lt_iff₀ hD0]; linarith
  refine lt_of_le_of_lt ?_ hδ'
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have f0 : dist ((nodePosition C N m ![axisSite C N m ⌊-(r / 2) * D⌋, axisSite C N m ⌊r / 2 * D⌋]) 0) ((Hierarchy.timePair r) 0) ≤ D⁻¹ := d0
  have f1 : dist ((nodePosition C N m ![axisSite C N m ⌊-(r / 2) * D⌋, axisSite C N m ⌊r / 2 * D⌋]) 1) ((Hierarchy.timePair r) 1) ≤ D⁻¹ := d1
  have g0 := pow_le_pow_left₀ dist_nonneg f0 2
  have g1 := pow_le_pow_left₀ dist_nonneg f1 2
  nlinarith [sq_nonneg D⁻¹]

lemma timePair_patch {m : ℕ} {r : ℝ} (hr : 0 < r) (hm : r < (C.period m).val) :
    Hierarchy.timePair r ∈ periodPatch C m 2 := by
  refine ⟨timePair_sep hr, fun i a => ?_⟩
  have : ((Hierarchy.timePair r) i) a = 0 ∨ ((Hierarchy.timePair r) i) a = -(r / 2) ∨ ((Hierarchy.timePair r) i) a = r / 2 := by
    refine Fin.lastCases ?_ (fun a => Or.inl (tp_cast r i a)) a
    refine Fin.cases (Or.inr (Or.inl (tp_last0 r))) (fun i => ?_) i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Or.inr (Or.inr (tp_last1 r))
  rcases this with h | h | h <;> rw [h] <;> constructor <;> linarith

/-- **The lattice field of the trace anomaly sees the gauge field.** A lattice field whose value ignores the links at all large periods
and all fine meshes cannot converge to it. So no continuum limit in the target comes from constant observables. -/
theorem trace_sees_gauge_field (hF : FixedPointReturns C values) (hv : StrictMono volumes)
    (L : ContinuumLimit lattice values volumes T) {v : C.Token} (hproj : T.project v = ⟨4, T.centeredTrace⟩) :
    ¬ ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ x U V, C.insertion N p v x U = C.insertion N p v x V := by
  intro hblind
  have hconst : ∀ N p, (∀ x U V, C.insertion N p v x U = C.insertion N p v x V) → ∀ x U, C.insertion N p v x U = C.insertion N p v 0 1 := fun N p hb x U => by
    have := lattice.translate N p v 0 x U
    rw [zero_add] at this
    rw [this]; exact hb ..
  have hmom : ∀ N p, (∀ x U V, C.insertion N p v x U = C.insertion N p v x V) → ∀ (x y : Fin 2 → Site (C.period p * C.denominator N)),
      C.finiteMoment N p ![v, v] x = C.finiteMoment N p ![v, v] y := fun N p hb x y => by
    unfold WilsonFamily.finiteMoment
    congr 1; funext U
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (![v, v] : Fin 2 → C.Token) i = v := by fin_cases i <;> rfl
    rw [this, hconst N p hb, hconst N p hb (y i)]
  have hp2 : T.project ∘ ![v, v] = fun _ : Fin 2 => ⟨4, T.centeredTrace⟩ := funext fun i => by
    fin_cases i <;> exact hproj
  have hval : ∀ (m : ℕ), (∀ᶠ N in atTop, ∀ x U V, C.insertion N m v x U = C.insertion N m v x V) → ∀ (r s : ℝ), 0 < r → 0 < s → r < (C.period m).val → s < (C.period m).val →
      periodValue values m ![v, v] (Hierarchy.timePair r) = periodValue values m ![v, v] (Hierarchy.timePair s) := by
    intro m hb r s hr hs hrm hsm
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨d1, h1, k1⟩ := hF.fixedPeriod m 2 ![v, v] {Hierarchy.timePair r} isCompact_singleton
      (singleton_subset_iff.2 (timePair_patch hr hrm)) (ε / 2) (by positivity)
    obtain ⟨d2, h2, k2⟩ := hF.fixedPeriod m 2 ![v, v] {Hierarchy.timePair s} isCompact_singleton
      (singleton_subset_iff.2 (timePair_patch hs hsm)) (ε / 2) (by positivity)
    obtain ⟨N, a1, a2, ⟨x, hx⟩, ⟨y, hy⟩, hb⟩ := (k1.and (k2.and ((sites_near hr hrm h1).and ((sites_near hs hsm h2).and hb)))).exists
    have b1 := a1 _ (mem_singleton _) x hx
    have b2 := a2 _ (mem_singleton _) y hy
    rw [hmom N m hb x y] at b1
    rw [dist_comm] at b1
    linarith [dist_triangle (periodValue values m ![v, v] (Hierarchy.timePair r)) (C.finiteMoment N m ![v, v] y)
      (periodValue values m ![v, v] (Hierarchy.timePair s))]
  refine trace_not_constant L (T.correlation none (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (Hierarchy.timePair 1)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  refine eq_of_forall_dist_le fun ε hε => ?_
  have q1 := L.pointwise 2 ![v, v] {Hierarchy.timePair r} isCompact_singleton (singleton_subset_iff.2 (timePair_sep hr)) (ε / 2) (by positivity)
  have q2 := L.pointwise 2 ![v, v] {Hierarchy.timePair 1} isCompact_singleton (singleton_subset_iff.2 (timePair_sep one_pos)) (ε / 2) (by positivity)
  have q3 : ∀ᶠ k in atTop, max r 1 < ((C.period (volumes k)).val : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (C.periodStrict.comp hv).tendsto_atTop).eventually_gt_atTop _
  obtain ⟨k, c1, c2, c3, hb⟩ := (q1.and (q2.and (q3.and (hv.tendsto_atTop.eventually hblind)))).exists
  have c1 := c1 _ (mem_singleton _)
  have c2 := c2 _ (mem_singleton _)
  rw [hp2] at c1 c2
  rw [hval _ hb r 1 hr one_pos ((le_max_left _ _).trans_lt c3) ((le_max_right _ _).trans_lt c3)] at c1
  rw [dist_comm] at c1
  exact (dist_triangle _ _ _).trans (by linarith)

end Guard
end YMGap.Clay
end

#print axioms YMGap.Clay.clay_iff_curve
#print axioms YMGap.Clay.clay_of_box
#print axioms YMGap.Clay.lattice_trace_law
#print axioms YMGap.Clay.trace_sees_gauge_field

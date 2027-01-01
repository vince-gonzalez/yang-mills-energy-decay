import YMGap.Clay

/-! # The box must have a definite physical size

No hypothesis about the gap. In a theory built as in OpenAI's existence theorem there is a length `ℓ > 0` such that, at all large periods and all
fine meshes, every box of at least 256 sites and physical size at most `ℓ` fails the test. For otherwise the gap would be infinite, and the
mass is finite. So the open inequality cannot be reached at short distances, where perturbation theory controls the theory. -/

noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Small

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- A limit along a sequence of periods is a limit along its tails. -/
lemma tail {C : WilsonFamily g} {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}
    (L : ContinuumLimit lattice values volumes T) (j : ℕ) : ContinuumLimit lattice values (fun k => volumes (k + j)) T where
  smeared := fun n v t => by
    obtain ⟨h1, row, h2, h3⟩ := L.smeared n v t
    exact ⟨(tendsto_add_atTop_nat j).eventually h1, row, h2, h3.comp (tendsto_add_atTop_nat j)⟩
  pointwise := fun n v K hK hs ε hε => (tendsto_add_atTop_nat j).eventually (L.pointwise n v K hK hs ε hε)
  reconstruction := L.reconstruction
  fieldSpace := L.fieldSpace
  vacuumSectors := L.vacuumSectors
  adjoints := L.adjoints
  phaseCorrelations := L.phaseCorrelations
  ope := L.ope
  coefficients := L.coefficients
  fusionTrees := L.fusionTrees
  ward := L.ward
  trace := L.trace
  ultraviolet := L.ultraviolet

/-- At period `p`, boxes of physical size at most `ell` pass the test at infinitely many meshes. -/
def Good (C : WilsonFamily g) (ell : ℝ) (p : ℕ) : Prop :=
  ∃ᶠ N in atTop, ∃ L : ℕ, 256 ≤ L ∧ C.mesh N * L ≤ ell ∧ Join.Box g (C.beta N p) L

lemma Good.mono {C : WilsonFamily g} {a b : ℝ} (h : a ≤ b) {p : ℕ} (hp : Good C a p) : Good C b p :=
  Frequently.mono hp fun _ ⟨L, h1, h2, h3⟩ => ⟨L, h1, h2.trans h, h3⟩

/-- **The gap is at least a fixed number over the size of the box.** -/
theorem gap_of_good {run : Construction g} (hR : run.Realizes B) {ell : ℝ} (hell : 0 < ell) {volumes : ℕ → ℕ} (hv : StrictMono volumes)
    (h : ∀ k, Good run.family ell (volumes k)) (hP : ∀ k, 2 * (560 * ell) ≤ (run.family.period (volumes k)).val)
    {lattice : WilsonData B run.family} {values : PeriodPointTable run.family} {T : Hierarchy run.family}
    (L : ContinuumLimit lattice values volumes T) : T.theory.energyMomentum.projection {q | 0 < time q ∧ time q < MassGapBridge.gapTarget (560 * ell)} = 0 := by
  let S : OftenSeed run.family :=
    { ell := 560 * ell
      Pi := {p | Good run.family ell p}
      ell_pos := by positivity
      infinite := Nat.frequently_atTop_iff_infinite.1 (frequently_atTop.2 fun a => ⟨volumes a, hv.id_le a, h a⟩)
      seed := by
        intro p hp
        refine Frequently.mono hp ?_
        rintro N ⟨L, hL, hm, hb⟩
        have hβ := SeedPublic.beta_pos hR.1 N p
        refine ⟨560 * L, by omega, E7SYL.pregain (SylWilson.sylPurity g _ hβ) hL le_rfl (Join.seedAt_of_box hβ hb), ?_⟩
        push_cast; nlinarith }
  exact (HB114.bridge_seedData_often hR.1 S (fun k => ⟨h k, hP k⟩) L).1.2

/-- **Small boxes fail the test.** -/
theorem small_boxes_fail {run : Construction g} (hR : run.Realizes B) :
    ∃ ell : ℝ, 0 < ell ∧ ∀ᶠ p in atTop, ∀ᶠ N in atTop, ∀ L : ℕ, 256 ≤ L → run.family.mesh N * L ≤ ell →
      ¬ Join.Box g (run.family.beta N p) L := by
  by_contra hh
  push Not at hh
  have hg : ∀ ell : ℝ, 0 < ell → ∃ᶠ p in atTop, Good run.family ell p := fun ell hell => hh ell hell
  let e : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have he : ∀ j, 0 < e j := fun j => by simp only [e]; positivity
  have hbig : ∀ᶠ p in atTop, 2 * (560 * 1) ≤ ((run.family.period p).val : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp run.family.periodStrict.tendsto_atTop).eventually_ge_atTop _
  obtain ⟨p, hp, hpS⟩ := extraction_forall_of_frequently fun j => (hg (e j) (he j)).and_eventually hbig
  obtain ⟨lattice, values, _, hall⟩ := hR.2
  have L := hall p hp
  set T := (run.refine p hp).hierarchy
  have hi := (run.refine p hp).increasing
  obtain ⟨P⟩ := L.vacuumSectors
  obtain ⟨M, hM, h1⟩ := mass_finite T L.reconstruction L.trace P
  refine h1 ?_
  have e1 : ∀ i j, j ≤ i → e i ≤ e j := fun i j hij => by
    simp only [e]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have key : ∀ j, T.theory.energyMomentum.projection {q | 0 < time q ∧ time q < MassGapBridge.gapTarget (560 * e j)} = 0 := fun j => by
    refine gap_of_good hR (he j) (volumes := fun k => (p ∘ (run.refine p hp).indices) (k + j))
      ((hp.comp hi).comp fun a b hab => Nat.add_lt_add_right hab j) (fun k => ?_) (fun k => ?_) (tail L j)
    · exact (hpS _).1.mono (e1 _ _ ((Nat.le_add_left j k).trans (hi.id_le _)))
    · refine le_trans ?_ (hpS _).2
      have := e1 j 0 (Nat.zero_le _)
      simp only [e, Nat.cast_zero, zero_add, div_one] at this ⊢
      linarith
  have hc : 0 < MassGapBridge.gapTarget 560 := MassGapBridge.gapTarget_pos (by norm_num)
  have hs : ∀ j : ℕ, MassGapBridge.gapTarget (560 * e j) = MassGapBridge.gapTarget 560 * ((j : ℝ) + 1) := fun j => by
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    simp only [MassGapBridge.gapTarget, e]; field_simp
  obtain ⟨j, hj⟩ := exists_nat_gt (M / MassGapBridge.gapTarget 560)
  rw [div_lt_iff₀ hc] at hj
  refine ContinuousLinearMap.ext fun v => ?_
  exact YMGap.MeanZero.proj_mono T.theory (show M ≤ MassGapBridge.gapTarget (560 * e j) by rw [hs]; nlinarith) (by rw [key j]; rfl)

end YMGap.Small
end
#print axioms YMGap.Small.small_boxes_fail
#print axioms YMGap.Small.gap_of_good

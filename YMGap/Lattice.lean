import YMGap.Definitions
import YMGap.Vacua
import YMGap.FiniteVolume

/-! # The mass gap from the Wilson lattice -/


noncomputable section
open OpenAI YangMills
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Lat
open YMGap

variable {g : GaugeGroup}

/-- The lattice site at Euclidean time `n`: that is `n / mesh` lattice steps in the time direction. -/
def timeSite (C : WilsonFamily g) (N m n : ℕ) : Site (C.period m * C.denominator N) :=
  Pi.single (3 : Axis) ((n * (C.denominator N).val : ℕ) : ZMod (C.period m * C.denominator N).val)

/-- The Wilson expectation of a token at the origin times the same token at physical time `n`. -/
def latticeTwo (C : WilsonFamily g) (v : C.Token) (N m n : ℕ) : ℂ :=
  C.finiteMoment N m ![v, v] ![0, timeSite C N m n]

/-- **Decay on the lattice, uniform in the cutoffs, in physical units.** One rate and one constant for all
times. The constant that is subtracted may depend on the lattice, but not on the time. How large the box
and how fine the mesh must be may depend on the time. -/
def LatticeDecay (C : WilsonFamily g) (v : C.Token) (volumes : ℕ → ℕ) : Prop :=
  ∃ (κ B : ℝ) (c : ℕ → ℕ → ℂ), 0 < κ ∧ ∀ n : ℕ, 1 ≤ n → ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ‖latticeTwo C v N (volumes k) n - c N k‖ ≤ B * Real.exp (-(κ * n))

variable {C : WilsonFamily g} (T : Hierarchy C)

/-- Decay of the energy density on one time line in every vacuum, with one rate and one constant. -/
def UniformDecay : Prop :=
  ∃ κ B : ℝ, 0 < κ ∧ ∀ χ : T.Character, ∃ m : ℂ, ∀ τ : ℝ, 1 ≤ τ →
    ‖T.correlation (some χ) ![energy T, energy T] (onLine τ) - m‖ ≤ B * Real.exp (-(κ * τ))

/-- The field `pointwise` of OpenAI's `ContinuumLimit`, unchanged. -/
def Pointwise (values : Wilson.PeriodPointTable C) (volumes : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (K : Set (Points n)),
    IsCompact K → K ⊆ separated n → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
      dist (Wilson.periodValue values (volumes k) v z) (T.correlation none (T.project ∘ v) z) < ε

lemma place_zero (N m : ℕ) : C.place N m 0 = 0 := by
  ext i; simp [WilsonFamily.place]; right; exact ZMod.valMinAbs_zero _

lemma place_time (N m n : ℕ) (h : 2 * n ≤ (C.period m).val) :
    C.place N m (timeSite C N m n) = EuclideanSpace.single (3 : Axis) (n : ℝ) := by
  have hd : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  ext i
  change C.mesh N * (ZMod.valMinAbs (timeSite C N m n i) : ℝ) = _
  by_cases hi : i = 3
  · subst hi
    have h1 : n * (C.denominator N).val ≤ (C.period m * C.denominator N).val / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos, PNat.mul_coe]
      nlinarith [(C.denominator N).pos]
    rw [timeSite, Pi.single_eq_same, ZMod.valMinAbs_natCast_of_le_half h1]
    simp only [EuclideanSpace.single_apply, if_true, WilsonFamily.mesh]
    push_cast
    field_simp
  · rw [timeSite, Pi.single_eq_of_ne hi]
    simp [hi]; right; exact ZMod.valMinAbs_zero _

/-- **The lattice two-point function at a whole time converges to the mixture of all vacua**: first the mesh
goes to zero, then the box grows. -/
theorem lattice_limit {values : Wilson.PeriodPointTable C} (hF : Wilson.FixedPointReturns C values)
    {volumes : ℕ → ℕ} (hv : StrictMono volumes) (hp : Pointwise T values volumes) (v : C.Token)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ‖latticeTwo C v N (volumes k) n - T.correlation none ![T.project v, T.project v] (onLine n)‖ < ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : onLine n ∈ separated 2 := line_sep hn0
  have hproj : T.project ∘ ![v, v] = ![T.project v, T.project v] := funext fun i => by fin_cases i <;> rfl
  have h1 := hp 2 ![v, v] {onLine n} isCompact_singleton (singleton_subset_iff.2 hs) (ε / 2) (by positivity)
  have hbig : ∀ᶠ k in atTop, 2 * n + 1 ≤ (C.period (volumes k)).val :=
    (eventually_ge_atTop (2 * n + 1)).mono fun k hk =>
      hk.trans ((hv.le_apply).trans C.periodStrict.le_apply)
  filter_upwards [h1, hbig] with k hk hb
  have hb' : (2 * n + 1 : ℝ) ≤ ((C.period (volumes k)).val : ℝ) := by exact_mod_cast hb
  have hpatch : onLine n ∈ Wilson.periodPatch C (volumes k) 2 := by
    refine ⟨hs, fun i a => ?_⟩
    have h3 : (onLine n).ofLp i a = 0 ∨ (onLine n).ofLp i a = n := by
      fin_cases i
      · left; simp [onLine, YMGap.Ray.pr]
      · by_cases ha : a = 3
        · right; simp [onLine, YMGap.Ray.pr, ha]
        · left; simp [onLine, YMGap.Ray.pr, ha]
    rcases h3 with h | h <;> rw [h] <;> constructor <;> linarith
  obtain ⟨δ, hδ, h2⟩ := hF.fixedPeriod (volumes k) 2 ![v, v] {onLine n} isCompact_singleton
    (singleton_subset_iff.2 hpatch) (ε / 2) (by positivity)
  filter_upwards [h2] with N hN
  have hpos : Wilson.nodePosition C N (volumes k) ![0, timeSite C N (volumes k) n] = onLine n := by
    unfold Wilson.nodePosition onLine YMGap.Ray.pr
    congr 1
    funext i
    fin_cases i
    · exact place_zero N _
    · exact place_time N _ n (by omega)
  have a1 := hN _ (mem_singleton _) ![0, timeSite C N (volumes k) n] (by rw [hpos, dist_self]; exact hδ)
  have a2 := hk _ (mem_singleton _)
  rw [hproj] at a2
  rw [← dist_eq_norm]
  exact (dist_triangle _ _ _).trans_lt (by unfold latticeTwo; linarith)

/-- **Uniform lattice decay is exactly uniform decay in all vacua of the limit.** -/
theorem lattice_iff_uniform (hU : T.Reconstructed) (P : Reconstruction.Phases T)
    {values : Wilson.PeriodPointTable C} (hF : Wilson.FixedPointReturns C values)
    {volumes : ℕ → ℕ} (hv : StrictMono volumes) (hp : Pointwise T values volumes)
    {v : C.Token} (hproj : T.project v = energy T) : LatticeDecay C v volumes ↔ UniformDecay T := by
  have hlim : ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ‖latticeTwo C v N (volumes k) n - T.correlation none ![energy T, energy T] (onLine n)‖ < ε := fun {n} hn {ε} hε => by
    have := lattice_limit T hF hv hp v hn hε
    rwa [hproj] at this
  constructor
  · rintro ⟨κ, B, c, hκ, h⟩
    obtain ⟨B', hB⟩ := phases_of_mixture T hU P (B := 2 * B) hκ fun n hn => by
      have hB0 : 0 ≤ B := by
        obtain ⟨k, hk⟩ := (h n hn).exists
        obtain ⟨N, hN⟩ := hk.exists
        exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hN) (Real.exp_pos _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk⟩ := ((h n hn).and ((h (n + 1) (by omega)).and ((hlim hn (half_pos hε)).and (hlim (n := n + 1) (by omega) (half_pos hε))))).exists
      obtain ⟨N, a1, a2, a3, a4⟩ := (hk.1.and (hk.2.1.and (hk.2.2.1.and hk.2.2.2))).exists
      set M := T.correlation none ![energy T, energy T] (onLine n)
      set M' := T.correlation none ![energy T, energy T] (onLine ((n + 1 : ℕ) : ℝ))
      set x := latticeTwo C v N (volumes k) n
      set y := latticeTwo C v N (volumes k) (n + 1)
      have e : M - M' = -(x - M) + (x - c N k) + (-(y - c N k)) + (y - M') := by ring
      have a5 : B * Real.exp (-(κ * ((n + 1 : ℕ) : ℝ))) ≤ B * Real.exp (-(κ * n)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by push_cast; nlinarith)) hB0
      rw [e]
      refine norm_add₄_le.trans ?_
      rw [norm_neg, norm_neg]
      linarith
    exact ⟨κ, B', hκ, hB⟩
  · rintro ⟨κ, B, hκ, h⟩
    haveI := hU.normalized
    let M : ℕ → ℂ := fun n => T.correlation none ![energy T, energy T] (onLine n)
    have hs : ∀ n : ℕ, 1 ≤ n → onLine n ∈ WilsonFamily.separated 2 := fun n hn => line_sep (by exact_mod_cast hn)
    have hB0 : 0 ≤ B := by
      obtain ⟨m, hm⟩ := h T.selected
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hm 1 le_rfl)) (Real.exp_pos _)
    have hMd : ∀ n n' : ℕ, 1 ≤ n → n ≤ n' → ‖M n - M n'‖ ≤ 2 * B * Real.exp (-(κ * n)) := fun n n' hn hnn => by
      have i : ∀ j : ℕ, 1 ≤ j → Integrable (fun χ => T.correlation (some χ) ![energy T, energy T] (onLine j)) T.phaseMeasure := fun j hj =>
        (hU.characterContinuity _ _ (hs j hj)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ‖T.correlation none _ _ - T.correlation none _ _‖ ≤ _
      rw [← hU.mixture _ _ (hs n hn), ← hU.mixture _ _ (hs n' (hn.trans hnn)), ← integral_sub (i n hn) (i n' (hn.trans hnn))]
      refine (norm_integral_le_of_norm_le_const (C := 2 * B * Real.exp (-(κ * n))) (Eventually.of_forall fun χ => ?_)).trans (by simp)
      obtain ⟨m, hm⟩ := h χ
      have b1 := hm n (by exact_mod_cast hn)
      have b2 := hm n' (by exact_mod_cast hn.trans hnn)
      have b3 : B * Real.exp (-(κ * n')) ≤ B * Real.exp (-(κ * n)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by have : (n : ℝ) ≤ n' := by exact_mod_cast hnn
                                                         nlinarith)) hB0
      have b4 := norm_sub_le (T.correlation (some χ) ![energy T, energy T] (onLine n) - m)
        (T.correlation (some χ) ![energy T, energy T] (onLine n') - m)
      rw [sub_sub_sub_cancel_right] at b4
      linarith
    have hz : Tendsto (fun n : ℕ => 2 * B * Real.exp (-(κ * n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => κ * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hκ
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * B)
    have hcau : CauchySeq fun n => M (n + 1) := by
      refine cauchySeq_of_le_tendsto_0' (fun n : ℕ => 2 * B * Real.exp (-(κ * ((n + 1 : ℕ) : ℝ)))) (fun n n' hnn => ?_) (hz.comp (tendsto_add_atTop_nat 1))
      rw [dist_eq_norm]
      exact hMd _ _ (by omega) (by omega)
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨κ, 2 * B + 1, fun _ _ => c, hκ, fun n hn => ?_⟩
    have h2 : ‖M n - c‖ ≤ 2 * B * Real.exp (-(κ * n)) :=
      le_of_tendsto (hc.const_sub (M n)).norm ((eventually_ge_atTop n).mono fun j hj => hMd n (j + 1) hn (by omega))
    filter_upwards [hlim hn (Real.exp_pos (-(κ * n)))] with k hk
    filter_upwards [hk] with N hN
    have h3 := norm_add_le (latticeTwo C v N (volumes k) n - M n) (M n - c)
    rw [sub_add_sub_cancel] at h3
    change ‖latticeTwo C v N (volumes k) n - M n‖ < _ at hN
    linarith

/-- **Uniform exponential decay of one two-point function on the Wilson lattice gives the mass gap** of
OpenAI's theory. The hypotheses `hF`, `hv`, `hp` are the parts of OpenAI's existence theorem which say that the
lattice converges to the theory. -/
theorem mass_gap_of_lattice_decay (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws)
    (P : Reconstruction.Phases T) {values : Wilson.PeriodPointTable C} (hF : Wilson.FixedPointReturns C values)
    {volumes : ℕ → ℕ} (hv : StrictMono volumes) (hp : Pointwise T values volumes)
    {v : C.Token} (hproj : T.project v = energy T) (h : LatticeDecay C v volumes) :
    ∃ gap : ℝ, 0 < gap ∧ T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0 := by
  obtain ⟨κ, B, hκ, h1⟩ := (lattice_iff_uniform T hU P hF hv hp hproj).1 h
  obtain ⟨m, hm⟩ := h1 T.selected
  exact mass_gap_of_energy_decay T hU hL W P ⟨κ, m, B, hκ, hm⟩

/-- A token for the energy density exists. -/
lemma energy_token (hU : T.Reconstructed) : ∃ v : C.Token, T.project v = energy T := hU.represents _

end YMGap.Lat
end

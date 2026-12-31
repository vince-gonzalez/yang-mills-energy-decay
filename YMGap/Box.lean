import YMGap.Sparse
import YMGap.Energy

/-! # One box, and the curve

First part: what the box test says about the box itself. The partition function of a box of length `t` is
`Z t = ∑ i, μ i ^ t`, over the eigenvalues of the transfer matrix. The test bounds `2 log (Z t) - log (Z (2 t))`.
It is the same, up to constants, as a bound on the total weight of the excited states. This is already in the notes
of José Cláudio da Silva Junior's project, with sharper constants.

Second part: a gap in a theory with one vacuum gives the decay of the energy density on the lattice. The step
from one box to the gap and the single vacuum is not proved here. -/

noncomputable section
open OpenAI YangMills
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Box

variable {ι : Type*} {μ : ι → ℝ} {o : ι} {t : ℕ} {Z W δ : ℝ}

/-- The box test: `Z` is the partition function of length `t`, and `W` that of length `2 t`. -/
def Test (Z W δ : ℝ) : Prop := 2 * Real.log Z - Real.log W ≤ δ

/-- **The test bounds the partition function by its vacuum term.** -/
theorem vacuum_of_test (h0 : ∀ i, 0 ≤ μ i) (hm : ∀ i, μ i ≤ μ o) (ho : 0 < μ o)
    (hZ : HasSum (fun i => μ i ^ t) Z) (hW : HasSum (fun i => μ i ^ (2 * t)) W) (h : Test Z W δ) :
    Z ≤ Real.exp δ * μ o ^ t := by
  have p0 : 0 < μ o ^ t := pow_pos ho t
  have Z0 : 0 < Z := p0.trans_le (le_hasSum hZ o fun i _ => pow_nonneg (h0 i) t)
  have W0 : 0 < W := (pow_pos ho (2 * t)).trans_le (le_hasSum hW o fun i _ => pow_nonneg (h0 i) _)
  have h1 : W ≤ μ o ^ t * Z := hasSum_le (fun i => by
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hm i) t) (pow_nonneg (h0 i) t)) hW (hZ.mul_left _)
  have h2 : Real.log W ≤ Real.log (μ o ^ t) + Real.log Z := by
    rw [← Real.log_mul p0.ne' Z0.ne']; exact Real.log_le_log W0 h1
  unfold Test at h
  rw [← Real.log_le_log_iff Z0 (by positivity), Real.log_mul (Real.exp_pos δ).ne' p0.ne', Real.log_exp]
  linarith

/-- **Conversely, little excited weight passes the test**, with twice the constant. -/
theorem test_of_vacuum (h0 : ∀ i, 0 ≤ μ i) (ho : 0 < μ o)
    (hZ : HasSum (fun i => μ i ^ t) Z) (hW : HasSum (fun i => μ i ^ (2 * t)) W) (h : Z ≤ Real.exp δ * μ o ^ t) :
    Test Z W (2 * δ) := by
  have p0 : 0 < μ o ^ t := pow_pos ho t
  have Z0 : 0 < Z := p0.trans_le (le_hasSum hZ o fun i _ => pow_nonneg (h0 i) t)
  have h1 : μ o ^ (2 * t) ≤ W := le_hasSum hW o fun i _ => pow_nonneg (h0 i) _
  have h2 := Real.log_le_log (pow_pos ho (2 * t)) h1
  have h3 := Real.log_le_log Z0 h
  rw [Real.log_mul (Real.exp_pos δ).ne' p0.ne', Real.log_exp, Real.log_pow] at h3
  rw [Real.log_pow] at h2
  push_cast at h2
  unfold Test
  linarith

/-- Every excited state of a box that passes the test is suppressed. -/
theorem excited_of_test (h0 : ∀ i, 0 ≤ μ i) (hm : ∀ i, μ i ≤ μ o) (ho : 0 < μ o)
    (hZ : HasSum (fun i => μ i ^ t) Z) (hW : HasSum (fun i => μ i ^ (2 * t)) W) (h : Test Z W δ) {i : ι} (hi : i ≠ o) :
    μ i ^ t ≤ (Real.exp δ - 1) * μ o ^ t := by
  classical
  have h1 := vacuum_of_test h0 hm ho hZ hW h
  have h2 := sum_le_hasSum {i, o} (fun j _ => pow_nonneg (h0 j) t) hZ
  rw [Finset.sum_pair hi] at h2
  linarith

/-- **One box has a gap in physical units.** Let the box have length `t` in lattice units and at most `ℓ` in
physical units, for mesh `a`. If it passes the test at `0.058`, then every excited state of the box has energy at
least `2.8 / ℓ` above the vacuum, whatever the mesh. -/
theorem box_gap (h0 : ∀ i, 0 < μ i) (hm : ∀ i, μ i ≤ μ o)
    (hZ : HasSum (fun i => μ i ^ t) Z) (hW : HasSum (fun i => μ i ^ (2 * t)) W) (h : Test Z W 0.058)
    {a ℓ : ℝ} (ha : 0 < a) (ht : 0 < t) (hl : a * t ≤ ℓ) {i : ι} (hi : i ≠ o) :
    2.8 / ℓ ≤ (Real.log (μ o) - Real.log (μ i)) / a := by
  have h1 := excited_of_test (fun i => (h0 i).le) hm (h0 o) hZ hW h hi
  have he : Real.exp 0.058 - 1 ≤ 0.06 := by
    have := Real.exp_bound' (x := 0.058) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  have h2 : μ i ^ t ≤ Real.exp (-2.8) * μ o ^ t := by
    refine h1.trans (mul_le_mul_of_nonneg_right (he.trans ?_) (pow_nonneg (h0 o).le t))
    have h3 : Real.exp 2.8 ≤ 1 / 0.06 := by
      have e1 : Real.exp 2.8 = Real.exp 0.7 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have e2 := Real.exp_bound' (x := 0.7) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at e2
      rw [e1]
      refine (pow_le_pow_left₀ (Real.exp_pos _).le (b := 2.0138) ?_ 4).trans (by norm_num)
      norm_num at e2 ⊢
      linarith
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    simpa using h3
  have h4 := Real.log_le_log (pow_pos (h0 i) t) h2
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (h0 o) t).ne', Real.log_exp, Real.log_pow, Real.log_pow] at h4
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  have l0 : 0 < ℓ := (mul_pos ha t0).trans_le hl
  have hd : 0 ≤ Real.log (μ o) - Real.log (μ i) := sub_nonneg.2 (Real.log_le_log (h0 i) (hm i))
  rw [div_le_div_iff₀ l0 ha]
  have h5 : 2.8 ≤ t * (Real.log (μ o) - Real.log (μ i)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hd, mul_le_mul_of_nonneg_left h5 ha.le]

/-- **A box with two vacua fails.** If another state has the same weight as the vacuum, the test needs `log 2 ≤ δ`. -/
theorem two_vacua (h0 : ∀ i, 0 ≤ μ i) (hm : ∀ i, μ i ≤ μ o) (ho : 0 < μ o)
    (hZ : HasSum (fun i => μ i ^ t) Z) (hW : HasSum (fun i => μ i ^ (2 * t)) W) (h : Test Z W δ) {i : ι} (hi : i ≠ o)
    (he : μ i = μ o) : Real.log 2 ≤ δ := by
  have h1 := excited_of_test h0 hm ho hZ hW h hi
  rw [he] at h1
  have p0 : 0 < μ o ^ t := pow_pos ho t
  have h2 : 2 ≤ Real.exp δ := by
    by_contra hc
    push Not at hc
    nlinarith
  exact (Real.log_le_iff_le_exp (by norm_num)).2 h2

end YMGap.Box

namespace YMGap.Lat

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- **A gap in a theory with one vacuum gives the decay of the energy density on the lattice**, uniform in the
cutoffs and in physical units. -/
theorem lattice_decay_of_gap [Subsingleton T.Character] (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws)
    (P : Reconstruction.Phases T) {values : Wilson.PeriodPointTable C} (hF : Wilson.FixedPointReturns C values)
    {volumes : ℕ → ℕ} (hv : StrictMono volumes) (hp : Pointwise T values volumes)
    {v : C.Token} (hproj : T.project v = energy T)
    (h : ∃ gap : ℝ, 0 < gap ∧ T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0) :
    LatticeDecay C v volumes := by
  obtain ⟨κ, m, B, hκ, hd⟩ := (mass_gap_iff_energy_decay T hU hL W P).1 h
  refine (lattice_iff_uniform T hU P hF hv hp hproj).2 ⟨κ, B, hκ, fun χ => ⟨m, fun τ hτ => ?_⟩⟩
  rw [Subsingleton.elim χ T.selected]
  exact hd τ hτ

/-- With one vacuum, the lattice decay is the mass gap. -/
theorem lattice_decay_iff_gap [Subsingleton T.Character] (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws)
    (P : Reconstruction.Phases T) {values : Wilson.PeriodPointTable C} (hF : Wilson.FixedPointReturns C values)
    {volumes : ℕ → ℕ} (hv : StrictMono volumes) (hp : Pointwise T values volumes)
    {v : C.Token} (hproj : T.project v = energy T) :
    LatticeDecay C v volumes ↔
      ∃ gap : ℝ, 0 < gap ∧ T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0 :=
  ⟨mass_gap_of_lattice_decay T hU hL W P hF hv hp hproj, lattice_decay_of_gap T hU hL W P hF hv hp hproj⟩

end YMGap.Lat
end

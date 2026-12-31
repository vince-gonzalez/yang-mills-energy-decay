import YMGap.Definitions
import YMGap.Lattice

/-! # Infinitely many times are enough

The estimate on the lattice is needed only at infinitely many times, and at each of them only on
infinitely many boxes and meshes. In the other direction, every single time gives an upper bound for the
rate of decay, and never a lower bound. -/

noncomputable section
open OpenAI YangMills
open MeasureTheory Set Filter
open scoped Topology

namespace YMGap.Lat
open YMGap

/-- An average of mixtures of exponentials is one. -/
lemma CM.average {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ → ℂ} (hf : ∀ x, CM (f x))
    (hi : ∀ τ : ℝ, 0 < τ → Integrable (fun x => f x τ) μ) : CM fun τ => ∫ x, f x τ ∂μ := by
  intro n c δ hδ hc
  choose r hr e using fun x => hf x n c δ hδ hc
  have h1 : ∑ i, (c i : ℂ) * ∫ x, f x (δ i) ∂μ = ∫ x, (r x : ℂ) ∂μ := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (hi _ (hδ i)).const_mul _]
    exact integral_congr_ae (Eventually.of_forall e)
  exact ⟨∫ x, r x ∂μ, integral_nonneg hr, h1.trans integral_ofReal⟩

/-- **Decay of the steps at infinitely many times is decay of all steps.** -/
theorem CM.sparse {g : ℝ → ℂ} (h : CM g) {κ B : ℝ} (hs : ∃ᶠ n : ℕ in atTop, D g n ≤ B * Real.exp (-(κ * n)))
    {n : ℕ} (hn : 1 ≤ n) : D g (n + 1) ≤ Real.exp (-κ) * D g n := by
  by_contra hh
  push Not at hh
  have h0 : 0 < D g n := by
    rcases (h.D_nonneg hn).lt_or_eq with h1 | h1
    · exact h1
    · have := h.D_sq hn
      rw [← h1, zero_mul] at this
      rw [← h1, mul_zero] at hh
      nlinarith
  obtain ⟨q, hq1, hq2⟩ := exists_between ((lt_div_iff₀ h0).2 hh)
  rw [lt_div_iff₀ h0] at hq2
  have hρ : 0 < Real.exp (-κ) := Real.exp_pos _
  have hq0 : 0 < q := hρ.trans hq1
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hρ).2 hq1)
  have he : ∀ᶠ j : ℕ in atTop, B * Real.exp (-(κ * n)) / D g n < (q / Real.exp (-κ)) ^ j := ht.eventually_gt_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 he
  obtain ⟨k, hk, hk2⟩ := frequently_atTop.1 hs (n + M)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ k by omega)
  have a1 := hM j (by omega)
  have a2 := (h.grow hn hq0 h0 hq2.le j).trans hk2
  rw [div_lt_iff₀ h0, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at a1
  have e : Real.exp (-(κ * ((n + j : ℕ) : ℝ))) = Real.exp (-(κ * n)) * Real.exp (-κ) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [e] at a2
  linarith

/-- **A finite time bounds the rate from above only.** If the steps decay at the rate `κ`, then `κ` is at most
the logarithm of the quotient of two consecutive steps, at every time. -/
theorem CM.rate_le {g : ℝ → ℂ} (h : CM g) {κ B : ℝ} (hs : ∃ᶠ n : ℕ in atTop, D g n ≤ B * Real.exp (-(κ * n)))
    {n : ℕ} (hn : 1 ≤ n) (h1 : 0 < D g (n + 1)) : κ ≤ Real.log (D g n / D g (n + 1)) := by
  have h2 := h.sparse hs hn
  rw [Real.le_log_iff_exp_le (div_pos (pos_of_mul_pos_right (h1.trans_le h2) (Real.exp_pos _).le) h1), le_div_iff₀ h1]
  calc _ ≤ Real.exp κ * (Real.exp (-κ) * D g n) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = D g n := by rw [← mul_assoc, ← Real.exp_add]; simp

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The average over the vacua of the energy density on one time line is a mixture of exponentials. -/
theorem mixture_cm (hU : T.Reconstructed) (P : Reconstruction.Phases T) :
    CM fun τ => ∫ χ, T.correlation (some χ) ![energy T, energy T] (onLine τ) ∂T.phaseMeasure := by
  haveI := hU.normalized
  exact CM.average _ (energy_cm T hU P) fun τ hτ => (hU.characterContinuity _ _ (line_sep hτ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **The weak lattice estimate.** For infinitely many times, on infinitely many boxes and for infinitely many
meshes, one step in time of one two-point function is exponentially small. There is no constant in front
and nothing is subtracted. -/
def SparseDecay (C : WilsonFamily g) (v : C.Token) (volumes : ℕ → ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    ‖latticeTwo C v N (volumes k) n - latticeTwo C v N (volumes k) (n + 1)‖ ≤ Real.exp (-(κ * n))

/-- **The weak estimate is equivalent to the full one.** -/
theorem sparse_iff_uniform (hU : T.Reconstructed) (P : Reconstruction.Phases T)
    {values : Wilson.PeriodPointTable C} (hF : Wilson.FixedPointReturns C values)
    {volumes : ℕ → ℕ} (hv : StrictMono volumes) (hp : Pointwise T values volumes)
    {v : C.Token} (hproj : T.project v = energy T) : SparseDecay C v volumes ↔ UniformDecay T := by
  let F : ℝ → ℂ := fun τ => ∫ χ, T.correlation (some χ) ![energy T, energy T] (onLine τ) ∂T.phaseMeasure
  have hcm : CM F := mixture_cm T hU P
  have hmix : ∀ n : ℕ, 1 ≤ n → T.correlation none ![energy T, energy T] (onLine n) = F n := fun n hn =>
    (hU.mixture _ _ (line_sep (by exact_mod_cast hn))).symm
  have hlim : ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ‖latticeTwo C v N (volumes k) n - F n‖ < ε := fun {n} hn {ε} hε => by
    have := lattice_limit T hF hv hp v hn hε
    rwa [hproj, hmix n hn] at this
  have hD : ∀ n : ℕ, 1 ≤ n → ‖F n - F ((n + 1 : ℕ) : ℝ)‖ = D F n := fun n hn => by
    rw [(hcm.real (τ := n) (by exact_mod_cast hn)).2, (hcm.real (τ := ((n + 1 : ℕ) : ℝ)) (by positivity)).2,
      ← Complex.ofReal_sub, Complex.norm_real]
    exact Real.norm_of_nonneg (hcm.D_nonneg hn)
  constructor
  · rintro ⟨κ, hκ, h⟩
    have hs : ∃ᶠ n : ℕ in atTop, D F n ≤ 1 * Real.exp (-(κ * n)) := by
      refine (h.and_eventually (eventually_ge_atTop 1)).mono fun n hn => ?_
      obtain ⟨h1, hn⟩ := hn
      rw [one_mul, ← hD n hn]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, hk, a, b⟩ := (h1.and_eventually ((hlim hn (half_pos hε)).and (hlim (n := n + 1) (by omega) (half_pos hε)))).exists
      obtain ⟨N, hN, a, b⟩ := (hk.and_eventually (a.and b)).exists
      set x := latticeTwo C v N (volumes k) n
      set y := latticeTwo C v N (volumes k) (n + 1)
      have e : F n - F ((n + 1 : ℕ) : ℝ) = -(x - F n) + (x - y) + (y - F ((n + 1 : ℕ) : ℝ)) := by ring
      rw [e]
      refine (norm_add₃_le).trans ?_
      rw [norm_neg]
      linarith
    have hall : ∀ n : ℕ, D F (n + 1) ≤ Real.exp (-κ) ^ n * D F 1 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        refine (hcm.sparse hs (n := n + 1) (by omega)).trans ?_
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left ih (Real.exp_pos (-κ)).le]
    obtain ⟨B', hB⟩ := phases_of_mixture T hU P (B := Real.exp κ * D F 1) hκ fun n hn => by
      rw [hmix n hn, hmix (n + 1) (by omega), hD n hn]
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      refine (hall j).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul, mul_right_comm, ← Real.exp_add]
      congr 2; push_cast; ring
    exact ⟨κ, B', hκ, hB⟩
  · intro h
    obtain ⟨κ, B, c, hκ, h⟩ := (lattice_iff_uniform T hU P hF hv hp hproj).2 h
    refine ⟨κ / 2, half_pos hκ, Eventually.frequently ?_⟩
    have hz : Tendsto (fun n : ℕ => 2 * |B| * Real.exp (-(κ / 2 * n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => κ / 2 * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hκ)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * |B|)
    filter_upwards [hz.eventually_lt_const one_pos, eventually_ge_atTop 1] with n h1 hn
    refine Eventually.frequently ?_
    filter_upwards [h n hn, h (n + 1) (by omega)] with k a b
    refine Eventually.frequently ?_
    filter_upwards [a, b] with N a b
    have h2 := norm_sub_le (latticeTwo C v N (volumes k) n - c N k) (latticeTwo C v N (volumes k) (n + 1) - c N k)
    rw [sub_sub_sub_cancel_right] at h2
    have h3 : Real.exp (-(κ * ((n + 1 : ℕ) : ℝ))) ≤ Real.exp (-(κ * n)) := Real.exp_le_exp.2 (by push_cast; nlinarith)
    have h4 : Real.exp (-(κ * n)) = Real.exp (-(κ / 2 * n)) * Real.exp (-(κ / 2 * n)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 := le_abs_self B
    have h6 := Real.exp_pos (-(κ * n))
    have h7 := Real.exp_pos (-(κ / 2 * n))
    calc _ ≤ |B| * Real.exp (-(κ * n)) + |B| * Real.exp (-(κ * n)) := by
          refine h2.trans (add_le_add (a.trans (mul_le_mul_of_nonneg_right h5 h6.le)) (b.trans ?_))
          exact (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      _ = (2 * |B| * Real.exp (-(κ / 2 * n))) * Real.exp (-(κ / 2 * n)) := by rw [h4]; ring
      _ ≤ _ := by nlinarith

/-- **The weak lattice estimate gives the mass gap.** -/
theorem mass_gap_of_sparse_decay (hU : T.Reconstructed) (hL : T.TraceTest) (W : T.StressWardLaws)
    (P : Reconstruction.Phases T) {values : Wilson.PeriodPointTable C} (hF : Wilson.FixedPointReturns C values)
    {volumes : ℕ → ℕ} (hv : StrictMono volumes) (hp : Pointwise T values volumes)
    {v : C.Token} (hproj : T.project v = energy T) (h : SparseDecay C v volumes) :
    ∃ gap : ℝ, 0 < gap ∧ T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < gap} = 0 := by
  obtain ⟨κ, B, hκ, h1⟩ := (sparse_iff_uniform T hU P hF hv hp hproj).1 h
  obtain ⟨m, hm⟩ := h1 T.selected
  exact mass_gap_of_energy_decay T hU hL W P ⟨κ, m, B, hκ, hm⟩

end YMGap.Lat
end

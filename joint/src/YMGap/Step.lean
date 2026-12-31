import YMGap.Often

/-! # Doubling the box

The box number `2 log Z(L × (2L)³) - log Z((2L)⁴)` changes when the box is doubled. If a doubling lowers it by a continuous function
without a fixed point between the test level and its value at one physical size, then some larger box passes the test, and the theory has a
mass gap. In a theory of free photons the number does not fall, and every value is a fixed point. -/

set_option autoImplicit false
noncomputable section

namespace YMGap.Join
open OpenAI YangMills YangMills.Wilson YangMillsMassGap MeasureTheory Set Filter
open scoped Topology

/-- The box number. -/
def boxNumber (g : GaugeGroup) (β : ℝ) (L : ℕ) : ℝ := E8.seed0 (SeedPublic.Fw g β) L

/-- A sequence that a map without a fixed point in `[δ, K]` lowers at every step above `δ` gets to `δ` in a number of steps that depends only
on the map. -/
theorem steps_bounded {δ K : ℝ} {σ : ℝ → ℝ} (hc : ContinuousOn σ (Icc δ K)) (hσ : ∀ u ∈ Icc δ K, σ u < u) :
    ∃ n : ℕ, ∀ x : ℕ → ℝ, x 0 ≤ K → (∀ j, δ < x j → x j ≤ K → x (j + 1) ≤ σ (x j)) → ∃ j ≤ n, x j ≤ δ := by
  rcases lt_or_ge K δ with hK | hK
  · exact ⟨0, fun x h0 _ => ⟨0, le_rfl, h0.trans hK.le⟩⟩
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hK) (continuousOn_id.sub hc)
  set c := u - σ u with hcdef
  have hc0 : 0 < c := sub_pos.2 (hσ u hu)
  have hdrop : ∀ v ∈ Icc δ K, σ v ≤ v - c := fun v hv => by
    have : u - σ u ≤ v - σ v := hmin hv
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((K - δ) / c)
  refine ⟨n, fun x h0 hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have key : ∀ j ≤ n, x j ≤ K - j * c := by
    intro j
    induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hcon j (by omega)
      have h3 : x j ≤ K := h1.trans (by have : 0 ≤ (j : ℝ) * c := by positivity
                                        linarith)
      have := (hx j h2 h3).trans (hdrop _ ⟨h2.le, h3⟩)
      push_cast; linarith
  have h1 := key n le_rfl
  have h2 := hcon n le_rfl
  rw [div_lt_iff₀ hc0] at hn
  linarith

variable {g : GaugeGroup} {run : Construction g} {B : Maxwell.Reference g}

/-- **No fixed point implies the gap.** For infinitely many periods and, for each of them, infinitely many meshes, suppose the box number is at
most `K` at some box of physical length at most `ell`, and each doubling from there lowers it by `σ` while it is above `0.058`. If `σ` is
continuous with `σ u < u` on `[0.058, K]`, the conclusion of `curve_of_often` holds. -/
theorem curve_of_step (hR : run.Realizes B) {ell K : ℝ} (hell : 0 < ell) {σ : ℝ → ℝ}
    (hc : ContinuousOn σ (Icc 0.058 K)) (hσ : ∀ u ∈ Icc (0.058 : ℝ) K, σ u < u)
    (h : ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ L : ℕ, 256 ≤ L ∧ run.family.mesh N * L ≤ ell ∧
      boxNumber g (run.family.beta N p) L ≤ K ∧
      ∀ j : ℕ, 0.058 < boxNumber g (run.family.beta N p) (2 ^ j * L) → boxNumber g (run.family.beta N p) (2 ^ j * L) ≤ K →
        boxNumber g (run.family.beta N p) (2 ^ (j + 1) * L) ≤ σ (boxNumber g (run.family.beta N p) (2 ^ j * L))) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p) (v : run.family.Token) (gap M : ℝ),
      Subsingleton (run.refine p hp).hierarchy.Character ∧
      (run.refine p hp).hierarchy.project v = energy (run.refine p hp).hierarchy ∧
      Lat.LatticeDecay run.family v (p ∘ (run.refine p hp).indices) ∧ 0 < gap ∧ gap < M ∧
      (run.refine p hp).hierarchy.theory.energyMomentum.projection {q | 0 < time q ∧ time q < gap} = 0 ∧
      (run.refine p hp).hierarchy.theory.energyMomentum.projection {q | 0 < time q ∧ time q < M} ≠ 0 := by
  obtain ⟨n, hn⟩ := steps_bounded hc hσ
  refine curve_of_often hR (ell := 2 ^ n * ell) (by positivity) (h.mono fun p hp => hp.mono fun N => ?_)
  rintro ⟨L, hL, hm, hK, hstep⟩
  obtain ⟨j, hj, hx⟩ := hn (fun j => boxNumber g (run.family.beta N p) (2 ^ j * L)) (by simpa using hK) hstep
  refine ⟨2 ^ j * L, hL.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, hx⟩
  have h2 : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hj
  push_cast
  calc run.family.mesh N * (2 ^ j * L) = 2 ^ j * (run.family.mesh N * L) := by ring
    _ ≤ 2 ^ j * ell := by gcongr
    _ ≤ 2 ^ n * ell := by gcongr

end YMGap.Join
end

#print axioms YMGap.Join.steps_bounded
#print axioms YMGap.Join.curve_of_step

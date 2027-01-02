import YMGap.TwoCubes

/-! # A number that cannot fall for ever

The number of the cubes is never negative. So it cannot fall by more than `ε` at each of many doublings, and among the first `N / ε` doublings there is a flat one (`ratchet`). If a flat doubling only occurs when the cube passes, some cube passes (`flat_passes`). For the Clay problem this is an equivalent form of the cube inequality (`rigid_iff`). That flat doublings pass is not proved here. In a simulation it fails for U(1). -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open Filter Syl

namespace YMGap.Cube

/-- **The Ratchet Lemma.** A sequence that is never negative has, among its first `u 0 / ε` steps, one that lowers it by at most `ε`. -/
theorem ratchet {u : ℕ → ℝ} (u0 : ∀ j, 0 ≤ u j) {ε : ℝ} (ε0 : 0 < ε) : ∃ j : ℕ, (j : ℝ) ≤ u 0 / ε ∧ u j - ε ≤ u (j + 1) := by
  by_contra H
  push Not at H
  have s : ∀ j : ℕ, (j : ℝ) ≤ u 0 / ε + 1 → u j ≤ u 0 - j * ε := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have a := ih (by linarith)
      have b := H j (by linarith)
      linarith
  have k := s (⌊u 0 / ε⌋₊ + 1) (by push_cast; linarith [Nat.floor_le (div_nonneg (u0 0) ε0.le)])
  have l := Nat.lt_floor_add_one (u 0 / ε)
  rw [div_lt_iff₀ ε0] at l
  push_cast at k
  linarith [u0 (⌊u 0 / ε⌋₊ + 1)]

/-- **The Ratchet Theorem.** If every doubling of the cube that lowers the number by at most `ε` starts from a passing cube, then a cube passes after at most `N(L) / ε` doublings. -/
theorem flat_passes {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (hZ : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) {ε : ℝ} (ε0 : 0 < ε)
    (rigid : ∀ j : ℕ, (j : ℝ) ≤ cube Z L / ε → cube Z (2 ^ j * L) - ε ≤ cube Z (2 ^ (j + 1) * L) → cube Z (2 ^ j * L) ≤ 0.058) :
    ∃ j : ℕ, (j : ℝ) ≤ cube Z L / ε ∧ cube Z (2 ^ j * L) ≤ 0.058 := by
  obtain ⟨j, h, f⟩ := ratchet (u := fun j => cube Z (2 ^ j * L)) (fun j => cube_nonneg hZ (hL.trans (Nat.le_mul_of_pos_left _ (by positivity)))) ε0
  simp only [pow_zero, one_mul] at h
  exact ⟨j, h, rigid j h f⟩

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- At infinitely many periods and meshes there is a cube of bounded physical size whose number is at most `M`, and from there on every flat doubling starts from a passing cube. It is open. -/
def Rigid (run : Construction g) : Prop :=
  ∃ ell M ε : ℝ, 0 < ell ∧ 0 < ε ∧ ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ L : ℕ, 256 ≤ L ∧ run.family.mesh N * L ≤ ell ∧
    cube (SylWilson.Zw (PublicBridge.toUGroup g) (run.family.beta N p)) L ≤ M ∧
    ∀ j : ℕ, (j : ℝ) ≤ M / ε → cube (SylWilson.Zw (PublicBridge.toUGroup g) (run.family.beta N p)) (2 ^ j * L) - ε ≤ cube (SylWilson.Zw (PublicBridge.toUGroup g) (run.family.beta N p)) (2 ^ (j + 1) * L) →
      cube (SylWilson.Zw (PublicBridge.toUGroup g) (run.family.beta N p)) (2 ^ j * L) ≤ 0.058

theorem rigid_iff {run : Construction g} (hR : run.Realizes B) : Rigid run ↔ CubeInequality run := by
  constructor
  · rintro ⟨ell, M, ε, e0, ε0, h⟩
    refine ⟨2 ^ ⌊M / ε⌋₊ * ell, by positivity, h.mono fun p hp => (hp.and_eventually (SpeedLock.beta_large hR 1)).mono fun N ⟨⟨L, L256, hl, hM, r⟩, hb⟩ => ?_⟩
    have b0 : 0 ≤ run.family.beta N p := by linarith [hb p]
    have q : cube (SylWilson.Zw (PublicBridge.toUGroup g) (run.family.beta N p)) L / ε ≤ M / ε := by gcongr
    obtain ⟨j, hj, pass⟩ := flat_passes (SylWilson.symSpec (PublicBridge.toUGroup g) b0) (by omega : 2 ≤ L) ε0 fun j hj => r j (hj.trans q)
    refine ⟨2 ^ j * L, L256.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, pass⟩
    have k : j ≤ ⌊M / ε⌋₊ := Nat.le_floor (hj.trans q)
    have k' : (2 : ℝ) ^ j ≤ 2 ^ ⌊M / ε⌋₊ := pow_le_pow_right₀ one_le_two k
    push_cast
    calc run.family.mesh N * (2 ^ j * L) = 2 ^ j * (run.family.mesh N * L) := by ring
      _ ≤ 2 ^ j * ell := by gcongr
      _ ≤ _ := by gcongr
  · rintro ⟨ell, e0, h⟩
    refine ⟨ell, 0.058, 1, e0, one_pos, h.mono fun p hp => hp.mono fun N ⟨L, L256, hl, hc⟩ => ⟨L, L256, hl, hc, fun j hj _ => ?_⟩⟩
    have : j = 0 := by
      by_contra c
      have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 c
      norm_num at hj; linarith
    simpa [this] using hc

end YMGap.Cube
end
#print axioms YMGap.Cube.flat_passes
#print axioms YMGap.Cube.rigid_iff

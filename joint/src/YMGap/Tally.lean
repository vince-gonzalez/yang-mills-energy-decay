import YMGap.ErosionClay
import YMGap.Averages

/-! # One box, then a sum over the meshes

Fix one physical size. Suppose the box of that size, at each mesh and at the next one, can be written with two weights on one space, as a block step does. The box test number then grows by at most the mean change of the action per cell, times the number of cells (`step`). If these changes have a small sum over the meshes, and one box passes at the first mesh, the box inequality follows (`tally`). No law for the change of the energies with the coupling is needed, and no power of the mesh. The hypotheses are not proved here. -/

set_option autoImplicit false
noncomputable section
open OpenAI YangMills YangMills.Wilson YangMillsMassGap
open MeasureTheory Set Filter
open scoped Topology
open YangMillsMassGap.G5A (UGroup)

namespace YMGap.Erosion

/-- **The change of the action in one refinement.** The half box and the full box, with side `s` at `β` and side `t` at `β'`, are written with two weights on one space each. The mean change per cell is at most `c + η` in the half box, which has `v` cells, and at least `c - η` in the full box. -/
def Refined {d : ℕ} (G : UGroup d) (β β' : ℝ) (s t : ℕ) (η v : ℝ) : Prop :=
  ∃ (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y) (μ : Measure X) (ν : Measure Y) (f g : X → ℝ) (F H : Y → ℝ) (c : ℝ),
    Averages.Weights μ f g (SylWilson.Zw G β s (2 * s) (2 * s) (2 * s)) (SylWilson.Zw G β' t (2 * t) (2 * t) (2 * t)) ∧
    Averages.Weights ν F H (SylWilson.Zw G β (2 * s) (2 * s) (2 * s) (2 * s)) (SylWilson.Zw G β' (2 * t) (2 * t) (2 * t) (2 * t)) ∧
    Averages.mean μ g (fun x => g x - f x) ≤ (c + η) * v ∧ (c - η) * (2 * v) ≤ Averages.mean ν F (fun y => H y - F y)

theorem step {d : ℕ} {G : UGroup d} {β β' : ℝ} {s t : ℕ} {η v : ℝ} (h : Refined G β β' s t η v) : Climb.num G β' t ≤ Climb.num G β s + 4 * η * v := by
  obtain ⟨X, Y, _, _, μ, ν, f, g, F, H, c, a, b, i, j⟩ := h
  have k := Averages.averages a b i j
  exact k

variable {g : GaugeGroup} {B : Maxwell.Reference g}

/-- At one mesh `N` a box of size `L` passes, with a number of at most `0.008` (a box that passes with `0.058` does so at the size `1000 L`, by `deep`), and from then on each refinement changes the mean action per cell, in the box of the one physical size `y = a_N L`, by at most `η M`. The half box of this size has `8 y^4` cells of side one. The sum of the changes is small. It is open. -/
structure Tallied (run : Construction g) (N L : ℕ) (η : ℕ → ℝ) : Prop where
  size : 256 ≤ L
  nonneg : ∀ M, 0 ≤ η M
  sum : Summable η
  small : 32 * (run.family.mesh N * L) ^ 4 * ∑' k, η (N + k) ≤ 0.05
  periods : ∃ᶠ p in atTop, Climb.num (PublicBridge.toUGroup g) (run.family.beta N p) L ≤ 0.008 ∧
    ∀ M, N ≤ M → ∀ s t : ℕ, run.family.mesh M * s = run.family.mesh N * L → run.family.mesh (M + 1) * t = run.family.mesh M * s →
      Refined (PublicBridge.toUGroup g) (run.family.beta M p) (run.family.beta (M + 1) p) s t (η M) (8 * (run.family.mesh N * L) ^ 4)

/-- **The Tally Theorem.** One passing box at one mesh, and changes of the mean action with a small sum, give the box inequality. -/
theorem tally {run : Construction g} (hR : run.Realizes B) {N L : ℕ} {η : ℕ → ℝ} (h : Tallied run N L η) : Clay.BoxInequality run := by
  have L256 := h.size
  have a0 := SpeedLock.mesh_pos run N
  set y := run.family.mesh N * L with hy
  have y0 : 0 < y := mul_pos a0 (by exact_mod_cast (by omega : 0 < L))
  refine ⟨y, y0, h.periods.mono fun p ⟨pass, hp⟩ => (eventually_ge_atTop N).frequently.mono fun M hM => ?_⟩
  have key : ∀ k : ℕ, ∀ t : ℕ, run.family.mesh (N + k) * t = y →
      Climb.num (PublicBridge.toUGroup g) (run.family.beta (N + k) p) t ≤ Climb.num (PublicBridge.toUGroup g) (run.family.beta N p) L + 32 * y ^ 4 * ∑ i ∈ Finset.range k, η (N + i) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have e : t = L := by exact_mod_cast mul_left_cancel₀ a0.ne' (ht.trans hy)
      rw [e]; simp
    | succ k ih =>
      intro t ht
      obtain ⟨u, _, hu⟩ := Handoff.finer hR (Nat.le_add_right N k) L256
      have hu' : run.family.mesh (N + k) * u = y := hu
      have i := ih u hu'
      have o := step (hp (N + k) (Nat.le_add_right N k) u t hu' (ht.trans hu'.symm))
      rw [Finset.sum_range_succ]
      have o' : Climb.num (PublicBridge.toUGroup g) (run.family.beta (N + (k + 1)) p) t ≤ Climb.num (PublicBridge.toUGroup g) (run.family.beta (N + k) p) u + 4 * η (N + k) * (8 * y ^ 4) := o
      linarith only [i, o']
  obtain ⟨t, t256, ht⟩ := Handoff.finer hR hM L256
  refine ⟨t, t256, ht.le, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  have a := key k t ht
  have sm : Summable fun i => η (N + i) := by
    have := (summable_nat_add_iff N).2 h.sum
    simpa only [add_comm] using this
  have b := mul_le_mul_of_nonneg_left (sm.sum_le_tsum (Finset.range k) fun i _ => h.nonneg _) (by positivity : 0 ≤ 32 * y ^ 4)
  have z : Climb.num (PublicBridge.toUGroup g) (run.family.beta (N + k) p) t ≤ 0.058 := by linarith only [a, b, h.small, pass]
  exact z

/-- **Existence, one passing box at one mesh, and changes of the mean action with a small sum give the Clay problem.** None of them is proved here. -/
theorem clay_of_tally (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g) (N L : ℕ) (η : ℕ → ℝ), run.Realizes B ∧ Tallied run N L η) :
    Clay.YangMillsExistenceAndMassGap :=
  Clay.clay_of_box fun g hg => by
    obtain ⟨B, run, N, L, η, hR, t⟩ := h g hg
    exact ⟨B, run, hR, tally hR t⟩

end YMGap.Erosion
end
#print axioms YMGap.Erosion.step
#print axioms YMGap.Erosion.tally
#print axioms YMGap.Erosion.clay_of_tally

import YMGap.Weak

/-! # From each coupling to all couplings

For SU(2) with `γ = g β` the frozen box passes for small `β` (`idle`) and for large `β` (`Weak.weak_pass`). What is left is a compact interval. There the number of a fixed box is continuous in `β`. So if each `β > 0` has some size that passes, the sizes can be bounded, and the step is local with one rate for all `β ≥ 0` (`one_gear`). The bound cannot get worse at a finite `β` unless some `β` has no size at all. -/

set_option autoImplicit false
open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
open YangMillsMassGap.G5A.UGroup (su2)
noncomputable section
namespace YMGap.Weak
open YMGap.Frozen

/-- The frozen box of side `L` is below the limit. -/
def Good (g : ℝ) (L : ℕ) (β : ℝ) : Prop := Syl.A4 (Zf su2 β (g * β)) L (2 * L) (2 * L) (2 * L) < 0.058

lemma good_open (g : ℝ) {L : ℕ} (hL : 256 ≤ L) : IsOpen {β | Good g L β} :=
  isOpen_lt (number_cont (G := su2) (w := fun β => g * β) (by fun_prop) (by omega)) continuous_const

/-- If each `β > 0` has a size that passes, finitely many sizes are enough for all `β ≥ 0`. -/
theorem sizes {g : ℝ} (g0 : 0 < g) (each : ∀ β > 0, ∃ L ≥ 256, Good g L β) :
    ∃ M ≥ 256, ∀ β ≥ 0, ∃ L ≥ 256, L ≤ M ∧ Syl.A4 (Zf su2 β (g * β)) L (2 * L) (2 * L) (2 * L) ≤ 0.058 := by
  obtain ⟨K, hK, β₀, far⟩ := weak_pass g0
  have all : ∀ β ∈ Set.Icc 0 β₀, ∃ L ≥ 256, Good g L β := fun β hβ => by
    rcases hβ.1.eq_or_lt with h | h
    · refine ⟨256, le_rfl, ?_⟩
      unfold Good
      rw [← h, idle (G := su2) (g * 0) (by norm_num)]; norm_num
    · exact each β h
  choose! s hs good using all
  obtain ⟨t, cover⟩ := isCompact_Icc.elim_nhds_subcover' (s := Set.Icc 0 β₀) (fun β _ => {β' | Good g (s β) β'}) fun β hβ => (good_open g (hs β hβ)).mem_nhds (good β hβ)
  refine ⟨max K (t.sup fun β => s β.1), le_max_of_le_left hK, fun β hβ => ?_⟩
  rcases le_total β₀ β with h | h
  · exact ⟨K, hK, le_max_left _ _, far β h⟩
  · obtain ⟨c, hc, q⟩ := Set.mem_iUnion₂.1 (cover ⟨hβ, h⟩)
    exact ⟨s c.1, hs _ c.2, le_max_of_le_right (Finset.le_sup (f := fun β : Set.Icc 0 β₀ => s β.1) hc), le_of_lt q⟩

/-- **The One Gear Theorem.** Let `g > 0`. If for each `β > 0` the frozen box of SU(2) with `γ = g β` passes at some size, then there is one `M` such that the first block step at the coarse field 1 is local with the rate `1 / (200 M)` for all `β ≥ 0`. -/
theorem one_gear {g : ℝ} (g0 : 0 < g) (each : ∀ β > 0, ∃ L ≥ 256, Good g L β) :
    ∃ M ≥ 256, ∀ β ≥ 0, ∀ {S : ℕ} [NeZero (S * 2)] [NeZero (2 * S * 2)], 2 * M ≤ S →
    0 ≤ 16 * ((S * 2 : ℕ) : ℝ) ^ 4 * (const su2 β (g * β) (S * 2) - const su2 β (g * β) (2 * S * 2)) ∧
    16 * ((S * 2 : ℕ) : ℝ) ^ 4 * (const su2 β (g * β) (S * 2) - const su2 β (g * β) (2 * S * 2)) ≤ 30 * Real.exp (-(((S * 2 : ℕ) : ℝ) / (200 * M))) := by
  obtain ⟨M, hM, h⟩ := sizes g0 each
  refine ⟨M, hM, fun β hβ S _ _ hS => ?_⟩
  obtain ⟨L, hL, LM, pass⟩ := h β hβ
  have k := constant_local (G := su2) β (g * β) hL pass (S := S) (by omega)
  refine ⟨k.1, k.2.1.trans ?_⟩
  have l0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have lm : (L : ℝ) ≤ M := by exact_mod_cast LM
  gcongr

end YMGap.Weak
end
#print axioms YMGap.Weak.one_gear

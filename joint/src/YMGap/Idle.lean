import YMGap.FirstStep

/-! # Where the frozen box passes without a hypothesis

At `β = 0` the cuts do not feel each other, so the frozen partition function is a pure power of the number of layers and the number of the box is exactly zero, for every `γ` (`idle`). The partition function of a fixed box is continuous in `β` and `γ`. So for every price `γ = w β` that is continuous in `β`, for example `γ = g β`, there is an interval around `β = 0` in which the box with side 256 passes, and there the Local Step Theorem holds without a hypothesis (`idle_local`). This is strong coupling. It says nothing about large `β`. -/

set_option autoImplicit false
open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
noncomputable section
set_option maxHeartbeats 1000000
namespace YMGap.Frozen
open YMGap.Layers

variable {d : ℕ} {G : UGroup d}

section Slice
variable {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- The weight of one layer at `β = 0`. -/
def layer0 (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (γ : ℝ) : ℝ :=
  ∫ a, cut (G := G) (S := S) 0 γ a * cut 0 γ a * ∫ c, ∫ e, Real.exp (-(γ * pt c e)) ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) ∂(sHaarG G (S := S))

lemma lay0 (γ : ℝ) (p : SConfigG G S × SConfigG G S) : lay 0 γ p = cut 0 γ p.1 * cut 0 γ p.2 * ∫ c, ∫ e, Real.exp (-(γ * pt c e)) ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) := by
  unfold lay
  congr 1
  have m0 : ∀ (b : SConfigG G S) (c e : TConfigG G S), mid 0 γ p.1 p.2 b c e = Real.exp (-(γ * pt c e)) := fun b c e => by unfold mid; rw [zero_mul, zero_add]
  simp only [m0, integral_const, probReal_univ, one_smul]

/-- At `β = 0` the frozen box is a power. -/
lemma power0 (γ : ℝ) (m : ℕ) [NeZero m] : frz G 0 γ (rcorners (m * 2) S) = layer0 G S γ ^ m := by
  rw [frozen_cyclic]
  have h : ∀ A : ZMod m → SConfigG G S, ∏ i : ZMod m, lay 0 γ (A i, A (i + 1)) = ∏ i : ZMod m, cut 0 γ (A i) * cut 0 γ (A i) * ∫ c, ∫ e, Real.exp (-(γ * pt c e)) ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)) := fun A => by
    have r : ∏ i : ZMod m, cut 0 γ (A (i + 1)) = ∏ i : ZMod m, cut 0 γ (A i) := Equiv.prod_comp (Equiv.addRight (1 : ZMod m)) (fun i => cut 0 γ (A i))
    simp only [lay0]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, r, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [h]
  have q := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ZMod m => sHaarG G (S := S)) (fun (_ : ZMod m) a => cut 0 γ a * cut 0 γ a * ∫ c, ∫ e, Real.exp (-(γ * pt c e)) ∂(tHaarG G (S := S)) ∂(tHaarG G (S := S)))
  rw [q, Finset.prod_const, Finset.card_univ, ZMod.card]
  rfl
end Slice

lemma Zf_power (γ : ℝ) {b c e : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (he : 2 ≤ e) : ∃ g : ℝ, ∀ t, 2 ≤ t → Zf G 0 γ t b c e = g ^ (t * 2) := by
  haveI : ∀ k, NeZero ((![b * 2 * 2, c * 2 * 2, e * 2 * 2] : Fin 3 → ℕ) k) := fun k => by
    fin_cases k
    · exact ⟨by simp; omega⟩
    · exact ⟨by simp; omega⟩
    · exact ⟨by simp; omega⟩
  refine ⟨layer0 G ![b * 2 * 2, c * 2 * 2, e * 2 * 2] γ, fun t ht => ?_⟩
  haveI : NeZero (t * 2) := ⟨by omega⟩
  rw [← power0]
  have v : (![t * 2 * 2, b * 2 * 2, c * 2 * 2, e * 2 * 2] : Fin 4 → ℕ) = Fin.cons (t * 2 * 2) ![b * 2 * 2, c * 2 * 2, e * 2 * 2] := rfl
  unfold Zf
  rw [v, Fq_eq]
  exact (frz_iso (rq (t * 2 * 2) ![b * 2 * 2, c * 2 * 2, e * 2 * 2]) (Equiv.refl _) rq_shift (fun x => ⟨fun h μ => Fin.cases h.1 (fun k => h.2 k) μ, fun h => ⟨h 0, fun k => h k.succ⟩⟩) 0 γ).symm

/-- **The Idle Theorem.** At `β = 0` the number of every frozen box is zero. -/
theorem idle (γ : ℝ) {L : ℕ} (hL : 2 ≤ L) : Syl.A4 (Zf G 0 γ) L (2 * L) (2 * L) (2 * L) = 0 := by
  obtain ⟨g, hg⟩ := Zf_power (G := G) γ (b := 2 * L) (c := 2 * L) (e := 2 * L) (by omega) (by omega) (by omega)
  show 2 * Real.log (Zf G 0 γ L (2 * L) (2 * L) (2 * L)) - Real.log (Zf G 0 γ (2 * L) (2 * L) (2 * L) (2 * L)) = 0
  rw [hg L hL, hg (2 * L) (by omega), Real.log_pow, Real.log_pow]
  push_cast; ring

section Cont
variable {X : Type} [Lattice4D X] [Fintype X]

lemma frz_cont {w : ℝ → ℝ} (hw : Continuous w) (P : X → Prop) [DecidablePred P] : Continuous fun β => frz G β (w β) P := by
  refine ip (F := fun β U => Real.exp (-(w β * pin P U)) * boltz β U) (ν := haarConfigG G (Site := X)) ?_
  have a : Continuous fun q : ℝ × GaugeConfig G X => Real.exp (-(w q.1 * pin P q.2)) := Real.continuous_exp.comp ((hw.comp continuous_fst).mul ((pin_cont P).comp continuous_snd)).neg
  have l : ∀ (β : ℝ) (U : GaugeConfig G X), wilsonAction β U = β * wilsonAction 1 U := fun β U => by unfold wilsonAction; ring
  have b : Continuous fun q : ℝ × GaugeConfig G X => boltz q.1 q.2 := by
    have e : (fun q : ℝ × GaugeConfig G X => boltz q.1 q.2) = fun q => Real.exp (-(q.1 * wilsonAction 1 q.2)) := funext fun q => by unfold boltz; rw [l]
    rw [e]
    exact Real.continuous_exp.comp (continuous_fst.mul ((continuous_wilsonAction 1).comp continuous_snd)).neg
  exact a.mul b
end Cont

lemma Zf_cont {w : ℝ → ℝ} (hw : Continuous w) {a b c e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (he : 2 ≤ e) : Continuous fun β => Zf G β (w β) a b c e := by
  haveI : ∀ μ, NeZero ((![a * 2 * 2, b * 2 * 2, c * 2 * 2, e * 2 * 2] : Fin 4 → ℕ) μ) := fun μ => by
    fin_cases μ
    · exact ⟨by simp; omega⟩
    · exact ⟨by simp; omega⟩
    · exact ⟨by simp; omega⟩
    · exact ⟨by simp; omega⟩
  unfold Zf
  simp only [Fq_eq]
  exact frz_cont hw _

/-- The number of a fixed frozen box is continuous in `β`, with any price `γ = w β` that is continuous in `β`. So the couplings at which it is below the limit are an open set. -/
theorem number_cont {w : ℝ → ℝ} (hw : Continuous w) {L : ℕ} (hL : 2 ≤ L) : Continuous fun β => Syl.A4 (Zf G β (w β)) L (2 * L) (2 * L) (2 * L) := by
  unfold Syl.A4
  have p : ∀ (β : ℝ) {t : ℕ}, 2 ≤ t → Zf G β (w β) t (2 * L) (2 * L) (2 * L) ≠ 0 := fun β t ht => (((symSpec β (w β)).spec _ _ _ (by omega) (by omega) (by omega)).pos ht).ne'
  exact (continuous_const.mul ((Zf_cont hw hL (by omega) (by omega) (by omega)).log fun β => p β hL)).sub ((Zf_cont hw (by omega) (by omega) (by omega) (by omega)).log fun β => p β (by omega))

/-- **Locality without a hypothesis, at strong coupling.** For every gauge group and every price `γ = w β` that is continuous in `β`, for example `γ = g β`, there is a `δ > 0` such that for `|β| < δ` the constants of the first block step in the cubes with `n ≥ 1024` and `2 n` coarse sites per side differ by at most `30 exp(-n / 51200)`, and the whole cost has the same bound. -/
theorem idle_local (G : UGroup d) {w : ℝ → ℝ} (hw : Continuous w) : ∃ δ > 0, ∀ β, |β| < δ → ∀ {S : ℕ} [NeZero (S * 2)] [NeZero (2 * S * 2)], 512 ≤ S →
    0 ≤ 16 * ((S * 2 : ℕ) : ℝ) ^ 4 * (const G β (w β) (S * 2) - const G β (w β) (2 * S * 2)) ∧
    16 * ((S * 2 : ℕ) : ℝ) ^ 4 * (const G β (w β) (S * 2) - const G β (w β) (2 * S * 2)) ≤ 30 * Real.exp (-(((S * 2 : ℕ) : ℝ) / 51200)) := by
  have c := (number_cont (G := G) hw (L := 256) (by norm_num)).continuousAt (x := 0)
  have n : ∀ᶠ β in 𝓝 (0 : ℝ), Syl.A4 (Zf G β (w β)) 256 (2 * 256) (2 * 256) (2 * 256) < 0.058 := c.eventually_lt_const (by show Syl.A4 (Zf G 0 (w 0)) 256 (2 * 256) (2 * 256) (2 * 256) < 0.058; rw [idle (w 0) (by norm_num)]; norm_num)
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 n
  refine ⟨δ, δ0, fun β hβ S _ _ hS => ?_⟩
  have k := constant_local (G := G) β (w β) (L := 256) le_rfl (h (by rw [Real.dist_eq, sub_zero]; exact hβ)).le (S := S) (by omega)
  have e : (200 : ℝ) * ((256 : ℕ) : ℝ) = 51200 := by norm_num
  rw [e] at k
  exact ⟨k.1, k.2.1⟩

/-- The estimate in the form that `Seam.toll` asks for: with `κ = 1 / (200 L)` and `J₁ = 30`, at a mesh with `n` sites per unit length, in the cubes with sides `Y` and `2 Y`. -/
theorem first_gear (β γ : ℝ) {L : ℕ} (hL : 256 ≤ L) (pass : Syl.A4 (Zf G β γ) L (2 * L) (2 * L) (2 * L) ≤ 0.058) {S Y n : ℕ} (hS : 2 * L ≤ S) (hY : Y * n = S * 2) [NeZero (S * 2)] [NeZero (2 * S * 2)] :
    |const G β γ (S * 2) - const G β γ (2 * S * 2)| ≤ 30 * Real.exp (-(1 / (200 * (L : ℝ)) * Y * n)) := by
  have k := (constant_local (G := G) β γ hL pass hS).2.2
  have e : 1 / (200 * (L : ℝ)) * Y * n = ((S * 2 : ℕ) : ℝ) / (200 * L) := by rw [← hY]; push_cast; ring
  rw [e]; exact k

end YMGap.Frozen
end
#print axioms YMGap.Frozen.first_gear
#print axioms YMGap.Frozen.idle
#print axioms YMGap.Frozen.idle_local

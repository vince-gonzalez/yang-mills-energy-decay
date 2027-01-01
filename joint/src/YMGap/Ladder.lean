import YMGap.Rows

/-! # The variance inequality, one scale at a time

A function is split into a part that depends on slow variables and a rest. If each part has its own variance inequality and the two parts are coupled by a relative amount `ε`, the
constant of the whole changes by a factor `1 - r ε²`. So many scales cost the sum of the squares of the couplings, and independent scales cost nothing. No bound for the worst boundary
values is used. The splitting and the couplings are hypotheses; they are not proved for a gauge field. -/

set_option autoImplicit false
open MeasureTheory Filter Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
open YMGap.BoxAvg YMGap.BoxDecay YMGap.Stretch YMGap.Rows
open scoped Topology InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Ladder

/-- **One step.** Two parts with the constants `a < b` and the relative coupling `ε`. -/
lemma step {a a0 b ε x y p q : ℝ} (ha : 0 ≤ a) (haa : a ≤ a0) (hb : a0 < b) (b0 : 0 < b) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (hx : a * x ≤ p) (hy : b * y ≤ q) (h1 : b / (b - a0) * ε ^ 2 ≤ 1) :
    a * (1 - b / (b - a0) * ε ^ 2) * (x + y) ≤ p + q - 2 * ε * (Real.sqrt p * Real.sqrt q) := by
  set s := b / (b - a0) * ε ^ 2 with hs
  have ba : 0 < b - a0 := sub_pos.2 hb
  have s0 : 0 ≤ s := by positivity
  have e1 : a * (1 - s) * x ≤ (1 - s) * p := by nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h1)]
  have e2 : a * (1 - s) * y ≤ a0 / b * q := by
    have h2 : a * (1 - s) ≤ a0 := by nlinarith
    have h3 : y ≤ q / b := by rw [le_div_iff₀ b0]; linarith
    calc a * (1 - s) * y ≤ a * (1 - s) * (q / b) := mul_le_mul_of_nonneg_left h3 (mul_nonneg ha (sub_nonneg.2 h1))
      _ ≤ a0 * (q / b) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have e3 : 2 * ε * (Real.sqrt p * Real.sqrt q) ≤ s * p + (1 - a0 / b) * q := by
    have c : (1 - a0 / b) = (b - a0) / b := by field_simp
    have pp := Real.sq_sqrt p0
    have qq := Real.sq_sqrt q0
    set u := Real.sqrt p
    set v := Real.sqrt q
    rw [← pp, ← qq, c]
    have : s * u ^ 2 + (b - a0) / b * v ^ 2 - 2 * ε * (u * v) = b / (b - a0) * (ε * u - (b - a0) / b * v) ^ 2 := by rw [hs]; field_simp; ring
    have : 0 ≤ b / (b - a0) * (ε * u - (b - a0) / b * v) ^ 2 := by positivity
    linarith
  have e4 : a0 / b * q + (1 - a0 / b) * q = q := by ring
  linarith [mul_add (a * (1 - s)) x y]

/-- `v` is the variance and `e` the energy. The functions of level `j + 1` split into one of level `j` and a rest. -/
structure Scales {V : Type*} (v e : V → ℝ) (A : ℕ → Set V) (a0 b : ℝ) (ε : ℕ → ℝ) : Prop where
  base : ∀ f ∈ A 0, a0 * v f ≤ e f
  split : ∀ j, ∀ f ∈ A (j + 1), ∃ u ∈ A j, ∃ w, v f ≤ v u + v w ∧ b * v w ≤ e w ∧ e u + e w - 2 * ε j * (Real.sqrt (e u) * Real.sqrt (e w)) ≤ e f

/-- **The Ladder Theorem**, with the product of the losses. -/
theorem ladder {V : Type*} {v e : V → ℝ} (e0 : ∀ f, 0 ≤ e f) {A : ℕ → Set V} {a0 b : ℝ} {ε : ℕ → ℝ} (h : Scales v e A a0 b ε)
    (ha : 0 < a0) (hb : a0 < b) (h1 : ∀ j, b / (b - a0) * ε j ^ 2 ≤ 1) (M : ℕ) :
    ∀ f ∈ A M, a0 * (∏ j ∈ Finset.range M, (1 - b / (b - a0) * ε j ^ 2)) * v f ≤ e f := by
  induction M with
  | zero => intro f hf; simpa using h.base f hf
  | succ M ih =>
    intro f hf
    obtain ⟨u, hu, w, h2, h3, h4⟩ := h.split M f hf
    have ba : 0 < b - a0 := sub_pos.2 hb
    have f0 : ∀ j ∈ Finset.range M, 0 ≤ 1 - b / (b - a0) * ε j ^ 2 := fun j _ => sub_nonneg.2 (h1 j)
    have p0 := Finset.prod_nonneg f0
    have p1 : ∏ j ∈ Finset.range M, (1 - b / (b - a0) * ε j ^ 2) ≤ 1 := Finset.prod_le_one f0 fun j _ => by
      have : 0 ≤ b / (b - a0) * ε j ^ 2 := by have := ha.trans hb; positivity
      linarith
    have s := step (mul_nonneg ha.le p0) (mul_le_of_le_one_right ha.le p1) hb (ha.trans hb) (e0 u) (e0 w) (ih u hu) h3 (h1 M)
    rw [Finset.prod_range_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg ha.le p0) (sub_nonneg.2 (h1 M)))).trans (s.trans h4)

lemma one_sub_sum (s : ℕ → ℝ) (h0 : ∀ j, 0 ≤ s j) (h1 : ∀ j, s j ≤ 1) (M : ℕ) : 1 - ∑ j ∈ Finset.range M, s j ≤ ∏ j ∈ Finset.range M, (1 - s j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have p0 : 0 ≤ ∏ j ∈ Finset.range M, (1 - s j) := Finset.prod_nonneg fun j _ => sub_nonneg.2 (h1 j)
    have p1 : ∏ j ∈ Finset.range M, (1 - s j) ≤ 1 := Finset.prod_le_one (fun j _ => sub_nonneg.2 (h1 j)) fun j _ => by linarith [h0 j]
    nlinarith [h0 M]

/-- **The loss is the sum of the squares**, so a bounded sum gives one constant for any number of scales. -/
theorem ladder_sum {V : Type*} {v e : V → ℝ} (e0 : ∀ f, 0 ≤ e f) {A : ℕ → Set V} {a0 b : ℝ} {ε : ℕ → ℝ} (h : Scales v e A a0 b ε) (v0 : ∀ f, 0 ≤ v f)
    (ha : 0 < a0) (hb : a0 < b) {M : ℕ} (hs : ∀ j, b / (b - a0) * ε j ^ 2 ≤ 1) {σ : ℝ} (hσ : b / (b - a0) * ∑ j ∈ Finset.range M, ε j ^ 2 ≤ σ) :
    ∀ f ∈ A M, a0 * (1 - σ) * v f ≤ e f := fun f hf => by
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ha.le) (v0 f)) (ladder e0 h ha hb hs M f hf)
  have ba : 0 < b - a0 := sub_pos.2 hb
  have := one_sub_sum (fun j => b / (b - a0) * ε j ^ 2) (fun j => by have := ha.trans hb; positivity) hs M
  rw [← Finset.mul_sum] at this
  linarith

section Gauge
variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {n p : ℕ} [NeZero n] [NeZero p]

/-- The variance in the Wilson measure. -/
def var (β : ℝ) (F : C(GaugeConfig G (RTorus n S), ℂ)) : ℝ :=
  ∫ U, ‖F U - ∫ V, F V ∂(ymMeasureG G (Site := RTorus n S) β)‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)

/-- The average over the links of one row, with the links outside fixed. -/
def rowAvg (p D : ℕ) [NeZero p] (R : ℕ) (β : ℝ) (w : ZMod p) : C(GaugeConfig G (RTorus n S), ℂ) →ₗ[ℂ] C(GaugeConfig G (RTorus n S), ℂ) :=
  E (haarG G) (row (p := p) D R) (fun w => wt β (row D R w)) (fun _ _ => Real.exp_pos _) w

/-- The energy: the sum over the rows of what an average over the row removes. -/
def energy (p D : ℕ) [NeZero p] (R : ℕ) (β : ℝ) (F : C(GaugeConfig G (RTorus n S), ℂ)) : ℝ :=
  ∑ w, ∫ U, ‖F U - rowAvg p D R β w F U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)

/-- The average is the best approximation by a function that does not depend on the row. -/
lemma best {β : ℝ} (hβ : 0 ≤ β) (D R : ℕ) (w : ZMod p) (F F' : C(GaugeConfig G (RTorus n S), ℂ)) (h : Dep (row D R w)ᶜ F') :
    ∫ U, ‖F U - rowAvg p D R β w F U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β) ≤ ∫ U, ‖F U - F' U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β) := by
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  let μ := ymMeasureG G (Site := RTorus n S) β
  have hs := BoxDecay.symm (haarG G) (row (p := p) (n := n) (S := S) D R) (fun w => wt β (row D R w)) (fun w => rest β (row D R w)) (fun _ _ => Real.exp_pos _) (fun w => rest_dep β _) μ (fun w F => law_split hβ _ F)
  have hi : ∀ (b : ZMod p) (f : C(GaugeConfig G (RTorus n S), ℂ)), rowAvg p D R β b (rowAvg p D R β b f) = rowAvg p D R β b f := fun b f => avg_idem (haarG G) (row (p := p) D R b) (wt β (row D R b)) (fun _ => Real.exp_pos _) f
  have a1 := BoxProj.contr' (J μ) (rowAvg (G := G) (n := n) (S := S) p D R β) hs hi w (F - F')
  have a2 : rowAvg p D R β w F' = F' := avg_off (haarG G) (row (p := p) D R w) (wt β (row D R w)) (fun _ => Real.exp_pos _) h
  have a3 : F - F' - rowAvg p D R β w (F - F') = F - rowAvg p D R β w F := by rw [map_sub, a2]; abel
  rw [a3] at a1
  have a4 := pow_le_pow_left₀ (norm_nonneg _) a1 2
  rw [J_norm, J_norm] at a4
  exact a4

/-- **Scales give the row inequality.** If the functions of the gauge field split into `M` scales, with the constant `a0` for the slowest and `b` for the others, and the squares of the couplings have a
sum with `b / (b - a0) * ∑ ε² ≤ 1/2`, the row inequality holds with the constant `2 / a0`. The number of scales and the mesh do not enter. -/
theorem rows_of_scales {β : ℝ} (hβ : 0 ≤ β) {D R M : ℕ} {A : ℕ → Set C(GaugeConfig G (RTorus n S), ℂ)} {a0 b : ℝ} {ε : ℕ → ℝ}
    (h : Scales (var β) (energy p D R β) A a0 b ε) (all : ∀ F, F ∈ A M) (ha : 0 < a0) (hb : a0 < b) (hs : ∀ j, b / (b - a0) * ε j ^ 2 ≤ 1)
    (hσ : b / (b - a0) * ∑ j ∈ Finset.range M, ε j ^ 2 ≤ 1 / 2) : RowVariance p D G n S β R (2 / a0) := by
  intro F F' hF'
  have v0 : ∀ F : C(GaugeConfig G (RTorus n S), ℂ), 0 ≤ var β F := fun F => integral_nonneg fun U => sq_nonneg _
  have e0 : ∀ F : C(GaugeConfig G (RTorus n S), ℂ), 0 ≤ energy p D R β F := fun F => Finset.sum_nonneg fun w _ => integral_nonneg fun U => sq_nonneg _
  have k := ladder_sum e0 h v0 ha hb hs hσ F (all F)
  have k2 : energy p D R β F ≤ ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β) := Finset.sum_le_sum fun w _ => best hβ D R w F (F' w) (hF' w)
  change var β F ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

end Gauge
end YMGap.Ladder
end
#print axioms YMGap.Ladder.ladder_sum
#print axioms YMGap.Ladder.rows_of_scales

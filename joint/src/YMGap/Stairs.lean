import YMGap.Ladder

/-! # Scales of the gauge field from nested sets of links

Let `Λ 0 ⊆ Λ 1 ⊆ …` be sets of links, and let `f_j` be what the average given the links in `Λ j` knows about `f` and the average given `Λ (j - 1)` does not. These parts are
orthogonal, so the variance of `f` is the sum of their variances. If the energies of two parts are coupled by at most `ε i j` and the matrix `ε` has norm `ρ < 1`, in the sense of a weighted row sum, the
constants of the parts give the constant of the whole with a loss `1 - ρ`. The sum of all couplings does not enter. -/

set_option autoImplicit false
open MeasureTheory Filter Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
open YMGap.Crude YMGap.BoxAvg YMGap.BoxDecay YMGap.Stretch YMGap.Rows YMGap.Ladder
open scoped Topology InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Stairs

/-- A weighted row sum bounds a quadratic form. -/
lemma schur {ι : Type*} [Fintype ι] {ε : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ ε i j) (hs : ∀ i j, ε i j = ε j i) {p : ι → ℝ} (hp : ∀ i, 0 < p i) {ρ : ℝ}
    (h : ∀ i, ∑ j, ε i j * p j ≤ ρ * p i) (x : ι → ℝ) : ∑ i, ∑ j, ε i j * (x i * x j) ≤ ρ * ∑ i, x i ^ 2 := by
  have pt : ∀ i j, ε i j * (x i * x j) ≤ ε i j * p j * (x i ^ 2 / p i) / 2 + ε j i * p i * (x j ^ 2 / p j) / 2 := fun i j => by
    have a := hp i; have b := hp j
    have : ε i j * p j * (x i ^ 2 / p i) / 2 + ε j i * p i * (x j ^ 2 / p j) / 2 - ε i j * (x i * x j) = ε i j / (2 * p i * p j) * (p j * x i - p i * x j) ^ 2 := by
      rw [hs j i]; field_simp; ring
    have : 0 ≤ ε i j / (2 * p i * p j) * (p j * x i - p i * x j) ^ 2 := by have := h0 i j; positivity
    linarith
  have s1 : ∑ i, ∑ j, ε i j * p j * (x i ^ 2 / p i) / 2 ≤ ρ * (∑ i, x i ^ 2) / 2 := by
    simp_rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) two_pos.le
    have a := hp i
    calc (∑ j, ε i j * p j) * (x i ^ 2 / p i) ≤ ρ * p i * (x i ^ 2 / p i) := mul_le_mul_of_nonneg_right (h i) (by positivity)
      _ = ρ * x i ^ 2 := by field_simp
  have s2 : ∑ i, ∑ j, ε j i * p i * (x j ^ 2 / p j) / 2 = ∑ i, ∑ j, ε i j * p j * (x i ^ 2 / p i) / 2 := Finset.sum_comm
  calc _ ≤ ∑ i, ∑ j, (ε i j * p j * (x i ^ 2 / p i) / 2 + ε j i * p i * (x j ^ 2 / p j) / 2) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pt i j
    _ = ∑ i, ∑ j, ε i j * p j * (x i ^ 2 / p i) / 2 + ∑ i, ∑ j, ε j i * p i * (x j ^ 2 / p j) / 2 := by simp_rw [Finset.sum_add_distrib]
    _ ≤ _ := by rw [s2]; linarith

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {n p : ℕ} [NeZero n] [NeZero p]

/-- The average given the links in `Λ`. -/
def given (β : ℝ) (Λ : Set (Link (RTorus n S))) : C(GaugeConfig G (RTorus n S), ℂ) →ₗ[ℂ] C(GaugeConfig G (RTorus n S), ℂ) :=
  avg (haarG G) Λᶜ (wt β Λᶜ) fun _ => Real.exp_pos _

/-- The part of `f` at scale `j`. -/
def part (β : ℝ) (Λ : ℕ → Set (Link (RTorus n S))) (f : C(GaugeConfig G (RTorus n S), ℂ)) : ℕ → C(GaugeConfig G (RTorus n S), ℂ)
  | 0 => given β (Λ 0) f
  | j + 1 => given β (Λ (j + 1)) f - given β (Λ j) f

lemma part_sum (β : ℝ) (Λ : ℕ → Set (Link (RTorus n S))) (f : C(GaugeConfig G (RTorus n S), ℂ)) (M : ℕ) : ∑ j ∈ Finset.range (M + 1), part β Λ f j = given β (Λ M) f := by
  induction M with
  | zero => simp [part]
  | succ M ih => rw [Finset.sum_range_succ, ih, part]; abel

lemma given_all (β : ℝ) (f : C(GaugeConfig G (RTorus n S), ℂ)) : given β Set.univ f = f :=
  avg_off (haarG G) _ _ _ fun U V h => by rw [show U = V from funext fun e => h e (by simp)]

lemma given_symm {β : ℝ} (hβ : 0 ≤ β) (Λ : Set (Link (RTorus n S))) (f g : C(GaugeConfig G (RTorus n S), ℂ)) :
    have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
    ⟪J (ymMeasureG G (Site := RTorus n S) β) (given β Λ f), J (ymMeasureG G (Site := RTorus n S) β) g⟫_ℂ =
      ⟪J (ymMeasureG G (Site := RTorus n S) β) f, J (ymMeasureG G (Site := RTorus n S) β) (given β Λ g)⟫_ℂ := by
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  exact BoxDecay.symm (haarG G) (fun _ : Unit => Λᶜ) (fun _ => wt β Λᶜ) (fun _ => rest β Λᶜ) (fun _ _ => Real.exp_pos _) (fun _ => rest_dep β _) _ (fun _ F => law_split hβ _ F) () f g

lemma pyth_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {x y z : H} (h : z = x + y) (o : ⟪x, y⟫_ℂ = 0) : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [h, @norm_add_sq ℂ, o]; simp

lemma var_N {β : ℝ} (hβ : 0 ≤ β) (f : C(GaugeConfig G (RTorus n S), ℂ)) :
    have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
    var β f = ‖N (ymMeasureG G (Site := RTorus n S) β) f‖ ^ 2 := by
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  exact (N_norm (ymMeasureG G (Site := RTorus n S) β) f).symm

section
variable {ι X : Type*} [Fintype ι] [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure (ι → X)) [IsProbabilityMeasure μ]

/-- Orthogonal parts with one of them orthogonal to the constants: the variances add. -/
lemma N_step (P Q : C(ι → X, ℂ)) (o : ⟪J μ P, J μ (Q - P)⟫_ℂ = 0) (o1 : ⟪J μ 1, J μ (Q - P)⟫_ℂ = 0) : ‖N μ P‖ ^ 2 + ‖N μ (Q - P)‖ ^ 2 = ‖N μ Q‖ ^ 2 := by
  have m0 : mean μ (Q - P) = 0 := by rw [J_inner, star_one, mul_one] at o1; exact o1
  refine pyth_step (by rw [← map_add, add_sub_cancel]) ?_
  rw [N_apply μ (Q - P), m0, zero_smul, sub_zero, N_apply, inner_sub_left, inner_smul_left, o, o1, mul_zero, sub_zero]
end

lemma given_orth {β : ℝ} (hβ : 0 ≤ β) {A B : Set (Link (RTorus n S))} (h : A ⊆ B) (g f : C(GaugeConfig G (RTorus n S), ℂ)) (dg : Dep A g) :
    have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
    ⟪J (ymMeasureG G (Site := RTorus n S) β) g, J (ymMeasureG G (Site := RTorus n S) β) (given β B f - given β A f)⟫_ℂ = 0 := by
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  have off : ∀ C : Set (Link (RTorus n S)), A ⊆ C → given β C g = g := fun C hC => avg_off (haarG G) _ _ _ (dg.mono (by rw [compl_compl]; exact hC))
  intro _
  rw [map_sub, inner_sub_right, ← given_symm hβ, ← given_symm hβ, off B h, off A subset_rfl, sub_self]

/-- **The variance is the sum over the scales.** -/
lemma var_sum {β : ℝ} (hβ : 0 ≤ β) {Λ : ℕ → Set (Link (RTorus n S))} (mono : Monotone Λ) (f : C(GaugeConfig G (RTorus n S), ℂ)) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), var β (part β Λ f j) = var β (given β (Λ M) f) := by
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  induction M with
  | zero => simp [part]
  | succ M ih =>
    have dP : Dep (Λ M) (given β (Λ M) f) := by have h := avg_dep_off (haarG G) (Λ M)ᶜ (wt β (Λ M)ᶜ) (fun _ => Real.exp_pos _) f; rwa [compl_compl] at h
    have d1 : Dep (Λ M) (1 : C(GaugeConfig G (RTorus n S), ℂ)) := fun _ _ _ => rfl
    have s := N_step (ymMeasureG G (Site := RTorus n S) β) _ _ (given_orth hβ (mono (Nat.le_succ M)) _ f dP) (given_orth hβ (mono (Nat.le_succ M)) _ f d1)
    rw [Finset.sum_range_succ, ih, part, var_N hβ, var_N hβ, var_N hβ]
    exact s

/-- The coupling of the energies of two functions. -/
def cross (p D : ℕ) [NeZero p] (R : ℕ) {β : ℝ} (hβ : 0 ≤ β) (f g : C(GaugeConfig G (RTorus n S), ℂ)) : ℝ :=
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  ∑ w, (⟪J (ymMeasureG G (Site := RTorus n S) β) (f - rowAvg p D R β w f), J (ymMeasureG G (Site := RTorus n S) β) (g - rowAvg p D R β w g)⟫_ℂ).re

lemma cross_self {β : ℝ} (hβ : 0 ≤ β) (D R : ℕ) (f : C(GaugeConfig G (RTorus n S), ℂ)) : cross p D R hβ f f = Ladder.energy p D R β f := by
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  exact Finset.sum_congr rfl fun w _ => by rw [Patch.self_re, J_norm]; rfl

lemma energy_sum {β : ℝ} (hβ : 0 ≤ β) (D R : ℕ) {ι : Type*} [Fintype ι] (F : ι → C(GaugeConfig G (RTorus n S), ℂ)) :
    Ladder.energy p D R β (∑ i, F i) = ∑ i, ∑ j, cross p D R hβ (F i) (F j) := by
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  rw [← cross_self hβ]
  unfold cross
  have e : ∀ w, J (ymMeasureG G (Site := RTorus n S) β) ((∑ i, F i) - rowAvg p D R β w (∑ i, F i)) = ∑ i, J (ymMeasureG G (Site := RTorus n S) β) (F i - rowAvg p D R β w (F i)) := fun w => by
    rw [map_sum, ← Finset.sum_sub_distrib, map_sum]
  simp_rw [e, sum_inner, inner_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- **The Staircase Theorem.** The parts of the gauge field at the scales `0, …, M` are orthogonal. If each has the constant `a` and the couplings `ε i j` have a weighted row sum `ρ < 1`, the
row inequality holds with the constant `1 / (a (1 - ρ))`, for any number of scales. The constant `a` and the couplings are hypotheses. -/
theorem rows_of_stairs {β : ℝ} (hβ : 0 ≤ β) {D R M : ℕ} {Λ : ℕ → Set (Link (RTorus n S))} (mono : Monotone Λ) (top : Λ M = Set.univ) {a ρ : ℝ} (ha : 0 < a) (h1 : ρ < 1)
    (one : ∀ (f : C(GaugeConfig G (RTorus n S), ℂ)) (j : Fin (M + 1)), a * var β (part β Λ f j) ≤ Ladder.energy p D R β (part β Λ f j))
    {ε : Fin (M + 1) → Fin (M + 1) → ℝ} (e0 : ∀ i j, 0 ≤ ε i j) (es : ∀ i j, ε i j = ε j i)
    (pair : ∀ (f : C(GaugeConfig G (RTorus n S), ℂ)) (i j : Fin (M + 1)), i ≠ j →
      -(ε i j * (Real.sqrt (Ladder.energy p D R β (part β Λ f i)) * Real.sqrt (Ladder.energy p D R β (part β Λ f j)))) ≤ cross p D R hβ (part β Λ f i) (part β Λ f j))
    {q : Fin (M + 1) → ℝ} (hq : ∀ i, 0 < q i) (sum : ∀ i, ∑ j, ε i j * q j ≤ ρ * q i) : RowVariance p D G n S β R (1 / (a * (1 - ρ))) := by
  classical
  intro F F' hF'
  have en0 : ∀ F : C(GaugeConfig G (RTorus n S), ℂ), 0 ≤ Ladder.energy p D R β F := fun F => Finset.sum_nonneg fun w _ => integral_nonneg fun U => sq_nonneg _
  have tot : F = ∑ i : Fin (M + 1), part β Λ F i := by rw [Fin.sum_univ_eq_sum_range (fun j => part β Λ F j) (M + 1), part_sum, top, given_all]
  have v : var β F = ∑ i : Fin (M + 1), var β (part β Λ F i) := by rw [Fin.sum_univ_eq_sum_range (fun j => var β (part β Λ F j)) (M + 1), var_sum hβ mono, top, given_all]
  let x : Fin (M + 1) → ℝ := fun i => Real.sqrt (Ladder.energy p D R β (part β Λ F i))
  have xx : ∀ i, x i ^ 2 = Ladder.energy p D R β (part β Λ F i) := fun i => Real.sq_sqrt (en0 _)
  have low : ∀ i j, (if i = j then x i ^ 2 else 0) - ε i j * (x i * x j) ≤ cross p D R hβ (part β Λ F i) (part β Λ F j) := fun i j => by
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, cross_self, xx]
      have : 0 ≤ ε i i * (x i * x i) := mul_nonneg (e0 i i) (mul_self_nonneg _)
      linarith
    · rw [if_neg h, zero_sub]; exact pair F i j h
  have e : (1 - ρ) * ∑ i, x i ^ 2 ≤ Ladder.energy p D R β F := by
    nth_rewrite 1 [tot]
    rw [energy_sum hβ]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => low i j)
    simp_rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    linarith [schur e0 es hq sum x]
  have v2 : a * var β F ≤ ∑ i, x i ^ 2 := by rw [v, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by rw [xx]; exact one F i
  have k2 : Ladder.energy p D R β F ≤ ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β) := Finset.sum_le_sum fun w _ => best hβ D R w F (F' w) (hF' w)
  have r0 : 0 < 1 - ρ := sub_pos.2 h1
  change var β F ≤ _
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos ha r0)]
  nlinarith [mul_le_mul_of_nonneg_left v2 r0.le]

end YMGap.Stairs
end
#print axioms YMGap.Stairs.var_sum
#print axioms YMGap.Stairs.rows_of_stairs

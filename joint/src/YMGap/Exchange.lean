import YMGap.TwoTime

/-! # The box number is the mean square cost of an exchange

Take two strips of `N` time steps and exchange their right ends. The relative change of the weight, squared and averaged over all ends, is `2 (1 - exp (-A))`, where
`A = 2 log Z(2N) - log Z(4N)` is the number of the box test. So the box test asks that an exchange costs little on average, and the estimate behind `Wall.rows_of_gap` asks
the same for all ends at once. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.TwoTime
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Exchange

section General
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {k : X × X → ℝ}

lemma bdd_int {f : X → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)

lemma three {u v w : X → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ) :
    ∫ x, (u x + v x - w x) ∂μ = ∫ x, u x ∂μ + ∫ x, v x ∂μ - ∫ x, w x ∂μ := by
  have h := integral_sub (hu.add hv) hw
  simp only [Pi.add_apply] at h
  rw [h, integral_add hu hv]

/-- Two functions on one space: the exchange is a Gram determinant. -/
lemma gram {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (f1 : ∀ x, |f x| ≤ 1) (g1 : ∀ x, |g x| ≤ 1) :
    ∫ y, ∫ y', (f y * g y' - f y' * g y) ^ 2 ∂μ ∂μ = 2 * ((∫ y, f y * f y ∂μ) * ∫ y, g y * g y ∂μ) - 2 * (∫ y, f y * g y ∂μ) ^ 2 := by
  have b : ∀ {u v : X → ℝ}, (∀ x, |u x| ≤ 1) → (∀ x, |v x| ≤ 1) → ∀ x, |u x * v x| ≤ 1 := fun hu hv x => by
    rw [abs_mul]; exact mul_le_one₀ (hu x) (abs_nonneg _) (hv x)
  have iff : Integrable (fun y => f y * f y) μ := bdd_int μ (hf.mul hf) (b f1 f1)
  have igg : Integrable (fun y => g y * g y) μ := bdd_int μ (hg.mul hg) (b g1 g1)
  have ifg : Integrable (fun y => f y * g y) μ := bdd_int μ (hf.mul hg) (b f1 g1)
  set a := ∫ y, f y * f y ∂μ with ha
  set c := ∫ y, g y * g y ∂μ with hc
  set m := ∫ y, f y * g y ∂μ with hm
  have h1 : ∀ y, ∫ y', (f y * g y' - f y' * g y) ^ 2 ∂μ = f y * f y * c + g y * g y * a - 2 * (f y * g y) * m := fun y => by
    have e : ∀ y', (f y * g y' - f y' * g y) ^ 2 = f y * f y * (g y' * g y') + g y * g y * (f y' * f y') - 2 * (f y * g y) * (f y' * g y') := fun y' => by ring
    simp_rw [e]
    rw [three μ (igg.const_mul _) (iff.const_mul _) (ifg.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [h1]
  have h2 : ∀ y, 2 * (f y * g y) * m = (f y * g y) * (2 * m) := fun y => by ring
  simp_rw [h2]
  rw [three μ (iff.mul_const _) (igg.mul_const _) (ifg.mul_const _), integral_mul_const, integral_mul_const, integral_mul_const,
    ← ha, ← hc, ← hm]
  ring

end General

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β : ℝ}

/-- Two powers of the kernel, one after the other. -/
lemma chain_rule (hβ : 0 ≤ β) (n r : ℕ) (x y : SConfigG G S) :
    ∫ z, kpowG G β n (x, z) * kpowG G β r (y, z) ∂(sHaarG G (S := S)) = kpowG G β (n + 1 + r) (x, y) := by
  have h := wk_spot (S := S) hβ (b := fun _ => (1 : ℝ)) measurable_const (B := 1) (fun _ => by simp) r n x y
  have e : spot (fun _ : SConfigG G S => (1 : ℝ)) (n + 1 + r) n = fun _ _ => 1 := by funext i; simp [spot]
  rw [e, wk_one] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [mul_one]
  rw [kpow_symm hβ r y z]

/-- The cost of an exchange of the right ends of two strips of `n + 1` steps. -/
def cost (β : ℝ) (n : ℕ) (x x' y y' : SConfigG G S) : ℝ := kpowG G β n (x, y) * kpowG G β n (x', y') - kpowG G β n (x, y') * kpowG G β n (x', y)

/-- The mean square cost. -/
def meanCost (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) (n : ℕ) : ℝ :=
  ∫ x, ∫ x', ∫ y, ∫ y', cost (G := G) (S := S) β n x x' y y' ^ 2 ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S))

/-- **The Exchange Identity.** -/
theorem exchange (hβ : 0 ≤ β) (n : ℕ) :
    meanCost G S β n = 2 * partitionG G (Site := RTorus (2 * (n + 1)) S) β ^ 2 - 2 * partitionG G (Site := RTorus (4 * (n + 1)) S) β := by
  have row : ∀ x : SConfigG G S, Measurable fun y => kpowG G β n (x, y) := fun x => (measurable_kpow β n).comp measurable_prodMk_left
  have h1 : ∀ x x' : SConfigG G S, ∫ y, ∫ y', cost β n x x' y y' ^ 2 ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) =
      2 * (kpowG G β (n + 1 + n) (x, x) * kpowG G β (n + 1 + n) (x', x')) - 2 * kpowG G β (n + 1 + n) (x, x') ^ 2 := fun x x' => by
    have h := gram (sHaarG G (S := S)) (row x) (row x') (fun y => abs_kpow_le hβ n _) (fun y => abs_kpow_le hβ n _)
    rw [chain_rule hβ, chain_rule hβ, chain_rule hβ] at h
    exact h
  have row2 : ∀ x : SConfigG G S, Measurable fun y => kpowG G β (n + 1 + n) (x, y) := fun x => (measurable_kpow β _).comp measurable_prodMk_left
  have dia : Measurable fun x : SConfigG G S => kpowG G β (n + 1 + n) (x, x) := (measurable_kpow β _).comp (measurable_id.prodMk measurable_id)
  have b2 : ∀ p : SConfigG G S × SConfigG G S, |kpowG G β (n + 1 + n) p| ≤ 1 := abs_kpow_le hβ _
  have idia := bdd_int (sHaarG G (S := S)) dia (fun x => b2 _)
  have h2 : ∀ x : SConfigG G S, ∫ x', (2 * (kpowG G β (n + 1 + n) (x, x) * kpowG G β (n + 1 + n) (x', x')) - 2 * kpowG G β (n + 1 + n) (x, x') ^ 2) ∂(sHaarG G (S := S)) =
      2 * (kpowG G β (n + 1 + n) (x, x) * ∫ a, kpowG G β (n + 1 + n) (a, a) ∂(sHaarG G (S := S))) - 2 * kpowG G β (n + 1 + n + 1 + (n + 1 + n)) (x, x) := fun x => by
    have i2 : Integrable (fun x' => kpowG G β (n + 1 + n) (x, x') ^ 2) (sHaarG G (S := S)) :=
      bdd_int _ ((row2 x).pow_const 2) (C := 1) (fun y => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (b2 _))
    rw [integral_sub ((idia.const_mul _).const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, ← chain_rule hβ (n + 1 + n) (n + 1 + n) x x]
    simp_rw [sq]
  have dia4 : Measurable fun x : SConfigG G S => kpowG G β (n + 1 + n + 1 + (n + 1 + n)) (x, x) := (measurable_kpow β _).comp (measurable_id.prodMk measurable_id)
  have i4 := bdd_int (sHaarG G (S := S)) dia4 (fun x => abs_kpow_le hβ _ _)
  have part : ∀ (m N : ℕ) [NeZero N], N = m + 1 → partitionG G (Site := RTorus N S) β = ∫ a, kpowG G β m (a, a) ∂(sHaarG G (S := S)) := by
    rintro m _ _ rfl; exact partition_eq_trace hβ
  unfold meanCost
  simp_rw [h1, h2]
  rw [integral_sub ((idia.mul_const _).const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul, integral_mul_const,
    part (n + 1 + n) (2 * (n + 1)) (by ring), part (n + 1 + n + 1 + (n + 1 + n)) (4 * (n + 1)) (by ring)]
  ring

/-- The number of the box test, for the length `2 (n + 1)` in time and its double. -/
def number (G : UGroup d) (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) (n : ℕ) : ℝ :=
  2 * Real.log (partitionG G (Site := RTorus (2 * (n + 1)) S) β) - Real.log (partitionG G (Site := RTorus (4 * (n + 1)) S) β)

lemma exp_number (hβ : 0 ≤ β) (n : ℕ) :
    Real.exp (-number G S β n) = partitionG G (Site := RTorus (4 * (n + 1)) S) β / partitionG G (Site := RTorus (2 * (n + 1)) S) β ^ 2 := by
  have h2 : 0 < partitionG G (Site := RTorus (2 * (n + 1)) S) β := partition_pos hβ
  have h4 : 0 < partitionG G (Site := RTorus (4 * (n + 1)) S) β := partition_pos hβ
  unfold number
  rw [show -(2 * Real.log (partitionG G (Site := RTorus (2 * (n + 1)) S) β) - Real.log (partitionG G (Site := RTorus (4 * (n + 1)) S) β)) =
    Real.log (partitionG G (Site := RTorus (4 * (n + 1)) S) β) - Real.log (partitionG G (Site := RTorus (2 * (n + 1)) S) β ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_sub, Real.exp_log h4, Real.exp_log (by positivity)]

/-- **The mean square cost of an exchange, relative to the weight, is the box number in another form.** -/
theorem mean_cost (hβ : 0 ≤ β) (n : ℕ) :
    meanCost G S β n / partitionG G (Site := RTorus (2 * (n + 1)) S) β ^ 2 = 2 * (1 - Real.exp (-number G S β n)) := by
  have h2 : 0 < partitionG G (Site := RTorus (2 * (n + 1)) S) β := partition_pos hβ
  rw [exp_number hβ, exchange hβ]; field_simp

/-- **Cheap for all ends gives cheap on average.** If every exchange costs at most the fraction `δ`, the box number is small. -/
theorem number_of_worst (hβ : 0 ≤ β) (n : ℕ) {δ : ℝ}
    (h : ∀ x x' y y' : SConfigG G S, |cost β n x x' y y'| ≤ δ * (kpowG G β n (x, y') * kpowG G β n (x', y))) : 1 - δ ^ 2 / 2 ≤ Real.exp (-number G S β n) := by
  have row : ∀ x : SConfigG G S, Measurable fun y => kpowG G β n (x, y) := fun x => (measurable_kpow β n).comp measurable_prodMk_left
  have b : ∀ p : SConfigG G S × SConfigG G S, |kpowG G β n p| ≤ 1 := abs_kpow_le hβ _
  have b2 : ∀ p : SConfigG G S × SConfigG G S, |kpowG G β (n + 1 + n) p| ≤ 1 := abs_kpow_le hβ _
  have sqi : ∀ x : SConfigG G S, Integrable (fun y => kpowG G β n (x, y) * kpowG G β n (x, y)) (sHaarG G (S := S)) := fun x =>
    bdd_int _ ((row x).mul (row x)) (C := 1) fun y => by rw [abs_mul]; exact mul_le_one₀ (b _) (abs_nonneg _) (b _)
  have pt : ∀ x x' y y' : SConfigG G S, cost β n x x' y y' ^ 2 ≤ δ ^ 2 * (kpowG G β n (x', y) * kpowG G β n (x', y)) * (kpowG G β n (x, y') * kpowG G β n (x, y')) := fun x x' y y' => by
    have := pow_le_pow_left₀ (abs_nonneg _) (h x x' y y') 2
    rw [sq_abs] at this
    exact this.trans_eq (by ring)
  have l1 : ∀ x x' : SConfigG G S, ∫ y, ∫ y', cost β n x x' y y' ^ 2 ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) ≤
      δ ^ 2 * kpowG G β (n + 1 + n) (x', x') * kpowG G β (n + 1 + n) (x, x) := fun x x' => by
    have r : ∫ y, ∫ y', δ ^ 2 * (kpowG G β n (x', y) * kpowG G β n (x', y)) * (kpowG G β n (x, y') * kpowG G β n (x, y')) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) =
        δ ^ 2 * kpowG G β (n + 1 + n) (x', x') * kpowG G β (n + 1 + n) (x, x) := by
      simp_rw [integral_const_mul, chain_rule hβ]
      rw [integral_mul_const, integral_const_mul, chain_rule hβ]
    rw [← r]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => integral_nonneg fun y' => sq_nonneg _) ?_ (Eventually.of_forall fun y => ?_)
    · simp_rw [integral_const_mul]
      exact ((sqi x').const_mul _).mul_const _
    · exact integral_mono_of_nonneg (Eventually.of_forall fun y' => sq_nonneg _) ((sqi x).const_mul _) (Eventually.of_forall fun y' => pt x x' y y')
  have dia : Measurable fun x : SConfigG G S => kpowG G β (n + 1 + n) (x, x) := (measurable_kpow β _).comp (measurable_id.prodMk measurable_id)
  have idia := bdd_int (sHaarG G (S := S)) dia (fun x => b2 _)
  have part : ∀ (m N : ℕ) [NeZero N], N = m + 1 → partitionG G (Site := RTorus N S) β = ∫ a, kpowG G β m (a, a) ∂(sHaarG G (S := S)) := by
    rintro m _ _ rfl; exact partition_eq_trace hβ
  have l2 : meanCost G S β n ≤ δ ^ 2 * partitionG G (Site := RTorus (2 * (n + 1)) S) β ^ 2 := by
    have r : ∫ x, ∫ x', δ ^ 2 * kpowG G β (n + 1 + n) (x', x') * kpowG G β (n + 1 + n) (x, x) ∂(sHaarG G (S := S)) ∂(sHaarG G (S := S)) =
        δ ^ 2 * partitionG G (Site := RTorus (2 * (n + 1)) S) β ^ 2 := by
      simp_rw [integral_mul_const, integral_const_mul]
      rw [part (n + 1 + n) (2 * (n + 1)) (by ring)]; ring
    rw [← r]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => integral_nonneg fun x' => integral_nonneg fun y => integral_nonneg fun y' => sq_nonneg _) ?_ (Eventually.of_forall fun x => ?_)
    · simp_rw [integral_mul_const]
      exact idia.const_mul _
    · exact integral_mono_of_nonneg (Eventually.of_forall fun x' => integral_nonneg fun y => integral_nonneg fun y' => sq_nonneg _) ((idia.const_mul _).mul_const _)
        (Eventually.of_forall fun x' => l1 x x')
  have h2 : 0 < partitionG G (Site := RTorus (2 * (n + 1)) S) β := partition_pos hβ
  have m := mean_cost (G := G) (S := S) hβ n
  have : meanCost G S β n / partitionG G (Site := RTorus (2 * (n + 1)) S) β ^ 2 ≤ δ ^ 2 := (div_le_iff₀ (by positivity)).2 l2
  linarith

/-- The constant `1/4` that gives the row inequality in `Wall.rows_of_forget` is already below the level `0.058` of the box test. -/
theorem test_of_worst (hβ : 0 ≤ β) (n : ℕ)
    (h : ∀ x x' y y' : SConfigG G S, |cost β n x x' y y'| ≤ 1 / 4 * (kpowG G β n (x, y') * kpowG G β n (x', y))) : number G S β n ≤ 0.033 := by
  have a := number_of_worst hβ n h
  have b : Real.exp (-number G S β n) * Real.exp (number G S β n) = 1 := by rw [← Real.exp_add]; simp
  have c := Real.add_one_le_exp (number G S β n)
  have p := Real.exp_pos (number G S β n)
  have e : Real.exp (number G S β n) ≤ 32 / 31 := by rw [le_div_iff₀ (by norm_num)]; norm_num at a; nlinarith
  norm_num at c ⊢
  linarith

end YMGap.Exchange
end
#print axioms YMGap.Exchange.mean_cost
#print axioms YMGap.Exchange.test_of_worst

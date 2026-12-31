import YMGap.Definitions
import YMGap.Laplace
import YMGap.MeanZero
import YMGap.TwoPoint
import YMGap.Energy

/-! # From the mixture of vacua to every vacuum

Lattice expectations converge to the average over all vacua, not to one of them. On one time line the
two-point function of a self-adjoint field in each vacuum is a mixture of decaying exponentials, so it is
nonnegative, decreasing and log-convex. Hence decay of the average forces the same rate in every vacuum. -/

noncomputable section
open OpenAI YangMills
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace YMGap.Lat

/-- Every combination of exponentials which is nonnegative for all energies is nonnegative on `g`. -/
def CM (g : ℝ → ℂ) : Prop := ∀ (n : ℕ) (c δ : Fin n → ℝ), (∀ i, 0 < δ i) →
  (∀ E : ℝ, 0 ≤ E → 0 ≤ ∑ i, c i * Real.exp (-(δ i * E))) → ∃ r : ℝ, 0 ≤ r ∧ ∑ i, (c i : ℂ) * g (δ i) = r

section Real

lemma CM.real {g : ℝ → ℂ} (h : CM g) {τ : ℝ} (hτ : 0 < τ) : 0 ≤ (g τ).re ∧ g τ = ((g τ).re : ℂ) := by
  obtain ⟨r, hr, e⟩ := h 1 (fun _ => 1) (fun _ => τ) (fun _ => hτ) (fun E _ => by simp; positivity)
  simp at e
  rw [e]; simpa using hr

lemma CM.anti {g : ℝ → ℂ} (h : CM g) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : (g b).re ≤ (g a).re := by
  obtain ⟨r, hr, e⟩ := h 2 ![1, -1] ![a, b] (fun i => by fin_cases i <;> simp <;> linarith) (fun E hE => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : Real.exp (-(b * E)) ≤ Real.exp (-(a * E)) := Real.exp_le_exp.2 (by nlinarith)
    linarith)
  have := congrArg Complex.re e
  simp [Fin.sum_univ_two] at this
  linarith

/-- The step of `g` at a whole number. -/
def D (g : ℝ → ℂ) (n : ℕ) : ℝ := (g n).re - (g ((n + 1 : ℕ) : ℝ)).re

lemma CM.D_nonneg {g : ℝ → ℂ} (h : CM g) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ D g n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact sub_nonneg.2 (h.anti this (by push_cast; linarith))

lemma CM.D_sq {g : ℝ → ℂ} (h : CM g) {n : ℕ} (hn : 1 ≤ n) : D g (n + 1) ^ 2 ≤ D g n * D g (n + 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ t : ℝ, 0 ≤ D g (n + 2) * (t * t) + (2 * D g (n + 1)) * t + D g n := fun t => by
    obtain ⟨r, hr, e⟩ := h 4 ![1, 2 * t - 1, t ^ 2 - 2 * t, -t ^ 2]
      ![(n : ℝ), ((n + 1 : ℕ) : ℝ), ((n + 2 : ℕ) : ℝ), ((n + 3 : ℕ) : ℝ)]
      (fun i => by fin_cases i <;> simp <;> linarith) (fun E hE => by
        simp only [Fin.sum_univ_four, Matrix.cons_val]
        set x := Real.exp (-E) with hx
        have hx0 : 0 < x := Real.exp_pos _
        have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        have ex : ∀ j : ℕ, Real.exp (-((j : ℝ) * E)) = x ^ j := fun j => by
          rw [hx, ← Real.exp_nat_mul]; congr 1; ring
        rw [ex, ex, ex, ex]
        have e1 : 1 * x ^ n + (2 * t - 1) * x ^ (n + 1) + (t ^ 2 - 2 * t) * x ^ (n + 2) + -t ^ 2 * x ^ (n + 3) =
          x ^ n * ((1 - x) * (1 + t * x) ^ 2) := by ring
        rw [e1]
        exact mul_nonneg (pow_nonneg hx0.le _) (mul_nonneg (by linarith) (sq_nonneg _)))
    have h1 := congrArg Complex.re e
    simp only [Fin.sum_univ_four, Matrix.cons_val, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h1
    have : D g (n + 2) * (t * t) + (2 * D g (n + 1)) * t + D g n = r := by
      rw [← h1]; unfold D; ring
    rw [this]; exact hr
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma CM.grow {g : ℝ → ℂ} (h : CM g) {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 < q) (h0 : 0 < D g n)
    (h1 : q * D g n ≤ D g (n + 1)) (j : ℕ) : q ^ j * D g n ≤ D g (n + j) := by
  have key : ∀ j, 0 < D g (n + j) ∧ q * D g (n + j) ≤ D g (n + j + 1) := fun j => by
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      have p1 : 0 < D g (n + j + 1) := (mul_pos hq ih.1).trans_le ih.2
      refine ⟨p1, ?_⟩
      have h2 := h.D_sq (n := n + j) (by omega)
      change q * D g (n + j + 1) ≤ D g (n + j + 2)
      refine le_of_mul_le_mul_left ?_ ih.1
      nlinarith [mul_le_mul_of_nonneg_right ih.2 p1.le]
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ (key j).2
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hq.le]

/-- Contracting steps give exponential approach to a limit at the same rate. -/
lemma CM.approach {g : ℝ → ℂ} (h : CM g) {κ : ℝ} (hκ : 0 < κ)
    (hr : ∀ n : ℕ, 1 ≤ n → D g (n + 1) ≤ Real.exp (-κ) * D g n) :
    ∃ m : ℂ, ∀ τ : ℝ, 1 ≤ τ → ‖g τ - m‖ ≤ (g 1).re * Real.exp (2 * κ) / (1 - Real.exp (-κ)) * Real.exp (-(κ * τ)) := by
  set ρ := Real.exp (-κ) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : 0 < 1 - ρ := sub_pos.2 ((Real.exp_lt_exp.2 (by linarith : -κ < 0)).trans_eq Real.exp_zero)
  let u : ℕ → ℝ := fun n => (g n).re
  have hu : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → u b ≤ u a := fun {a b} ha hab =>
    h.anti (by exact_mod_cast ha) (by exact_mod_cast hab)
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ u n := fun n hn => (h.real (by exact_mod_cast hn)).1
  have hD : ∀ n : ℕ, D g (n + 1) ≤ ρ ^ n * D g 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (hr (n + 1) (by omega)).trans ?_
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih hρ0.le]
  have hlow : ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, u n - D g n / (1 - ρ) ≤ u (n + j) := fun n hn j => by
    have hm : ∀ j, u n - D g n / (1 - ρ) ≤ u (n + j) - D g (n + j) / (1 - ρ) := fun j => by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        refine ih.trans ?_
        have h2 := hr (n + j) (by omega)
        have h3 : u (n + j) - u (n + (j + 1)) = D g (n + j) := rfl
        have h4 : D g (n + j) / (1 - ρ) - D g (n + (j + 1)) / (1 - ρ) ≥ D g (n + j) := by
          rw [← sub_div, ge_iff_le, le_div_iff₀ hρ1]
          change _ ≤ D g (n + j) - D g (n + j + 1)
          linarith
        linarith
    have := hm j
    have h5 : 0 ≤ D g (n + j) / (1 - ρ) := div_nonneg (h.D_nonneg (by omega)) hρ1.le
    linarith
  let m : ℝ := ⨅ n : ℕ, u (n + 1)
  have hbdd : BddBelow (range fun n : ℕ => u (n + 1)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hpos _ (by omega)⟩
  have hm1 : ∀ n : ℕ, 1 ≤ n → m ≤ u n := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ciInf_le hbdd k
  have hm2 : ∀ n : ℕ, 1 ≤ n → u n - D g n / (1 - ρ) ≤ m := fun n hn => le_ciInf fun k => by
    rcases le_total n (k + 1) with hk | hk
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
      rw [hj]; exact hlow n hn j
    · have := div_nonneg (h.D_nonneg hn) hρ1.le
      linarith [hu (a := k + 1) (b := n) (by omega) hk]
  refine ⟨m, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  obtain ⟨n, hn⟩ : ∃ n, ⌊τ⌋₊ = n + 1 := ⟨⌊τ⌋₊ - 1, by have := (Nat.one_le_floor_iff τ).2 hτ; omega⟩
  have b1 : ((n + 1 : ℕ) : ℝ) ≤ τ := by rw [← hn]; exact Nat.floor_le hτ0.le
  have b2 : τ < n + 2 := by have := Nat.lt_floor_add_one τ; rw [hn] at this; push_cast at this; linarith
  have c1 : (g τ).re ≤ u (n + 1) := h.anti (by positivity) b1
  have c2 : m ≤ (g τ).re := (hm1 (n + 2) (by omega)).trans (h.anti hτ0 (by push_cast; linarith))
  have c3 := hm2 (n + 1) (by omega)
  have c4 := hD n
  have c5 : D g 1 ≤ (g 1).re := by
    have := hpos 2 (by omega)
    have e : D g 1 = (g 1).re - u 2 := by simp [D, u]
    rw [e]; linarith
  have hg1 : 0 ≤ (g 1).re := (h.real one_pos).1
  have c6 : ρ ^ n ≤ Real.exp (2 * κ) * Real.exp (-(κ * τ)) := by
    rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  rw [(h.real hτ0).2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have c7 : D g (n + 1) ≤ (g 1).re * (Real.exp (2 * κ) * Real.exp (-(κ * τ))) :=
    c4.trans ((mul_le_mul_of_nonneg_left c5 (by positivity)).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left c6 hg1))
  have c8 : D g (n + 1) / (1 - ρ) ≤ (g 1).re * (Real.exp (2 * κ) * Real.exp (-(κ * τ))) / (1 - ρ) :=
    div_le_div_of_nonneg_right c7 hρ1.le
  calc _ ≤ D g (n + 1) / (1 - ρ) := by linarith
    _ ≤ _ := c8
    _ = _ := by ring

/-- **Decay of an average of such functions forces decay of each of them, at the same rate.** -/
theorem all_decay {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {f : X → ℝ → ℂ} (hf : ∀ x, CM (f x))
    (hc : ∀ n : ℕ, 1 ≤ n → Continuous fun x => f x n) {κ B : ℝ} (hκ : 0 < κ)
    (hd : ∀ n : ℕ, 1 ≤ n → ‖(∫ x, f x n ∂μ) - ∫ x, f x ((n + 1 : ℕ) : ℝ) ∂μ‖ ≤ B * Real.exp (-(κ * n))) :
    ∃ B' : ℝ, ∀ x, ∃ m : ℂ, ∀ τ : ℝ, 1 ≤ τ → ‖f x τ - m‖ ≤ B' * Real.exp (-(κ * τ)) := by
  have hDc : ∀ n : ℕ, 1 ≤ n → Continuous fun x => D (f x) n := fun n hn =>
    (Complex.continuous_re.comp (hc n hn)).sub (Complex.continuous_re.comp (hc (n + 1) (by omega)))
  have int : ∀ {F : Type} [NormedAddCommGroup F] {u : X → F}, Continuous u → SecondCountableTopology F → Integrable u μ := fun {F} _ {u} hu _ => by
    exact hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hI : ∀ n : ℕ, 1 ≤ n → ∫ x, D (f x) n ∂μ ≤ B * Real.exp (-(κ * n)) := fun n hn => by
    refine le_trans (le_of_eq ?_) ((Complex.re_le_norm _).trans (hd n hn))
    have i1 := int (hc n hn) inferInstance
    have i2 := int (hc (n + 1) (by omega)) inferInstance
    rw [← integral_sub i1 i2]
    exact integral_re (i1.sub i2)
  set ρ := Real.exp (-κ) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hrat : ∀ x, ∀ n : ℕ, 1 ≤ n → D (f x) (n + 1) ≤ ρ * D (f x) n := fun x0 n hn => by
    by_contra hh
    push Not at hh
    have h0 : 0 < D (f x0) n := by
      rcases ((hf x0).D_nonneg hn).lt_or_eq with h | h
      · exact h
      · have := (hf x0).D_sq hn
        rw [← h, zero_mul] at this
        rw [← h, mul_zero] at hh
        nlinarith
    obtain ⟨q, hq1, hq2⟩ := exists_between ((lt_div_iff₀ h0).2 hh)
    rw [lt_div_iff₀ h0] at hq2
    have hq0 : 0 < q := hρ0.trans hq1
    let U : Set X := {x | q * D (f x) n < D (f x) (n + 1)} ∩ {x | D (f x0) n / 2 < D (f x) n}
    have hU : IsOpen U := (isOpen_lt (continuous_const.mul (hDc n hn)) (hDc _ (by omega))).inter
      (isOpen_lt continuous_const (hDc n hn))
    have hUp : 0 < μ.real U := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨hU.measure_pos μ ⟨x0, hq2, (by linarith : D (f x0) n / 2 < D (f x0) n)⟩, measure_lt_top _ _⟩
    have hlow : ∀ j : ℕ, μ.real U * (q ^ j * (D (f x0) n / 2)) ≤ B * Real.exp (-(κ * ((n + j : ℕ) : ℝ))) := fun j => by
      refine le_trans ?_ (hI (n + j) (by omega))
      have i1 := int (hDc (n + j) (by omega)) inferInstance
      calc _ = ∫ x in U, q ^ j * (D (f x0) n / 2) ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in U, D (f x) (n + j) ∂μ := by
          refine setIntegral_mono_on (integrable_const _).integrableOn i1.integrableOn hU.measurableSet fun x hx => ?_
          have hx2 : D (f x0) n / 2 < D (f x) n := hx.2
          exact (mul_le_mul_of_nonneg_left hx2.le (by positivity)).trans
            ((hf x).grow hn hq0 ((by linarith : (0:ℝ) < D (f x0) n / 2).trans hx2) (le_of_lt hx.1) j)
        _ ≤ _ := setIntegral_le_integral i1 (Eventually.of_forall fun x => (hf x).D_nonneg (by omega))
    have hgt : 1 < q / ρ := (one_lt_div hρ0).2 hq1
    have ht := tendsto_pow_atTop_atTop_of_one_lt hgt
    obtain ⟨j, hj⟩ := (ht.eventually_gt_atTop (B * Real.exp (-(κ * n)) / (μ.real U * (D (f x0) n / 2)))).exists
    rw [div_lt_iff₀ (by positivity), div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hj
    have h2 := hlow j
    have e : Real.exp (-(κ * ((n + j : ℕ) : ℝ))) = Real.exp (-(κ * n)) * ρ ^ j := by
      rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e] at h2
    linarith
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (hc 1 le_rfl).continuousOn
  have hs : 0 < 1 - ρ := sub_pos.2 ((Real.exp_lt_exp.2 (by linarith : -κ < 0)).trans_eq Real.exp_zero)
  refine ⟨K * Real.exp (2 * κ) / (1 - ρ), fun x => ?_⟩
  obtain ⟨m, hm⟩ := (hf x).approach hκ (hrat x)
  refine ⟨m, fun τ hτ => (hm τ hτ).trans ?_⟩
  have h1 : (f x 1).re ≤ K := (Complex.re_le_norm _).trans (by simpa using hK x (mem_univ x))
  gcongr

end Real

section Line
open YMGap.MeanZero YMGap.Ray
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
variable {A : (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ}

/-- On one time line a two-point function of a field with its adjoint is a mixture of exponentials. -/
theorem line_cm (hT : T.Axioms) {a : L.carrier} (hfix : ∀ x, T.poincare.onLabels (T.poincare.pureTranslation x) a = a)
    (hA : Ok fun q : (Fin 2 → ℂ) × (Fin 2 → Space) => A q.1 q.2)
    (hb : ∀ height : Fin 2 → ℝ, StrictMono height → ∀ tests : Fin 2 → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points 2, A (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation ![T.adjointLabel a, a] tests))) :
    CM fun τ => A ![0, (τ : ℂ) * Complex.I] 0 := by
  intro n c δ hδ hc
  let A' : ℝ → Points 2 → ℂ := fun δ x => A (Hierarchy.complexShift δ ![0, 1] x) (Hierarchy.spatialPoints x)
  have hin : ∀ δ : ℝ, 0 < δ → ![0, (δ : ℂ) * Complex.I] ∈ Hierarchy.orderedTube 2 := fun δ hδ => by
    change StrictMono fun i => ((![0, (δ : ℂ) * Complex.I] : Fin 2 → ℂ) i).im
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [Subsingleton.elim i 0]
    change (0 : ℂ).im < ((δ : ℂ) * Complex.I).im
    simpa using hδ
  have hAc : ∀ δ : ℝ, 0 < δ → Continuous (A' δ) := fun δ hδ0 => by
    rw [← continuousOn_univ]
    refine hA.sm.continuousOn.comp (f := fun x : Points 2 => (Hierarchy.complexShift δ ![0, 1] x, Hierarchy.spatialPoints x)) ?_ fun x _ => ⟨?_, mem_univ _⟩
    · have e : (fun x : Points 2 => (Hierarchy.complexShift δ ![0, 1] x, Hierarchy.spatialPoints x)) =
          fun x => ((fun i => ((tx 2 x).1 i : ℂ) + ((δ * (![0, 1] : Fin 2 → ℝ) i : ℝ) : ℂ) * Complex.I), (tx 2 x).2) := rfl
      rw [e]
      have := (tx 2).continuous
      exact Continuous.continuousOn (by fun_prop)
    · change StrictMono fun i => (Hierarchy.complexShift δ ![0, 1] x i).im
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      rw [Subsingleton.elim i 0]
      change (Hierarchy.complexShift δ ![0, 1] x 0).im < (Hierarchy.complexShift δ ![0, 1] x 1).im
      simp [Hierarchy.complexShift, hδ0]
  have hAd : ∀ δ : ℝ, 0 < δ → ∀ p : Spacetime, A' δ (pr p p) = A ![0, (δ : ℂ) * Complex.I] 0 := fun δ hδ p => by
    rw [← YMGap.Ray.st_inv T hT hfix hA hb p (hin δ hδ) 0]
    change A _ _ = A _ _
    congr 1
    · funext i
      fin_cases i
      · simp [Hierarchy.complexShift, pr]
      · simp [Hierarchy.complexShift, pr]; ring
    · funext i
      fin_cases i <;> simp [Hierarchy.spatialPoints, pr]
  have hcomp : ∀ h : YangMills.TestFunction, HasCompactSupport (h : Spacetime → ℂ) →
      HasCompactSupport (Hierarchy.tensorTest ![conjugateTest h, h]) := fun h hh => tensor_compact fun i => by
    fin_cases i
    · exact hh.comp_left (g := fun z : ℂ => (starRingEnd ℂ) z) (map_zero _)
    · exact hh
  let k : Points 2 → ℂ := fun x => ∑ i, (c i : ℂ) * A' (δ i) x
  have hk : Continuous k := continuous_finsetSum _ fun i _ => continuous_const.mul (hAc _ (hδ i))
  have hd : ∀ p, k (pr p p) = ∑ i, (c i : ℂ) * A ![0, (δ i : ℂ) * Complex.I] 0 := fun p =>
    Finset.sum_congr rfl fun i _ => by rw [hAd _ (hδ i)]
  have h1 := diag_bound hk (fun h hh => ?_) (hd 0) (hd 0)
  · rw [hd] at h1
    set z := ∑ i, (c i : ℂ) * A ![0, (δ i : ℂ) * Complex.I] 0 with hz
    have h2 : z.re = ‖z‖ := le_antisymm (Complex.re_le_norm _) h1
    exact ⟨z.re, h2 ▸ norm_nonneg z, by
      have h3 := (Complex.le_def.1 (Complex.re_eq_norm.1 h2)).2
      exact Complex.ext rfl (by simpa using h3.symm)⟩
  · set μ := T.energyMomentum.diagonal (T.fields.field a h T.fields.vacuum).1 with hμ
    have h0 : ∀ᵐ p ∂μ, 0 ≤ p 3 := (ae_cone T hT _).mono fun p hp => (norm_nonneg (spatial p)).trans hp
    have hint : ∀ δ : ℝ, 0 < δ → Integrable (fun p : Spacetime => Real.exp (-(δ * p 3))) μ := fun δ hδ => by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [h0] with p hp
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      nlinarith
    refine ⟨∫ p : Spacetime, ∑ i, c i * Real.exp (-(δ i * p 3)) ∂μ, integral_nonneg_of_ae (h0.mono fun p hp => hc _ hp), ?_⟩
    have hcc := (tensor_smooth ![conjugateTest h, h]).continuous
    have e1 : ∀ x, k x * Hierarchy.tensorTest ![conjugateTest h, h] x =
        ∑ i, (c i : ℂ) * (A' (δ i) x * Hierarchy.tensorTest ![conjugateTest h, h] x) := fun x => by
      simp only [k, Finset.sum_mul, mul_assoc]
    have hAi : ∀ i, Integrable fun x => (c i : ℂ) * (A' (δ i) x * Hierarchy.tensorTest ![conjugateTest h, h] x) := fun i =>
      Integrable.const_mul (((hAc _ (hδ i)).mul hcc).integrable_of_hasCompactSupport (hcomp h hh).mul_left) _
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => hAi i,
      integral_finsetSum _ fun i _ => (hint _ (hδ i)).const_mul _, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, Complex.ofReal_mul]
    congr 1
    exact YMGap.TwoPoint.smeared T hT (fun t => hfix _) hA hb hh (hδ i)

end Line

section Phase
open YMGap
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The same hierarchy with another vacuum selected. -/
@[reducible] def sel (P : Reconstruction.Phases T) (χ : T.Character) : Hierarchy C :=
  { T with
    H := (P.phaseTheory χ).1
    theory := (P.phaseTheory χ).2
    selected := χ
    continuation := fun {n} v z X => (P.source χ).wave n z X (fun i => T.toLabel (v i).1 (v i).2) }

lemma sel_rec (hU : T.Reconstructed) (P : Reconstruction.Phases T) (χ : T.Character) : (sel T P χ).Reconstructed where
  axioms := (P.source χ).axioms
  faithful := (P.source χ).faithful
  injective := hU.injective
  acts := by
    obtain ⟨u, hu⟩ := YMGap.Ray.near_exists 0 one_pos
    refine ⟨⟨4, T.unitAtFour⟩, u, fun h => ?_⟩
    have h1 := (P.source χ).unitOperator u
    rw [hu.one, one_smul] at h1
    have h2 : (P.phaseTheory χ).2.fields.field (T.toLabel 4 T.unitAtFour) u = 0 := h
    rw [h1] at h2
    have h3 := congrArg Subtype.val (DFunLike.congr_fun h2 (P.phaseTheory χ).2.fields.vacuum)
    have h4 := (P.source χ).axioms.w1.domain.normalizedVacuum
    change (P.phaseTheory χ).2.fields.vacuum.1 = 0 at h3
    rw [h3, norm_zero] at h4
    exact zero_ne_one h4
  covers := hU.covers
  represents := hU.represents
  normalized := hU.normalized
  fullSupport := hU.fullSupport
  permutation := hU.permutation
  smooth := hU.smooth
  characterContinuity := hU.characterContinuity
  mixture := hU.mixture
  analytic := fun v space => (P.source χ).holomorphic _ _ space
  root := fun v x h => (P.source χ).euclidean _ v x h
  boundary := fun {n} v height h tests => by
    obtain ⟨f, h1, h2⟩ := (P.source χ).tensor n (fun i => T.toLabel (v i).1 (v i).2) tests
    have h3 := (P.source χ).boundary n (fun i => T.toLabel (v i).1 (v i).2) height h f
    rw [h2] at h3
    simpa only [h1] using h3

lemma sel_growth (P : Reconstruction.Phases T) (χ : T.Character) (n : ℕ) (v : Fin n → T.Tag) :
    ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖(P.source χ).wave n z X (fun i => T.toLabel (v i).1 (v i).2)‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K := by
  obtain ⟨m, K, hK, h⟩ := (P.source χ).sliceGrowth n (fun i => T.toLabel (v i).1 (v i).2)
  refine ⟨K, m, fun z δ hδ hz X => ?_⟩
  have h1 := h (fun i => (z i).im) δ hδ hz (YMGap.Laplace.pt n (fun i => (z i).re, X))
  have e1 : Hierarchy.complexShift 1 (fun i => (z i).im) (YMGap.Laplace.pt n (fun i => (z i).re, X)) = z := by
    funext i
    simp only [Hierarchy.complexShift, one_mul]
    rw [YMGap.Laplace.pt_time]
    exact Complex.re_add_im (z i)
  have e2 : Hierarchy.spatialPoints (YMGap.Laplace.pt n (fun i => (z i).re, X)) = X := by
    funext i
    exact YMGap.Laplace.pt_space _ i
  rw [e1, e2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hδ.1.le) ?_ m) hK)
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [norm_nonneg z, norm_nonneg X]) hδ.1.le

lemma line_sep {τ : ℝ} (hτ : 0 < τ) : onLine τ ∈ WilsonFamily.separated 2 := by
  change Function.Injective (onLine τ).ofLp
  have hne : (onLine τ) 0 ≠ (onLine τ) 1 := fun he => by
    have := congrFun (congrArg WithLp.ofLp he) (3 : Axis)
    simp [onLine, YMGap.Ray.pr] at this
    exact hτ.ne this
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij hne
  · exact absurd hij.symm hne
  · rfl

/-- In every vacuum the energy density on one time line is a mixture of exponentials. -/
theorem energy_cm (hU : T.Reconstructed) (P : Reconstruction.Phases T) (χ : T.Character) :
    CM fun τ => T.correlation (some χ) ![energy T, energy T] (onLine τ) := by
  have hU' := sel_rec T hU P χ
  obtain ⟨G, hG⟩ := YMGap.MeanZero.exT hU'
  let l : T.labels.carrier := T.toLabel 4 (T.stress 3 3)
  have hadj : (P.phaseTheory χ).2.adjointLabel l = l := by
    have h := (P.source χ).stressAdjoint 3 3
    have e : Reconstruction.minkowskiStress T 3 3 = l := by
      have h3 : (3 : Axis) = timeAxis := rfl
      have : -Reconstruction.wickAxis 3 * Reconstruction.wickAxis 3 = 1 := by
        rw [Reconstruction.wickAxis, if_pos h3]; simp
      rw [Reconstruction.minkowskiStress, this, one_smul]
    rwa [e] at h
  have h1 := line_cm (P.phaseTheory χ).2 (P.source χ).axioms (a := l) (fun x => (P.source χ).translations x l)
    (A := G 2 ![l, l]) (hG.ok 2 _) (fun height hh tests => by
      have := hG.2.2.2 2 ![l, l] height hh tests
      rw [hadj]; exact this)
  have hl : YMGap.MeanZero.lb (sel T P χ) ∘ ![energy T, energy T] = ![l, l] := funext fun i => by fin_cases i <;> rfl
  have e : ∀ τ : ℝ, 0 < τ → T.correlation (some χ) ![energy T, energy T] (onLine τ) = G 2 ![l, l] ![0, (τ : ℂ) * Complex.I] 0 := fun τ hτ => by
    let p : (Fin 2 → ℝ) × (Fin 2 → Space) := (![0, τ], 0)
    have hp : StrictMono p.1 := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      rw [Subsingleton.elim i 0]
      exact hτ
    have h2 := YMGap.MeanZero.corr_eq (sel T P χ) hU' (sel_growth T P χ) hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 ![energy T, energy T] hp
    have e1 : (fun i => (p.1 i : ℂ) * Complex.I) = ![0, (τ : ℂ) * Complex.I] := funext fun i => by
      fin_cases i <;> simp [p]
    have e2 : (YMGap.MeanZero.tx 2).symm p = onLine τ := by
      apply (YMGap.MeanZero.tx 2).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change _ = time ((onLine τ).ofLp i)
        fin_cases i <;> simp [p, onLine, YMGap.Ray.pr, time, timeAxis, Fin.last]
      · change _ = spatial ((onLine τ).ofLp i)
        fin_cases i
        · ext j; simp [p, onLine, YMGap.Ray.pr, spatial]
        · ext j
          have : (j.castSucc : Axis) ≠ 3 := (Fin.castSucc_lt_last j).ne
          simp [p, onLine, YMGap.Ray.pr, spatial, this]
    rw [hl, e1, e2] at h2
    exact h2
  intro n c δ hδ hc
  obtain ⟨r, hr, h2⟩ := h1 n c δ hδ hc
  exact ⟨r, hr, by rw [← h2]; exact Finset.sum_congr rfl fun i _ => by simp only [e _ (hδ i)]⟩

/-- **Decay of the mixture gives decay in every vacuum, at the same rate and with one constant.** -/
theorem phases_of_mixture (hU : T.Reconstructed) (P : Reconstruction.Phases T) {κ B : ℝ} (hκ : 0 < κ)
    (hd : ∀ n : ℕ, 1 ≤ n → ‖T.correlation none ![energy T, energy T] (onLine n) -
      T.correlation none ![energy T, energy T] (onLine ((n + 1 : ℕ) : ℝ))‖ ≤ B * Real.exp (-(κ * n))) :
    ∃ B' : ℝ, ∀ χ : T.Character, ∃ m : ℂ, ∀ τ : ℝ, 1 ≤ τ →
      ‖T.correlation (some χ) ![energy T, energy T] (onLine τ) - m‖ ≤ B' * Real.exp (-(κ * τ)) := by
  haveI := hU.normalized
  haveI := hU.fullSupport
  have hs : ∀ n : ℕ, 1 ≤ n → onLine n ∈ WilsonFamily.separated 2 := fun n hn => line_sep (by exact_mod_cast hn)
  exact all_decay T.phaseMeasure (f := fun χ τ => T.correlation (some χ) ![energy T, energy T] (onLine τ))
    (energy_cm T hU P) (fun n hn => hU.characterContinuity _ _ (hs n hn)) hκ fun n hn => by
      rw [hU.mixture _ _ (hs n hn), hU.mixture _ _ (hs (n + 1) (by omega))]
      exact hd n hn

end Phase
end YMGap.Lat
end

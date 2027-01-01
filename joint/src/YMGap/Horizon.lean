import YMGap.Lasso

/-! # No fixed size passes the box test at weak coupling

On a fixed torus the field is almost flat when `β` is large, so the trace around every contractible loop is close to its largest value. If the box test holds at the size `L`, the trace around a loop with the sides `2400 L` is small. So for each `L` the box test fails for all large `β`. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Trail YMGap.Turn YMGap.Lasso
noncomputable section
open scoped ComplexOrder
namespace YMGap.Horizon

section Abstract
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- The mean of `f` at low temperature is close to its value at the lowest energy. -/
lemma cold {S f : X → ℝ} (cS : Continuous S) (cf : Continuous f) (S0 : ∀ x, 0 ≤ S x) {o : X} (So : S o = 0) (hf : ∀ x, S x = 0 → f x = 1) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → (1 / 2) * ∫ x, Real.exp (-(β * S x)) ∂μ ≤ ∫ x, Real.exp (-(β * S x)) * f x ∂μ := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, |f x| ≤ B := by
    obtain ⟨B, h⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
    exact ⟨B, fun x => h x trivial⟩
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB o)
  obtain ⟨η, η0, hη⟩ : ∃ η > 0, ∀ x, S x < η → 3 / 4 ≤ f x := by
    have cK : IsCompact {x | f x ≤ 3 / 4} := (isClosed_le cf continuous_const).isCompact
    rcases Set.eq_empty_or_nonempty {x | f x ≤ 3 / 4} with e | ne
    · exact ⟨1, one_pos, fun x _ => by
        by_contra h
        exact (e ▸ (show x ∈ {x | f x ≤ 3 / 4} from (not_le.1 h).le) : x ∈ (∅ : Set X))⟩
    · obtain ⟨m, hm, hmin⟩ := cK.exists_isMinOn ne cS.continuousOn
      have p : 0 < S m := lt_of_le_of_ne (S0 m) fun e => by
        have a := hf m e.symm
        have b : f m ≤ 3 / 4 := hm
        linarith
      refine ⟨S m, p, fun x hx => ?_⟩
      by_contra h
      exact absurd (hmin (show x ∈ {x | f x ≤ 3 / 4} from (not_le.1 h).le)) (not_le.2 hx)
  have oU : IsOpen {x | S x < η / 2} := isOpen_lt cS continuous_const
  have v0 : 0 < μ.real {x | S x < η / 2} := ENNReal.toReal_pos (oU.measure_pos μ ⟨o, by show S o < η / 2; rw [So]; linarith⟩).ne' (measure_ne_top _ _)
  set v := μ.real {x | S x < η / 2} with hv
  obtain ⟨β₀, h0⟩ : ∃ β₀, ∀ β, β₀ ≤ β → (B + 1) * Real.exp (-(β * (η / 2))) ≤ v / 4 := by
    have t : Tendsto (fun β : ℝ => (B + 1) * Real.exp (-(β * (η / 2)))) atTop (nhds ((B + 1) * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (by linarith : 0 < η / 2))).const_mul _
    rw [mul_zero] at t
    exact eventually_atTop.1 ((t.eventually_lt_const (by linarith : 0 < v / 4)).mono fun _ h => h.le)
  refine ⟨max β₀ 0, fun β hβ => ?_⟩
  have b0 : 0 ≤ β := (le_max_right _ _).trans hβ
  have hb := h0 β ((le_max_left _ _).trans hβ)
  have cE : Continuous fun x => Real.exp (-(β * S x)) := Real.continuous_exp.comp (continuous_const.mul cS).neg
  have int : ∀ {g : X → ℝ}, Continuous g → Integrable g μ := fun {g} c => by
    obtain ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    exact Integrable.of_bound c.aestronglyMeasurable C (Eventually.of_forall fun x => h x trivial)
  have Zlow : v * Real.exp (-(β * (η / 2))) ≤ ∫ x, Real.exp (-(β * S x)) ∂μ := by
    calc v * Real.exp (-(β * (η / 2))) = ∫ x, Set.indicator {x | S x < η / 2} (fun _ => Real.exp (-(β * (η / 2)))) x ∂μ := by
          rw [integral_indicator_const _ oU.measurableSet, smul_eq_mul]
      _ ≤ _ := integral_mono ((integrable_const _).indicator oU.measurableSet) (int cE) fun x => by
          by_cases h : x ∈ {x | S x < η / 2}
          · rw [Set.indicator_of_mem h]; exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (le_of_lt h) b0))
          · rw [Set.indicator_of_notMem h]; exact (Real.exp_pos _).le
  have pt : ∀ x, 3 / 4 * Real.exp (-(β * S x)) - (B + 1) * Real.exp (-(β * η)) ≤ Real.exp (-(β * S x)) * f x := fun x => by
    have e0 := Real.exp_pos (-(β * S x))
    have e1 := Real.exp_pos (-(β * η))
    rcases lt_or_ge (S x) η with h | h
    · nlinarith [hη x h]
    · have l : Real.exp (-(β * S x)) ≤ Real.exp (-(β * η)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h b0))
      have := (abs_le.1 (hB x)).1
      nlinarith [mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ B + 1), mul_le_mul_of_nonneg_left this e0.le]
  have I : 3 / 4 * ∫ x, Real.exp (-(β * S x)) ∂μ - (B + 1) * Real.exp (-(β * η)) ≤ ∫ x, Real.exp (-(β * S x)) * f x ∂μ := by
    have := integral_mono (((int cE).const_mul (3 / 4)).sub (integrable_const ((B + 1) * Real.exp (-(β * η))))) (int (cE.mul cf)) pt
    simp only [Pi.sub_apply] at this
    rwa [integral_sub ((int cE).const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at this
  have sp : Real.exp (-(β * η)) = Real.exp (-(β * (η / 2))) * Real.exp (-(β * (η / 2))) := by rw [← Real.exp_add]; congr 1; ring
  have l : (B + 1) * Real.exp (-(β * η)) ≤ 1 / 4 * ∫ x, Real.exp (-(β * S x)) ∂μ := by
    rw [sp, ← mul_assoc]
    calc _ ≤ v / 4 * Real.exp (-(β * (η / 2))) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ ≤ _ := by linarith
  linarith
end Abstract

section Flat
variable {d : ℕ} {G : UGroup d} {X : Type} [Lattice4D X]

lemma walk_shift (μ ν : Fin 4) (b : ℕ) : ∀ x : X, walk (Lattice4D.shift x μ) ν b = Lattice4D.shift (walk x ν b) μ := by
  induction b with
  | zero => intro x; rfl
  | succ b ih => intro x; show walk (Lattice4D.shift (Lattice4D.shift x μ) ν) ν b = _; rw [Lattice4D.shift_comm, ih]; rfl

variable {U : GaugeConfig G X} {μ ν : Fin 4} (h : ∀ x, U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, ν⟩ = U ⟨x, ν⟩ * U ⟨Lattice4D.shift x ν, μ⟩)

include h in
lemma slide (b : ℕ) : ∀ x, U ⟨x, μ⟩ * run U (Lattice4D.shift x μ) ν b = run U x ν b * U ⟨walk x ν b, μ⟩ := by
  induction b with
  | zero => intro x; show U ⟨x, μ⟩ * 1 = 1 * U ⟨x, μ⟩; rw [mul_one, one_mul]
  | succ b ih =>
    intro x
    show U ⟨x, μ⟩ * (U ⟨Lattice4D.shift x μ, ν⟩ * run U (Lattice4D.shift (Lattice4D.shift x μ) ν) ν b) = U ⟨x, ν⟩ * run U (Lattice4D.shift x ν) ν b * U ⟨walk (Lattice4D.shift x ν) ν b, μ⟩
    rw [← mul_assoc, h, mul_assoc, Lattice4D.shift_comm x μ ν, ih, mul_assoc]

include h in
/-- A flat field has no holonomy around a rectangle. -/
lemma loop_flat (a b : ℕ) (x : X) : loop U x μ ν a b = 1 := by
  have k : ∀ x, run U x μ a * run U (walk x μ a) ν b = run U x ν b * run U (walk x ν b) μ a := by
    induction a with
    | zero => intro x; show 1 * run U x ν b = run U x ν b * 1; rw [mul_one, one_mul]
    | succ a ih =>
      intro x
      show U ⟨x, μ⟩ * run U (Lattice4D.shift x μ) μ a * run U (walk (Lattice4D.shift x μ) μ a) ν b = run U x ν b * (U ⟨walk x ν b, μ⟩ * run U (Lattice4D.shift (walk x ν b) μ) μ a)
      rw [mul_assoc, ih, ← mul_assoc, slide h, walk_shift, mul_assoc]
  unfold loop
  rw [k, mul_inv_cancel_right, mul_inv_cancel]
end Flat

section Plaquettes
variable {d : ℕ} {G : UGroup d}

/-- A unitary matrix whose trace is as large as possible is the identity. -/
lemma one_of_trace (u : G.carrier) (h : reTrG G u = d) : u = 1 := by
  apply Subtype.ext
  have hu : star (u : Matrix (Fin d) (Fin d) ℂ) * u = 1 := (Matrix.mem_unitaryGroup_iff'.1 (G.le_unitary u.2))
  have t : Matrix.trace (Matrix.conjTranspose ((u : Matrix (Fin d) (Fin d) ℂ) - 1) * ((u : Matrix (Fin d) (Fin d) ℂ) - 1)) = 0 := by
    have e : Matrix.conjTranspose ((u : Matrix (Fin d) (Fin d) ℂ) - 1) * ((u : Matrix (Fin d) (Fin d) ℂ) - 1) = 1 - Matrix.conjTranspose (u : Matrix (Fin d) (Fin d) ℂ) - (u : Matrix (Fin d) (Fin d) ℂ) + 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, sub_mul, mul_sub, mul_sub, ← Matrix.star_eq_conjTranspose, hu]
      simp only [mul_one, one_mul]; abel
    have h' : (Matrix.trace (u : Matrix (Fin d) (Fin d) ℂ)).re = d := h
    rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_conjTranspose]
    apply Complex.ext
    · simp [h']
    · simp
  exact sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 t)

variable {X : Type} [Lattice4D X] [Fintype X]

/-- The sum over the plaquettes. -/
def en (U : GaugeConfig G X) : ℝ := ∑ p : Plaquette X, plaqTerm U p

lemma boltz_en (β : ℝ) (U : GaugeConfig G X) : boltz β U = Real.exp (-(β * en U)) := rfl

lemma en_flat (hd : 1 ≤ d) {U : GaugeConfig G X} (h : en U = 0) {μ ν : Fin 4} (l : μ < ν) (x : X) : U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, ν⟩ = U ⟨x, ν⟩ * U ⟨Lattice4D.shift x ν, μ⟩ := by
  have p := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => plaqTerm_nonneg U p).1 h ⟨x, μ, ν, l⟩ (Finset.mem_univ _)
  have d0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have t : reTrG G (plaquetteHolonomy U ⟨x, μ, ν, l⟩) = d := by
    unfold plaqTerm at p
    have q := (sub_eq_zero.1 p).symm
    exact (div_eq_one_iff_eq d0).1 q
  have o : U ⟨x, μ⟩ * U ⟨Lattice4D.shift x μ, ν⟩ * (U ⟨Lattice4D.shift x ν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹ = 1 := one_of_trace _ t
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at o
  exact o

lemma en_one : en (fun _ => 1 : GaugeConfig G X) = 0 ∨ d = 0 := by
  rcases Nat.eq_zero_or_pos d with h | h
  · exact Or.inr h
  · refine Or.inl (Finset.sum_eq_zero fun p _ => ?_)
    have d0 : (d : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    have e : plaquetteHolonomy (fun _ => 1 : GaugeConfig G X) p = 1 := by unfold plaquetteHolonomy; simp
    unfold plaqTerm; rw [e]
    have : ((1 : G.carrier) : Matrix (Fin d) (Fin d) ℂ) = 1 := rfl
    rw [this, Matrix.trace_one]; simp [d0]

lemma run_cont (μ : Fin 4) (R : ℕ) : ∀ x : X, Continuous fun U : GaugeConfig G X => run U x μ R := by
  induction R with
  | zero => intro x; exact continuous_const
  | succ R ih => intro x; exact (continuous_apply (⟨x, μ⟩ : Link X)).mul (ih _)

/-- The mean around any rectangle at weak coupling. -/
lemma loop_cold (hd : 1 ≤ d) {μ ν : Fin 4} (l : μ < ν) (x : X) (a b : ℕ) : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β →
    (1 / 2) * partitionG G (Site := X) β ≤ ∫ U : GaugeConfig G X, boltz β U * (reTrG G (loop U x μ ν a b) / d) ∂(haarConfigG G (Site := X)) := by
  have d0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  haveI : (haarConfigG G (Site := X)).IsOpenPosMeasure := by unfold haarConfigG; infer_instance
  have cf : Continuous fun U : GaugeConfig G X => reTrG G (loop U x μ ν a b) / d :=
    (continuous_reTr.comp ((((run_cont μ a x).mul (run_cont ν b _)).mul (run_cont μ a _).inv).mul (run_cont ν b x).inv)).div_const _
  have cS : Continuous fun U : GaugeConfig G X => en U := continuous_finsetSum _ fun p _ => continuous_plaqTerm p
  exact cold (μ := haarConfigG G (Site := X)) cS cf (fun U => Finset.sum_nonneg fun p _ => plaqTerm_nonneg U p) (o := fun _ => 1) (en_one.resolve_right (by omega)) fun U h => by
    show reTrG G (loop U x μ ν a b) / d = 1
    rw [loop_flat (en_flat hd h l) a b x]
    unfold reTrG
    have : ((1 : G.carrier) : Matrix (Fin d) (Fin d) ℂ) = 1 := rfl
    rw [this, Matrix.trace_one]; simp [d0]
end Plaquettes

section Main
variable {d : ℕ} {G : UGroup d} {z : G.carrier} (hz : ∀ g, z * g = g * z) (neg : (z : Matrix (Fin d) (Fin d) ℂ) = -1)

lemma small (hd : 1 ≤ d) {N : ℕ} (hN : 0 < N) : (d : ℝ) ^ ((2 * N : ℝ) / (2 ^ (d + 1) * N : ℕ)) * (2 * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) ^ ((N * N : ℝ) / (2 ^ (d + 1) * N : ℕ) ^ 2) * 10 ^ (-((N * N : ℝ) / N ^ 2)) < 1 / 2 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have a : (d : ℝ) ^ ((2 * N : ℝ) / (2 ^ (d + 1) * N : ℕ)) ≤ 2 := by
    have e : (2 * N : ℝ) / (2 ^ (d + 1) * N : ℕ) = ((2 ^ d : ℕ) : ℝ)⁻¹ := by push_cast; rw [pow_succ]; field_simp
    have l : (d : ℝ) ≤ 2 ^ (2 ^ d) := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le.trans (Nat.lt_two_pow_self (n := 2 ^ d)).le
    rw [e]
    calc _ ≤ ((2 : ℝ) ^ (2 ^ d)) ^ ((2 ^ d : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by linarith) l (by positivity)
      _ = 2 := Real.pow_rpow_inv_natCast (by norm_num) (Nat.two_pow_pos d).ne'
  have b : (2 * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) ^ ((N * N : ℝ) / (2 ^ (d + 1) * N : ℕ) ^ 2) ≤ 2 := by
    have l : (N * N : ℝ) / (2 ^ (d + 1) * N : ℕ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast
      have : (1 : ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right this N0.le]
    calc _ ≤ (2 * (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) l
      _ = 2 := by norm_num
  have c : (10 : ℝ) ^ (-((N * N : ℝ) / N ^ 2)) = 1 / 10 := by
    rw [show (N * N : ℝ) / N ^ 2 = 1 by field_simp, Real.rpow_neg_one]; norm_num
  rw [c]
  have := mul_le_mul a b (by positivity) (by norm_num)
  linarith

include hz neg in
/-- At each size the box test fails at weak coupling. -/
theorem recede (hd : 1 ≤ d) {L : ℕ} (hL : 256 ≤ L) : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → 0.058 < Syl.A4 (SylWilson.Zw G β) L (2 * L) (2 * L) (2 * L) := by
  have N0 : 0 < 2400 * L := by omega
  set T := 2 ^ (d + 1) * (2400 * L) with hT
  set C := 4 ^ (d + 1) * (2400 * L) with hC
  have T0 : 0 < T := by positivity
  have C0 : 0 < C := by positivity
  haveI : NeZero T := ⟨T0.ne'⟩
  haveI : ∀ k, NeZero (sd T (1 * C) (1 * C) k) := fun k => ⟨by
    refine Fin.cases T0.ne' (fun k => Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => k.elim0) k) k) k
    · show 1 * C ≠ 0; omega
    · show 1 * C ≠ 0; omega⟩
  obtain ⟨β₀, h⟩ := loop_cold (G := G) (X := RTorus T (sd T (1 * C) (1 * C))) hd (μ := 0) (ν := 1) (by decide) (0, 0) (2400 * L) (2400 * L)
  refine ⟨max β₀ 0, fun β hβ => ?_⟩
  by_contra no
  have b0 : 0 ≤ β := (le_max_right _ _).trans hβ
  have up := lasso (G := G) b0 hz neg hd hL (not_lt.1 no) hT hC le_rfl le_rfl (i := d) (j := d) (a := 2400 * L) (b := 2400 * L) (by omega) (by omega) hT.symm hT.symm
  have lo := h β ((le_max_left _ _).trans hβ)
  have Z0 : 0 < partitionG G (Site := RTorus T (sd T (1 * C) (1 * C))) β := lt_of_lt_of_le (Real.exp_pos _) (partition_bounds b0).1
  have w : 1 / 2 ≤ wilson G β T (1 * C) (1 * C) (2400 * L) (2400 * L) := by
    simp_rw [← mul_div_assoc] at lo
    rw [integral_div] at lo
    unfold wilson
    rw [← div_div, le_div_iff₀ Z0]
    exact lo
  have s := small (d := d) hd N0
  rw [← hT] at s
  have := le_abs_self (wilson G β T (1 * C) (1 * C) (2400 * L) (2400 * L))
  linarith

include hz neg in
/-- **The Horizon Theorem.** For every bound `M` the box test fails at all sizes up to `M` when `β` is large. So a size at which the test holds has to grow without a bound at weak coupling. -/
theorem horizon (hd : 1 ≤ d) (M : ℕ) : ∀ᶠ β : ℝ in atTop, ∀ L ∈ Finset.Icc 256 M, 0.058 < Syl.A4 (SylWilson.Zw G β) L (2 * L) (2 * L) (2 * L) :=
  (Filter.eventually_all_finset _).2 fun _ hL => eventually_atTop.2 (recede hz neg hd (Finset.mem_Icc.1 hL).1)
end Main

end YMGap.Horizon
end
#print axioms YMGap.Horizon.cold
#print axioms YMGap.Horizon.horizon

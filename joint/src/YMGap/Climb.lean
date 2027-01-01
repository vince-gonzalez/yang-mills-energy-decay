import YMGap.FullWidth

/-! # Climbing in the coupling

If the box test holds at `β` and a size `L`, its number at the size `2400 L` is at most `10 ^ (-10)`. So `β` can grow until the number is `0.058` again. Its derivative in `β` is the difference of the mean total action in the doubled box and twice that in the box. If this difference is bounded while the
test holds, the box test holds at every `β`, at a size that grows at most exponentially. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.FullWidth Syl
noncomputable section
namespace YMGap.Climb

section General
variable {d : ℕ} {G : UGroup d} {X : Type} [Lattice4D X] [Fintype X]

/-- The sum of `1 - Re tr U / d` over the plaquettes. -/
def act (U : GaugeConfig G X) : ℝ := ∑ p : Plaquette X, plaqTerm U p

lemma act_cont : Continuous fun U : GaugeConfig G X => act U := continuous_finsetSum _ fun p _ => continuous_plaqTerm p

/-- The derivative of the partition function in `β`. -/
lemma part_deriv (β : ℝ) : HasDerivAt (fun b => partitionG G (Site := X) b) (∫ U : GaugeConfig G X, -(boltz β U * act U) ∂(haarConfigG G (Site := X))) β := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ U : GaugeConfig G X, ‖act U‖ ≤ M := by
    obtain ⟨M, h⟩ := isCompact_univ.exists_bound_of_continuousOn (act_cont (G := G) (X := X)).continuousOn
    exact ⟨M, fun U => h U trivial⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM fun _ => 1)
  have bd : ∀ b ∈ Metric.ball β 1, ∀ U : GaugeConfig G X, ‖-(boltz b U * act U)‖ ≤ Real.exp ((|β| + 1) * M) * M := fun b hb U => by
    have hb' : |b| ≤ |β| + 1 := by
      have h1 : |b - β| < 1 := by simpa [Real.dist_eq] using hb
      have := abs_sub_abs_le_abs_sub b β; linarith
    rw [norm_neg, norm_mul]
    refine mul_le_mul ?_ (hM U) (norm_nonneg _) (Real.exp_pos _).le
    show ‖Real.exp (-(b * act U))‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_neg, abs_mul]
    exact mul_le_mul hb' (hM U) (abs_nonneg _) (by positivity)
  have cb : ∀ b, Continuous fun U : GaugeConfig G X => boltz b U := continuous_boltz
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarConfigG G (Site := X)) (F := fun b U => boltz b U) (F' := fun b U => -(boltz b U * act U)) (bound := fun _ => Real.exp ((|β| + 1) * M) * M) (Metric.ball_mem_nhds β one_pos)
    (Eventually.of_forall fun b => (cb b).aestronglyMeasurable) ?_ ((cb β).mul act_cont).neg.aestronglyMeasurable (Eventually.of_forall fun U b hb => bd b hb U) (integrable_const _) (Eventually.of_forall fun U b _ => ?_)).2
  · obtain ⟨K, h⟩ := isCompact_univ.exists_bound_of_continuousOn (cb β).continuousOn
    exact Integrable.of_bound (cb β).aestronglyMeasurable K (Eventually.of_forall fun U => h U trivial)
  · show HasDerivAt (fun b : ℝ => Real.exp (-(b * act U))) (-(Real.exp (-(b * act U)) * act U)) b
    have h := (((hasDerivAt_id b).mul_const (act U)).neg).exp
    simpa using h
end General

variable {d : ℕ}

/-- The mean of the total action in the box with sides `N`. -/
def energy (G : UGroup d) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  (∫ U : GaugeConfig G (QTorus N), boltz β U * act U ∂(haarConfigG G (Site := QTorus N))) / ZqG G β N

lemma log_deriv {G : UGroup d} (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z0 : 0 < ZqG G β N) : HasDerivAt (fun b => Real.log (ZqG G b N)) (-energy G β N) β := by
  have e : (fun b => ZqG G b N) = fun b => partitionG G (Site := QTorus N) b := funext fun b => Zq_eq b N
  have h := part_deriv (G := G) (X := QTorus N) β
  rw [← e] at h
  have k := h.log Z0.ne'
  rw [integral_neg, neg_div] at k
  exact k

/-- The box test number. -/
def num (G : UGroup d) (β : ℝ) (L : ℕ) : ℝ := A4 (SylWilson.Zw G β) L (2 * L) (2 * L) (2 * L)

/-- **The jump**: the mean total action in the box with four sides `2 L`, less twice that in its half with one side `L`. -/
def jump (G : UGroup d) (β : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  haveI : ∀ μ, NeZero ((![2 * L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) := fun μ => ⟨by have := NeZero.pos L; fin_cases μ <;> simp <;> omega⟩
  haveI : ∀ μ, NeZero ((![L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) := fun μ => ⟨by have := NeZero.pos L; fin_cases μ <;> simp <;> omega⟩
  energy G β ![2 * L, 2 * L, 2 * L, 2 * L] - 2 * energy G β ![L, 2 * L, 2 * L, 2 * L]

variable {G : UGroup d}

/-- The jump is the derivative of the box test number. -/
theorem num_deriv {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} [NeZero L] (hL : 2 ≤ L) : HasDerivAt (fun b => num G b L) (jump G β L) β := by
  haveI : ∀ μ, NeZero ((![2 * L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) := fun μ => ⟨by have := NeZero.pos L; fin_cases μ <;> simp <;> omega⟩
  haveI : ∀ μ, NeZero ((![L, 2 * L, 2 * L, 2 * L] : Fin 4 → ℕ) μ) := fun μ => ⟨by have := NeZero.pos L; fin_cases μ <;> simp <;> omega⟩
  have hZ := SylWilson.symSpec G hβ
  have sp := hZ.spec (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega)
  have a := log_deriv (G := G) β ![L, 2 * L, 2 * L, 2 * L] (sp.pos hL)
  have b := log_deriv (G := G) β ![2 * L, 2 * L, 2 * L, 2 * L] (sp.pos (by omega))
  have h := (a.const_mul 2).sub b
  have e : jump G β L = 2 * -energy G β ![L, 2 * L, 2 * L, 2 * L] - -energy G β ![2 * L, 2 * L, 2 * L, 2 * L] := by unfold jump; ring
  rw [e]
  exact h

/-- At `β = 0` the number is zero. -/
lemma num_zero (L : ℕ) : num G 0 L = 0 := by
  have z : ∀ N : Fin 4 → ℕ, ZqG G 0 N = 1 := fun N => by
    unfold ZqG
    split_ifs with h
    · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
      have b := partition_bounds (G := G) (Site := QTorus N) (β := 0) le_rfl
      simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero] at b
      exact le_antisymm b.2 b.1
    · rfl
  unfold num A4 Af SylWilson.Zw
  simp only [z, Real.log_one]; norm_num

/-- After a growth of the box by `2400` the number is tiny. -/
lemma num_grow {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 256 ≤ L) (h : num G β L ≤ 0.058) : num G β (2400 * L) ≤ 1 / 10 ^ 10 := by
  have k := box_eta (SylWilson.symSpec G hβ) hL h 0 1 1 1 (by omega) (by omega) (by omega)
  simp only [pow_zero, one_mul, pow_one] at k
  exact k.trans eta_le

/-- **The step.** A bound on the jump between two couplings carries the test from one to the other. -/
theorem step {L : ℕ} [NeZero L] (hL : 256 ≤ L) {b₀ b₁ C : ℝ} (h0 : 0 ≤ b₀) (h1 : b₀ ≤ b₁) (C0 : 0 < C) (small : C * (b₁ - b₀) ≤ 0.057) (pass : num G b₀ L ≤ 0.058) [NeZero (2400 * L)]
    (bound : ∀ β, b₀ ≤ β → β ≤ b₁ → num G β (2400 * L) ≤ 0.058 → jump G β (2400 * L) ≤ C) : num G b₁ (2400 * L) ≤ 0.058 := by
  have D : ∀ x, b₀ ≤ x → HasDerivAt (fun b => num G b (2400 * L)) (jump G x (2400 * L)) x := fun x hx => num_deriv (h0.trans hx) (by omega)
  have B' : ∀ x, HasDerivAt (fun b : ℝ => 1 / 10 ^ 10 + 1.01 * C * (b - b₀)) (1.01 * C) x := fun x => by
    have := (((hasDerivAt_id x).sub_const b₀).const_mul (1.01 * C)).const_add (1 / 10 ^ 10)
    simpa using this
  have top : ∀ x, x ≤ b₁ → 1 / 10 ^ 10 + 1.01 * C * (x - b₀) ≤ 0.058 := fun x hx => by
    have : C * (x - b₀) ≤ C * (b₁ - b₀) := mul_le_mul_of_nonneg_left (by linarith) C0.le
    norm_num; nlinarith
  have f := image_le_of_deriv_right_lt_deriv_boundary' (f := fun b => num G b (2400 * L)) (f' := fun x => jump G x (2400 * L)) (a := b₀) (b := b₁)
    (fun x hx => (D x hx.1).continuousAt.continuousWithinAt) (fun x hx => (D x hx.1).hasDerivWithinAt)
    (B := fun b => 1 / 10 ^ 10 + 1.01 * C * (b - b₀)) (B' := fun _ => 1.01 * C) (by show num G b₀ (2400 * L) ≤ _; rw [sub_self, mul_zero, add_zero]; exact num_grow h0 hL pass)
    (fun x _ => (B' x).continuousAt.continuousWithinAt) (fun x _ => (B' x).hasDerivWithinAt)
    (fun x hx e => by
      have n : num G x (2400 * L) ≤ 0.058 := (show num G x (2400 * L) = _ from e).le.trans (top x hx.2.le)
      have := bound x hx.1 hx.2.le n
      show jump G x (2400 * L) < 1.01 * C; linarith)
  exact (f (Set.right_mem_Icc.2 h1)).trans (top b₁ le_rfl)

/-- **The Ladder in `β`**, up to a bound `b`. -/
theorem climb_to {b C : ℝ} (C0 : 0 < C) (bound : ∀ β, 0 ≤ β → β ≤ b → ∀ L : ℕ, ∀ _ : NeZero L, 256 ≤ L → num G β L ≤ 0.058 → jump G β L ≤ C) (n : ℕ) :
    ∀ β, 0 ≤ β → β ≤ b → C * β ≤ 0.057 * n → num G β (2400 ^ n * 256) ≤ 0.058 := by
  induction n with
  | zero =>
    intro β h0 _ h
    have : β = 0 := by
      have : C * β ≤ 0 := by simpa using h
      nlinarith
    rw [this, num_zero]; norm_num
  | succ n ih =>
    intro β h0 hb h
    have big : 256 ≤ 2400 ^ n * 256 := Nat.le_mul_of_pos_left _ (by positivity)
    haveI : NeZero (2400 ^ n * 256) := ⟨by omega⟩
    haveI : NeZero (2400 * (2400 ^ n * 256)) := ⟨by omega⟩
    have q : C * (0.057 / C) = 0.057 := by field_simp
    have s0 : 0 ≤ max (β - 0.057 / C) 0 := le_max_right _ _
    have s1 : max (β - 0.057 / C) 0 ≤ β := max_le (by have : 0 < 0.057 / C := by positivity
                                                      linarith) h0
    have s2 : C * (β - max (β - 0.057 / C) 0) ≤ 0.057 := by
      have := le_max_left (β - 0.057 / C) 0
      calc _ ≤ C * (0.057 / C) := mul_le_mul_of_nonneg_left (by linarith) C0.le
        _ = _ := q
    have s3 : C * max (β - 0.057 / C) 0 ≤ 0.057 * n := by
      rcases max_cases (β - 0.057 / C) 0 with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e, mul_sub, q]; push_cast at h; linarith
      · rw [e, mul_zero]; positivity
    have p := step (G := G) big s0 s1 C0 s2 (ih _ s0 (s1.trans hb) s3) fun x h1 h2 h3 => bound x (s0.trans h1) (h2.trans hb) _ _ (by omega) h3
    rw [show 2400 ^ (n + 1) * 256 = 2400 * (2400 ^ n * 256) by ring]
    exact p

/-- **The Climb Theorem.** Suppose that on every bounded range of `β` the jump is bounded at all sizes where the box test holds. Then the box test holds at some size for every `β`. -/
theorem climb (bound : ∀ b : ℝ, ∃ C : ℝ, ∀ β, 0 ≤ β → β ≤ b → ∀ L : ℕ, ∀ _ : NeZero L, 256 ≤ L → num G β L ≤ 0.058 → jump G β L ≤ C) (β : ℝ) (hβ : 0 ≤ β) : ∃ L : ℕ, 256 ≤ L ∧ num G β L ≤ 0.058 := by
  obtain ⟨C, h⟩ := bound β
  obtain ⟨n, hn⟩ := exists_nat_ge (max C 1 * β / 0.057)
  refine ⟨2400 ^ n * 256, Nat.le_mul_of_pos_left _ (by positivity), climb_to (C := max C 1) (lt_max_of_lt_right one_pos) (fun x h0 h1 L i hL hp => (h x h0 h1 L i hL hp).trans (le_max_left _ _)) n β hβ le_rfl ?_⟩
  rw [div_le_iff₀ (by norm_num)] at hn
  linarith

/-- With one bound for all `β` the size grows at most exponentially. -/
theorem climb_rate {C : ℝ} (C0 : 0 < C) (bound : ∀ β, 0 ≤ β → ∀ L : ℕ, ∀ _ : NeZero L, 256 ≤ L → num G β L ≤ 0.058 → jump G β L ≤ C) (β : ℝ) (hβ : 0 ≤ β) : num G β (2400 ^ ⌈C * β / 0.057⌉₊ * 256) ≤ 0.058 := by
  refine climb_to C0 (fun x h0 (_ : x ≤ β) => bound x h0) _ β hβ le_rfl ?_
  have := Nat.le_ceil (C * β / 0.057)
  rw [div_le_iff₀ (by norm_num)] at this
  linarith

end YMGap.Climb
end
#print axioms YMGap.Climb.num_deriv
#print axioms YMGap.Climb.step
#print axioms YMGap.Climb.climb
#print axioms YMGap.Climb.climb_rate

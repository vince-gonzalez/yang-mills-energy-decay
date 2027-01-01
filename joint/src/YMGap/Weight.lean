import YMGap.WeightKnabe
import YMGap.Slab

/-! # The Clay problem from patches with weights

The patch inequality of `Patches` uses each block of a patch with weight 1. Here every block has a weight that may depend on its place in the patch. Sharp
patches are the case of weights 0 and 1, so this hypothesis is weaker. It is not proved here at weak coupling. -/

open OpenAI YangMills YangMills.Wilson
open MeasureTheory Set Filter Function YMGap.BoxAvg YMGap.BoxWilson YMGap.BoxDecay YMGap.Patches YMGap.Slab
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Weight
variable {g : GaugeGroup} {l P D : ℕ+}

open Classical in
/-- **The patch inequality with weights, on one lattice.** `c s b` is the weight of the block `b` in the patch `s`; at most `S` blocks of a patch have a weight.
The sum of the squares of the weights of a block is `a`. `d` bounds what neighbouring blocks lose because their weights differ. -/
def WeightedOn (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (l P D : ℕ+) (R S : ℕ) (δ : ℝ) : Prop :=
  ∃ (c : (Axis → ZMod P.val) → (Axis → ZMod P.val) → ℝ) (a d ε : ℝ), 0 < a ∧ (∀ s, (Finset.univ.filter fun b => c s b ≠ 0).card ≤ S) ∧
    (∀ b, ovl c b b = a) ∧
    (∀ b, ∑ v ∈ Finset.univ.filter (fun v => b ≠ v ∧ BoxDecay.R (box l P D R) (big l P D R) b v), (a - ovl c b v) ≤ d) ∧
    d / a + δ ≤ ε ∧ ∀ f : C(Configuration g l, ℂ),
      ε * (a * ∑ b, ∫ U, ‖fluct haar β P D R b f U‖ ^ 2 ∂(wilsonLaw g l β haar)) ≤
        ∑ s, ∫ U, ‖(∑ b, (c s b : ℂ) • fluct haar β P D R b f) U‖ ^ 2 ∂(wilsonLaw g l β haar)

/-- **Sharp patches are a special case.** -/
theorem weighted_of_patch (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) {R S : ℕ} {δ : ℝ} (h : PatchOn haar β l P D R S δ) :
    WeightedOn haar β l P D R S δ := by
  classical
  obtain ⟨A, a, d, ε, ha0, hS, ha, hd, he, hp⟩ := h
  have ov : ∀ b v, ovl (fun s b => if b ∈ A s then (1 : ℝ) else 0) b v = Patch.both A b v := fun b v => by
    unfold ovl Patch.both
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : b ∈ A s <;> by_cases h2 : v ∈ A s <;> simp [h1, h2]
  refine ⟨fun s b => if b ∈ A s then 1 else 0, a, d, ε, by exact_mod_cast ha0, fun s => ?_, fun b => by rw [ov, ha], fun b => ?_, he, fun f => ?_⟩
  · refine (Finset.card_le_card fun b hb => ?_).trans (hS s)
    by_contra h
    simp [h] at hb
  · simp_rw [ov]; convert hd b
  · have e1 : ∀ s, ∑ b, (((if b ∈ A s then (1 : ℝ) else 0 : ℝ)) : ℂ) • fluct haar β P D R b f = ∑ b ∈ A s, fluct haar β P D R b f := fun s => by
      rw [← Finset.sum_subset (Finset.subset_univ (A s)) (fun b _ hb => by simp [hb])]
      exact Finset.sum_congr rfl fun b hb => by simp [hb]
    have e2 : ∑ s, ∑ b ∈ A s, ∫ U, ‖fluct haar β P D R b f U‖ ^ 2 ∂(wilsonLaw g l β haar) =
        a * ∑ b, ∫ U, ‖fluct haar β P D R b f U‖ ^ 2 ∂(wilsonLaw g l β haar) := by
      have h1 : ∀ s, ∑ b ∈ A s, ∫ U, ‖fluct haar β P D R b f U‖ ^ 2 ∂(wilsonLaw g l β haar) =
          ∑ b, (if b ∈ A s ∧ b ∈ A s then (1 : ℝ) else 0) * ∫ U, ‖fluct haar β P D R b f U‖ ^ 2 ∂(wilsonLaw g l β haar) := fun s => by
        simp [ite_mul, Finset.sum_ite_mem]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul, ← ha b]; unfold Patch.both
      rw [Finset.card_filter, Nat.cast_sum]; congr 1
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    have := hp f
    rw [e2] at this
    simp_rw [e1]; exact this

/-- **Weighted patches control every function on the lattice**, with a constant that depends on the margin only. -/
theorem variance_of_weighted (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (hl : l.val = P.val * D.val) {R S : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (h : WeightedOn haar β l P D R S δ) (F : C(Configuration g l, ℂ)) (F' : (Axis → ZMod P.val) → C(Configuration g l, ℂ))
    (hF' : ∀ w, Dep (box l P D R w)ᶜ (F' w)) :
    ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g l β haar)‖ ^ 2 ∂(wilsonLaw g l β haar) ≤
      2 / min δ 1 * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g l β haar) := by
  classical
  obtain ⟨c, a, d, ε, a0, -, ha, hd, he, hp⟩ := h
  have hμ : ∀ (b : Axis → ZMod P.val) (F : C(Configuration g l, ℂ)), ∫ U, F U ∂(wilsonLaw g l β haar) =
      ∫ U, F U * ((wt β (box l P D R b) U * rest haar β (box l P D R b) U : ℝ) : ℂ) ∂(Measure.pi fun _ => haar) := fun b F => by
    rw [law_int]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [split]
  have key := patch_variance haar (box l P D R) (big l P D R) (fun w => wt β (box l P D R w)) (fun w => rest haar β (box l P D R w))
    (fun w U => Real.exp_pos _) (wt_dep β R) (fun w => rest_dep haar β _) (wilsonLaw g l β haar) hμ
    ⟨fun U => Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β, (Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _⟩
    (fun U => div_pos (Real.exp_pos _) (Z_pos haar β)) (law_int haar β) (cover hl hR) c a0 ha (fun b => by convert hd b) (ε := ε)
    (by rw [← div_lt_iff₀ a0]; linarith)
    (fun f => by
      simp_rw [← map_smul, ← map_sum, J_norm]
      exact hp f) F F' hF'
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => integral_nonneg fun U => sq_nonneg _))
  exact div_le_div_of_nonneg_left (by norm_num) (lt_min hδ one_pos) (min_le_min_right _ (by linarith))

/-- The weighted patch inequality and the slab bound, for one token and one sequence of periods, at infinitely many periods and meshes. -/
def WeightedBounds (C : WilsonFamily g) [IsProbabilityMeasure C.haar] (v : C.Token) (order : ℕ → ℕ) : Prop :=
  ∃ (R S : ℕ) (K δ : ℝ), 1 ≤ R ∧ 0 < K ∧ 0 < δ ∧ ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    WeightedOn C.haar (C.beta N (order k)) (C.period (order k) * C.denominator N) (C.period (order k)) (C.denominator N) R S δ ∧
    ∀ x (F : C(Configuration g (C.period (order k) * C.denominator N), ℂ)), Dep (slab (C.denominator N) R x)ᶜ F →
      ‖∫ U, C.insertion N (order k) v x U * F U ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ^ 2 ≤
        K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)

theorem var_of_weighted (C : WilsonFamily g) [IsProbabilityMeasure C.haar] (w : C.Token) (order : ℕ → ℕ) (h : WeightedBounds C w order) :
    VarBounds C w order := by
  obtain ⟨R, S, K₀, δ, hR, hK₀, hδ, h⟩ := h
  refine ⟨R, max K₀ (2 / min δ 1), hR, lt_max_of_lt_left hK₀, h.mono fun k hk => hk.mono fun N hN => ⟨fun F F' hF' => ?_, fun x F hF => ?_⟩⟩
  · refine (variance_of_weighted C.haar _ rfl hR hδ hN.1 F F' hF').trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun w _ => integral_nonneg fun U => sq_nonneg _)
  · refine (hN.2 x F hF).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun U => sq_nonneg _)

/-- The weighted patch inequality and the slab bound for the energy density along some sequence of periods. -/
def WeightedInequality (run : Construction g) : Prop :=
  have := run.family.probability
  ∃ (p : ℕ → ℕ) (hp : StrictMono p) (v : run.family.Token), (run.refine p hp).hierarchy.project v = energy (run.refine p hp).hierarchy ∧
    WeightedBounds run.family v (p ∘ (run.refine p hp).indices)

/-- **Existence, the weighted patch inequality and the slab bound give the Clay problem.** None of them is proved here. -/
theorem clay_of_weighted (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g),
    run.Realizes B ∧ WeightedInequality run) : Clay.YangMillsExistenceAndMassGap := clay_of_var fun g hg => by
  obtain ⟨B, run, hR, p, hp, v, hv, hb⟩ := h g hg
  have := run.family.probability
  exact ⟨B, run, hR, p, hp, v, hv, var_of_weighted _ v _ hb⟩

end YMGap.Weight
end
#print axioms YMGap.Weight.weighted_of_patch
#print axioms YMGap.Weight.clay_of_weighted

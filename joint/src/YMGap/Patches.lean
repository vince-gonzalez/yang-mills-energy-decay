import YMGap.Crude
import YMGap.Blocks

/-! # The block inequality from patches of bounded size

The block inequality of `Blocks` is asked for functions of ever larger blocks. Here it follows from an inequality about patches that hold a bounded
number of blocks, averaged over the position of the patch. Nothing else about large blocks is assumed. The patch inequality is not proved here. -/

open OpenAI YangMills YangMills.Wilson
open MeasureTheory Set Filter Function YMGap.BoxAvg YMGap.BoxWilson YMGap.BoxDecay
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Patches
variable {g : GaugeGroup} {l P D : ℕ+}

/-- The fluctuation of a function over a box: the function minus its conditional mean given the links outside. -/
def fluct (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (P D : ℕ+) (R : ℕ) (w : Axis → ZMod P.val) (f : C(Configuration g l, ℂ)) :
    C(Configuration g l, ℂ) := f - avg haar (box l P D R w) (wt β (box l P D R w)) (fun _ => Real.exp_pos _) f

open Classical in
/-- **The patch inequality on one lattice.** Patches `A s` of at most `S` blocks, each block in the same number `a` of patches. `d` is what neighbouring blocks
lose because some patches hold only one of them. On average over the patches, the sum of the fluctuations is not small: the constant `ε` exceeds
the relative loss `d / a` by the margin `δ`. -/
def PatchOn (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (l P D : ℕ+) (R S : ℕ) (δ : ℝ) : Prop :=
  ∃ (A : (Axis → ZMod P.val) → Finset (Axis → ZMod P.val)) (a : ℕ) (d ε : ℝ), 0 < a ∧ (∀ s, (A s).card ≤ S) ∧ (∀ b, Patch.both A b b = a) ∧
    (∀ b, ∑ v ∈ Finset.univ.filter (fun v => b ≠ v ∧ BoxDecay.R (box l P D R) (big l P D R) b v), ((a : ℝ) - Patch.both A b v) ≤ d) ∧
    d / a + δ ≤ ε ∧ ∀ f : C(Configuration g l, ℂ),
      ε * ∑ s, ∑ b ∈ A s, ∫ U, ‖fluct haar β P D R b f U‖ ^ 2 ∂(wilsonLaw g l β haar) ≤
        ∑ s, ∫ U, ‖(∑ b ∈ A s, fluct haar β P D R b f) U‖ ^ 2 ∂(wilsonLaw g l β haar)

/-- The boxes cover the lattice. -/
lemma cover (hl : l.val = P.val * D.val) {R : ℕ} (hR : 1 ≤ R) (e : Site l × Axis) : ∃ w, e ∈ box l P D R w := by
  have : NeZero l.val := ⟨l.pos.ne'⟩
  have hD := D.pos
  refine ⟨fun a => (((e.1 a).val / D.val : ℕ) : ZMod P.val), fun a => ⟨(((e.1 a).val % D.val : ℕ) : ℤ), ?_, ?_⟩⟩
  · rw [abs_of_nonneg (by positivity)]
    have h1 := (Nat.mod_lt (e.1 a).val hD).le
    have h2 : D.val ≤ R * D.val := Nat.le_mul_of_pos_left _ hR
    exact_mod_cast h1.trans h2
  · have h1 : (e.1 a).val / D.val < P.val := by
      rw [Nat.div_lt_iff_lt_mul hD, ← hl]; exact ZMod.val_lt _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Int.cast_natCast, ← Nat.cast_add, mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- **Patches control every function on the lattice**, with a constant that depends on the margin only. -/
theorem variance_of_patch (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (hl : l.val = P.val * D.val) {R S : ℕ} (hR : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ)
    (h : PatchOn haar β l P D R S δ) (F : C(Configuration g l, ℂ)) (F' : (Axis → ZMod P.val) → C(Configuration g l, ℂ))
    (hF' : ∀ w, Dep (box l P D R w)ᶜ (F' w)) :
    ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g l β haar)‖ ^ 2 ∂(wilsonLaw g l β haar) ≤
      2 / min δ 1 * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g l β haar) := by
  classical
  obtain ⟨A, a, d, ε, ha0, -, ha, hd, he, hp⟩ := h
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha0
  have hμ : ∀ (b : Axis → ZMod P.val) (F : C(Configuration g l, ℂ)), ∫ U, F U ∂(wilsonLaw g l β haar) =
      ∫ U, F U * ((wt β (box l P D R b) U * rest haar β (box l P D R b) U : ℝ) : ℂ) ∂(Measure.pi fun _ => haar) := fun b F => by
    rw [law_int]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [split]
  have key := Crude.patch_variance haar (box l P D R) (big l P D R) (fun w => wt β (box l P D R w)) (fun w => rest haar β (box l P D R w))
    (fun w U => Real.exp_pos _) (wt_dep β R) (fun w => rest_dep haar β _) (wilsonLaw g l β haar) hμ
    ⟨fun U => Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β, (Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _⟩
    (fun U => div_pos (Real.exp_pos _) (Z_pos haar β)) (law_int haar β) (cover hl hR) A ha0 ha hd (ε := ε)
    (by rw [← div_lt_iff₀ a0]; linarith)
    (fun f => by
      simp_rw [← map_sum, J_norm]
      exact hp f) F F' hF'
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => integral_nonneg fun U => sq_nonneg _))
  exact div_le_div_of_nonneg_left (by norm_num) (lt_min hδ one_pos) (min_le_min_right _ (by linarith))

/-- **The patch inequality**, for one token and one sequence of periods: patches of a bounded number of blocks with a fixed margin, and the insertion, seen from
outside its own block, bounded. At infinitely many periods and meshes. -/
def PatchBounds (C : WilsonFamily g) [IsProbabilityMeasure C.haar] (v : C.Token) (order : ℕ → ℕ) : Prop :=
  ∃ (R S : ℕ) (K δ : ℝ), 1 ≤ R ∧ 0 < K ∧ 0 < δ ∧ ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    PatchOn C.haar (C.beta N (order k)) (C.period (order k) * C.denominator N) (C.period (order k)) (C.denominator N) R S δ ∧
    ∀ w x, inb _ (C.period (order k)) (C.denominator N) 1 w x → ∀ F : C(Configuration g (C.period (order k) * C.denominator N), ℂ),
      Dep (box _ (C.period (order k)) (C.denominator N) R w)ᶜ F →
      ‖∫ U, C.insertion N (order k) v x U * F U ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ^ 2 ≤
        K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)

/-- **Patches of bounded size give the block inequality at all sizes.** -/
theorem blocks_of_patches (C : WilsonFamily g) [IsProbabilityMeasure C.haar] (v : C.Token) (order : ℕ → ℕ) (h : PatchBounds C v order) :
    Blocks.BlockBounds C v order := by
  obtain ⟨R, S, K, δ, hR, hK, hδ, h⟩ := h
  refine ⟨R, max K (2 / min δ 1), lt_max_of_lt_left hK, (Eventually.of_forall fun n => ?_).frequently⟩
  refine h.mono fun k hk => hk.mono fun N hN => ⟨fun w' F F' _ hF' => ?_, fun w x hx F hF => ?_⟩
  · refine (variance_of_patch C.haar _ rfl hR hδ hN.1 F F' hF').trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun w _ => integral_nonneg fun U => sq_nonneg _)
  · refine (hN.2 w x hx F hF).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun U => sq_nonneg _)

/-- The patch inequality for the energy density along some sequence of periods. -/
def PatchInequality (run : Construction g) : Prop :=
  have := run.family.probability
  ∃ (p : ℕ → ℕ) (hp : StrictMono p) (v : run.family.Token), (run.refine p hp).hierarchy.project v = energy (run.refine p hp).hierarchy ∧
    PatchBounds run.family v (p ∘ (run.refine p hp).indices)

/-- **Existence and the patch inequality give the Clay problem.** Neither is proved here. -/
theorem clay_of_patches (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g),
    run.Realizes B ∧ PatchInequality run) : Clay.YangMillsExistenceAndMassGap := Blocks.clay_of_blocks fun g hg => by
  obtain ⟨B, run, hR, p, hp, v, hv, hb⟩ := h g hg
  have := run.family.probability
  exact ⟨B, run, hR, p, hp, v, hv, blocks_of_patches _ v _ hb⟩

end YMGap.Patches
end
#print axioms YMGap.Patches.variance_of_patch
#print axioms YMGap.Patches.clay_of_patches

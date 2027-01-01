import YMGap.Near
import YMGap.Count

/-! # The patch inequality at strong coupling

For blocks of a fixed number of links there is a `β₀ > 0` such that the patch inequality of `Patches` holds for `|β| ≤ β₀` on every periodic lattice, with one
patch size and margin `1/2`. The bound `β₀` gets worse as the blocks get more links, so this says nothing about the continuum limit, where `β` grows. -/

open OpenAI YangMills
open MeasureTheory Set Filter Function YMGap.BoxAvg YMGap.BoxWilson YMGap.BoxDecay YMGap.Patches
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Strong
variable {g : GaugeGroup} {l P D : ℕ+}

/-- The energy of a plaquette is between 0 and 2. -/
lemma en_bounds (p : Site l × Directions) (U : Configuration g l) : 0 ≤ en p U ∧ en p U ≤ 2 := by
  have h : |((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re| ≤ ((g.n + 1 : ℕ) : ℝ) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      entry_norm_bound_of_unitary (plaquette U p.1 p.2.val.1 p.2.val.2).val.property i i).trans ?_)
    simp
  have n0 : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  have h1 := abs_le.1 h
  have h2 : ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one n0).2 h1.2
  have h3 : -1 ≤ ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ n0]; linarith [h1.1]
  unfold en
  constructor <;> linarith

open Classical in
/-- The number of plaquettes that touch a box does not depend on the lattice. -/
lemma touch (R : ℕ) (w : Axis → ZMod P.val) :
    (Finset.univ.filter fun p : Site l × Directions => (links p ∩ box l P D R w).Nonempty).card ≤
      (2 * (R * D.val + 1) + 1) ^ 4 * Fintype.card Directions := by
  let I : Axis → Finset (ZMod l.val) := fun i =>
    (Finset.Icc (-((R * D.val : ℕ) + 1 : ℤ)) ((R * D.val : ℕ) + 1)).image fun j : ℤ => (((w i).val * D.val : ℕ) : ZMod l.val) + (j : ZMod l.val)
  have hI : ∀ i, (I i).card ≤ 2 * (R * D.val + 1) + 1 := fun i => Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
  have sub : (Finset.univ.filter fun p : Site l × Directions => (links p ∩ box l P D R w).Nonempty) ⊆ Fintype.piFinset I ×ˢ Finset.univ := fun p hp => by
    obtain ⟨e, h1, h2⟩ := (Finset.mem_filter.1 hp).2
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, Finset.mem_univ _⟩
    have h3 := (links_near (p := p) (Or.inl rfl) h1 i).add (inb_near h2 i)
    rw [sub_add_sub_cancel] at h3
    obtain ⟨j, hj, e⟩ := h3
    have hj' := abs_le.1 hj
    refine Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 (by omega), ?_⟩
    rw [← e]; ring
  refine (Finset.card_le_card sub).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_piFinset]
  refine Nat.mul_le_mul_right _ ((Finset.prod_le_prod' fun i _ => hI i).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ]; simp [Axis]

/-- The weight of a box varies little when the coupling `β` is small. -/
lemma wt_vary (R : ℕ) (β : ℝ) (w : Axis → ZMod P.val) (U V : Configuration g l) :
    wt β (box l P D R w) U ≤ Real.exp (4 * ((2 * (R * D.val + 1) + 1) ^ 4 * Fintype.card Directions : ℕ) * |β|) * wt β (box l P D R w) V := by
  classical
  set C : ℕ := (2 * (R * D.val + 1) + 1) ^ 4 * Fintype.card Directions with hC
  let T := Finset.univ.filter fun p : Site l × Directions => (links p ∩ box l P D R w).Nonempty
  have hT : (T.card : ℝ) ≤ C := Nat.cast_le.2 (by convert touch (l := l) (D := D) R w)
  have b : ∀ U : Configuration g l, |∑ p ∈ T, en p U| ≤ 2 * C := fun U => by
    rw [abs_of_nonneg (Finset.sum_nonneg fun p _ => (en_bounds p U).1)]
    refine (Finset.sum_le_card_nsmul _ _ 2 fun p _ => (en_bounds p U).2).trans ?_
    rw [nsmul_eq_mul]; linarith
  have b' : ∀ U : Configuration g l, |β * ∑ p ∈ T, en p U| ≤ 2 * C * |β| := fun U => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (b U) (abs_nonneg _)
  have e : ∀ U : Configuration g l, wt β (box l P D R w) U = Real.exp (-β * ∑ p ∈ T, en p U) := fun U => by
    change Real.exp _ = _
    congr!
  rw [e, e, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := abs_le.1 (b' U)
  have h2 := abs_le.1 (b' V)
  linarith [h1.1, h2.2]

/-- **The patch inequality holds at strong coupling**, on every lattice, with the same patch size and margin. -/
theorem patch_strong (R : ℕ) : ∃ S : ℕ, ∀ D : ℕ+, ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ), |β| ≤ β₀ →
    ∀ l P : ℕ+, l.val = P.val * D.val → PatchOn haar β l P D R S (1 / 2) := by
  classical
  obtain ⟨S, hS⟩ := Count.patches R
  refine ⟨S, fun D => ?_⟩
  set C : ℕ := (2 * (R * D.val + 1) + 1) ^ 4 * Fintype.card Directions with hC
  let G : ℕ := (4 * R + 7) ^ 4
  have G0 : (1 : ℝ) ≤ G := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  let η : ℝ := 1 / (1792 * G)
  have h0 : 0 < η := by positivity
  have h1 : η ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hG4 : 448 * η * G = 1 / 4 := by
    simp only [η]; field_simp; norm_num
  have L0 : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  refine ⟨Real.log (1 + η) / (4 * C + 1), by positivity, fun g haar _ β hβ l P hl => ?_⟩
  obtain ⟨A, a, d, ha0, hAS, ha, hd, hda⟩ := hS l P D hl
  refine ⟨A, a, d, 3 / 4, ha0, hAS, ha, hd, by linarith, fun f => ?_⟩
  have hη : ∀ (b : Axis → ZMod P.val) (U V : Configuration g l), wt β (box l P D R b) U ≤ (1 + η) * wt β (box l P D R b) V := fun b U V => by
    refine (wt_vary R β b U V).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [← Real.exp_log (by linarith : 0 < 1 + η)]
    refine Real.exp_le_exp.2 ?_
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C + 1)).1 hβ
    have h3 : 4 * (C : ℝ) * |β| ≤ |β| * (4 * C + 1) := by nlinarith [abs_nonneg β]
    exact h3.trans h2
  have hμ : ∀ (b : Axis → ZMod P.val) (F : C(Configuration g l, ℂ)), ∫ U, F U ∂(wilsonLaw g l β haar) =
      ∫ U, F U * ((wt β (box l P D R b) U * rest haar β (box l P D R b) U : ℝ) : ℂ) ∂(Measure.pi fun _ => haar) := fun b F => by
    rw [law_int]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [split]
  have key := fun s => Near.every_patch haar (box l P D R) (big l P D R) (fun w => wt β (box l P D R w)) (fun w => rest haar β (box l P D R w))
    (fun w U => Real.exp_pos _) (wt_dep β R) (fun w => rest_dep haar β _) (wilsonLaw g l β haar) hμ h0.le h1 hη
    ⟨fun U => Real.exp (-β * wilsonEnergy U) / Z (l := l) haar β, (Real.continuous_exp.comp (continuous_const.mul energy_cont)).div_const _⟩
    (law_int haar β) (G := G) (fun b => by convert degree hl R b) (A s) f
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have k := key s
  rw [hG4, ← map_sum, J_norm] at k
  simp_rw [J_norm] at k
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at k
  exact k

/-- At strong coupling every function on every lattice is controlled by its fluctuations over the blocks, with the constant 4. -/
theorem variance_strong {R : ℕ} (hR : 1 ≤ R) (D : ℕ+) : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ (g : GaugeGroup) (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ), |β| ≤ β₀ →
    ∀ l P : ℕ+, l.val = P.val * D.val → ∀ (F : C(Configuration g l, ℂ)) (F' : (Axis → ZMod P.val) → C(Configuration g l, ℂ)),
      (∀ w, Dep (box l P D R w)ᶜ (F' w)) →
      ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g l β haar)‖ ^ 2 ∂(wilsonLaw g l β haar) ≤
        4 * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g l β haar) := by
  obtain ⟨S, hS⟩ := patch_strong R
  obtain ⟨β₀, h0, h⟩ := hS D
  refine ⟨β₀, h0, fun g haar _ β hβ l P hl F F' hF' => ?_⟩
  have := variance_of_patch haar β hl hR (by norm_num : (0 : ℝ) < 1 / 2) (h g haar β hβ l P hl) F F' hF'
  norm_num at this ⊢
  exact this

end YMGap.Strong
end
#print axioms YMGap.Strong.patch_strong
#print axioms YMGap.Strong.variance_strong

import YMGap.Mirror
import YMGap.Patches

/-! # Slabs in place of boxes

The second hypothesis of `Patches.clay_of_patches` bounds the insertion seen from outside a box. Here it is replaced by the weaker bound seen from outside a slab
in time: fewer functions have to be tested. -/

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxDecay
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Slab
section Abstract
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {β : Type*} [Fintype β] [DecidableEq β] (B D : β → Set ι) (hBD : ∀ b, B b ⊆ D b)
  (u t : β → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ (b : β) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))
variable (τ : ι → ℕ) (q : ℕ) (hq : ∀ b h, (∃ e ∈ B b, τ e ≤ h) → ∀ e ∈ D b, τ e ≤ h + q)

open Classical in
include hBD hu huD ht hμ hq in
/-- **Decay from a variance inequality**, for a function of low height with a bounded norm. -/
theorem decay {G : ℕ} (hG : ∀ b, (Finset.univ.filter fun a => R B D a b).card ≤ G) {C : ℝ} (hC : 0 ≤ C)
    {h k : ℕ} (hP : ∀ (F : C(ι → X, ℂ)) (F' : β → C(ι → X, ℂ)), (∀ b, Dep (B b)ᶜ (F' b)) →
      ∫ U, ‖F U - ∫ V, F V ∂μ‖ ^ 2 ∂μ ≤ C * ∑ b, ∫ U, ‖F U - F' b U‖ ^ 2 ∂μ)
    {M : ℝ} (hM : 0 ≤ M) {A f : C(ι → X, ℂ)} {c : ℂ} (hfm : ∫ U, f U ∂μ = c) (hfM : ‖J μ f‖ ^ 2 ≤ M) (f1 : Dep {e | τ e ≤ h} f) {Z0 : Set ι}
    (h0 : ∀ F : C(ι → X, ℂ), Dep Z0ᶜ F → ‖∫ U, (A * F) U ∂μ‖ ^ 2 ≤ M * ∫ U, ‖F U‖ ^ 2 ∂μ)
    {SA : Set ι} (hA : Dep SA A) (hs : ∀ e ∈ SA ∪ Z0, h + k * ((G + 1) * q) < τ e) :
    ‖∫ U, (A * f) U ∂μ - (∫ U, A U ∂μ) * c‖ ^ 2 ≤ M ^ 2 * (C * G ^ 2 / (1 + C * G ^ 2)) ^ k := by
  obtain ⟨L, l1, l2, l3, l4⟩ := groups (R B D) (fun a b h => R_symm B D a b h) hG
  set T := rn m B u hu L.flatten with hT
  have cA := cone m B D hBD u t hu huD ht μ hμ τ q hq L l2 k f1 hA (by rw [l1]; exact fun e he => hs e (Or.inl he))
  rw [l1, ← hT] at cA
  have off : Dep Z0ᶜ (T^[k] f) := cA.1.mono fun e he hb => absurd he (not_le.2 (hs e (Or.inr hb)))
  have it : ∀ k, T^[k] (f - ContinuousMap.const (ι → X) c) = T^[k] f - ContinuousMap.const (ι → X) c := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hT, run_sub, run_const, Function.iterate_succ_apply']
  have mean : ∀ k, ∫ U, (T^[k] (f - ContinuousMap.const (ι → X) c)) U ∂μ = 0 := fun k => by
    induction k with
    | zero =>
      change ∫ U, (f U - c) ∂μ = 0
      rw [integral_sub (int_cont μ f.continuous) (integrable_const c), hfm, integral_const]
      simp
    | succ k ih => rw [Function.iterate_succ_apply', hT, run_mean m B u t hu ht μ hμ, ← hT, ih]
  have one : ∀ ψ : C(ι → X, ℂ), ∫ U, T ψ U ∂μ = 0 → ‖J μ (T ψ)‖ ^ 2 ≤ C * G ^ 2 / (1 + C * G ^ 2) * ‖J μ ψ‖ ^ 2 := fun ψ hψ => by
    have a1 := hP (T ψ) (fun b => E m B u hu b (T ψ)) fun b => Eoff m B u hu b _
    rw [hψ] at a1
    simp_rw [sub_zero] at a1
    have a2 : ∀ b, ∫ U, ‖T ψ U - E m B u hu b (T ψ) U‖ ^ 2 ∂μ = ‖J μ (T ψ - E m B u hu b (T ψ))‖ ^ 2 := fun b => (J_norm μ (T ψ - E m B u hu b (T ψ))).symm
    simp_rw [a2] at a1
    rw [← J_norm] at a1
    have a3 := lost (J μ) (fun b => E m B u hu b) (symm m B u t hu ht μ hμ) (fun b f => avg_idem ..) (R B D)
      (comm m B D u t hu huD ht μ hμ) (fun a b h => R_symm B D a b h) hG L.flatten l3 l4 ψ
    have a4 := a1.trans (mul_le_mul_of_nonneg_left a3 hC)
    have p : 0 < 1 + C * (G : ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ p]
    linarith
  have all : ∀ j, j ≤ k → ‖J μ (T^[j] (f - ContinuousMap.const (ι → X) c))‖ ^ 2 ≤ (C * G ^ 2 / (1 + C * G ^ 2)) ^ j * ‖J μ (f - ContinuousMap.const (ι → X) c)‖ ^ 2 := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := mean (j + 1)
      rw [Function.iterate_succ_apply'] at this ⊢
      refine (one _ this).trans ?_
      rw [pow_succ' (C * (G : ℝ) ^ 2 / (1 + C * G ^ 2)) j, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (by positivity)
  have start : ‖J μ (f - ContinuousMap.const (ι → X) c)‖ ^ 2 ≤ M := by
    have b1' : ‖J μ (f - ContinuousMap.const (ι → X) c)‖ ^ 2 ≤ ‖J μ f‖ ^ 2 := by
      have o : ⟪J μ (f - ContinuousMap.const (ι → X) c), J μ (ContinuousMap.const (ι → X) c)⟫_ℂ = 0 := by
        rw [← inner_conj_symm, J_inner]
        have := mean 0
        have e : ∀ U, ((f - ContinuousMap.const (ι → X) c) * star (ContinuousMap.const (ι → X) c)) U = (f - ContinuousMap.const (ι → X) c) U * star c := fun U => rfl
        simp_rw [e]
        rw [integral_mul_const]
        simp only [Function.iterate_zero, id_eq] at this
        rw [this, zero_mul, map_zero]
      have := norm_add_sq (𝕜 := ℂ) (J μ (f - ContinuousMap.const (ι → X) c)) (J μ (ContinuousMap.const (ι → X) c))
      rw [o, ← map_add, sub_add_cancel] at this
      simp only [map_zero, mul_zero, add_zero] at this
      nlinarith [sq_nonneg ‖J μ (ContinuousMap.const (ι → X) c)‖]
    exact b1'.trans hfM
  have fin := h0 (T^[k] (f - ContinuousMap.const (ι → X) c)) (by
    rw [it k]
    exact fun U V h => by rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, off U V h]; rfl)
  rw [← J_norm] at fin
  have e5 : ∫ U, (A * T^[k] (f - ContinuousMap.const (ι → X) c)) U ∂μ = ∫ U, (A * f) U ∂μ - (∫ U, A U ∂μ) * c := by
    rw [it k, mul_sub, ← cA.2]
    change ∫ U, ((A * T^[k] f) U - A U * c) ∂μ = _
    rw [integral_sub (int_cont μ (A * T^[k] f).continuous) ((int_cont μ A.continuous).mul_const c), integral_mul_const]
  rw [e5] at fin
  refine fin.trans ?_
  rw [sq M, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((all k le_rfl).trans (mul_le_mul_of_nonneg_left start (by positivity))).trans_eq (mul_comm _ _)) hM

end Abstract

section One
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X] (Z : Set ι)
  (u t : C(ι → X, ℝ)) (hu : ∀ U, 0 < u U) (ht : Dep Zᶜ t) (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ F : C(ι → X, ℂ), ∫ U, F U ∂μ = ∫ U, F U * ((u U * t U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))

include ht hμ in
/-- The bound against all functions of the outside is the bound on the average. -/
lemma avg_norm {M : ℝ} (hM : 0 ≤ M) {A : C(ι → X, ℂ)} (h1 : ∀ F : C(ι → X, ℂ), Dep Zᶜ F → ‖∫ U, (A * F) U ∂μ‖ ^ 2 ≤ M * ∫ U, ‖F U‖ ^ 2 ∂μ) :
    ‖J μ (avg m Z u hu A)‖ ^ 2 ≤ M := by
  have ad := adj m (fun _ : Unit => Z) (fun _ => u) (fun _ => t) (fun _ => hu) (fun _ => ht) μ (fun _ => hμ) ()
  set f := avg m Z u hu A with hf
  have b2 := h1 (star f) (fun U V h => congrArg star (avg_dep_off m Z u hu A U V h))
  have b3 : ∫ U, (A * star f) U ∂μ = ((‖J μ f‖ ^ 2 : ℝ) : ℂ) := by
    have e1 := ad A (star f)
    change ∫ U, (avg m Z u hu A * star f) U ∂μ = ∫ U, (A * avg m Z u hu (star f)) U ∂μ at e1
    rw [hf, ← avg_star, avg_idem, avg_star, ← hf] at e1
    rw [← e1, ← J_inner, inner_self_eq_norm_sq_to_K]
    norm_cast
  have b4 : ∫ U, ‖(star f) U‖ ^ 2 ∂μ = ‖J μ f‖ ^ 2 := by
    rw [J_norm]
    exact integral_congr_ae (Eventually.of_forall fun U => by change ‖star (f U)‖ ^ 2 = _; rw [norm_star])
  rw [b3, b4, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq (‖J μ f‖ ^ 2)] at b2
  by_cases z : ‖J μ f‖ ^ 2 = 0
  · rw [z]; exact hM
  · exact le_of_mul_le_mul_right b2 (lt_of_le_of_ne (sq_nonneg _) (Ne.symm z))

end One

open OpenAI YangMills YangMills.Wilson YMGap.BoxWilson YMGap.Patches

section Lattice
variable {g : GaugeGroup} {l P D : ℕ+}

/-- The links whose time is within `R` units of the time of a site. -/
def slab (D : ℕ+) (R : ℕ) (x : Site l) : Set (Site l × Axis) := {e | near ((R * D.val : ℕ) : ℤ) (e.1 timeAxis - x timeAxis)}

lemma slab_wt_dep (β : ℝ) (R : ℕ) (x : Site l) :
    Dep {e | near ((R * D.val : ℕ) + 1 : ℤ) (e.1 timeAxis - x timeAxis)} (wt (g := g) β (slab D R x)) := fun U V h => by
  classical
  change Real.exp _ = Real.exp _
  congr 2
  refine Finset.sum_congr rfl fun p hp => en_dep p U V fun e he => h e ?_
  obtain ⟨e', h1, h2⟩ := (Finset.mem_filter.1 hp).2
  have := (links_near he h1 timeAxis).add (show near _ _ from h2)
  rw [sub_add_sub_cancel] at this
  exact this.mono (by omega)

variable {haar : Measure g.image} [IsProbabilityMeasure haar] {β : ℝ}

/-- **Two insertions far apart in time** are independent up to an exponentially small error. -/
lemma cov (hl : l.val = P.val * D.val) (R n k : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ (F : C(Configuration g l, ℂ)) (F' : (Axis → ZMod P.val) → C(Configuration g l, ℂ)),
      (∀ w, Dep (box l P D R w)ᶜ (F' w)) → ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g l β haar)‖ ^ 2 ∂(wilsonLaw g l β haar) ≤
        K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g l β haar))
    {A A' : C(Configuration g l, ℂ)} {x y : Site l}
    (h0 : ∀ F : C(Configuration g l, ℂ), Dep (slab D R x)ᶜ F → ‖∫ U, A U * F U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤ K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g l β haar))
    (h1 : ∀ F : C(Configuration g l, ℂ), Dep (slab D R y)ᶜ F → ‖∫ U, A' U * F U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤ K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g l β haar))
    (hA : Dep {e | near (D.val : ℤ) (e.1 timeAxis - x timeAxis)} A) (hA' : Dep {e | near (D.val : ℤ) (e.1 timeAxis - y timeAxis)} A')
    {c : ℤ} (hc : y timeAxis - x timeAxis = (c : ZMod l.val)) (c1 : ((n : ℤ) - 2) * D.val ≤ c) (c2 : c ≤ (n + 3) * D.val)
    (hn : k * (((4 * R + 7) ^ 4 + 1) * (2 * R + 1)) + (2 * R + 6) ≤ n) (hPn : 2 * (n + R + 5) ≤ P.val) :
    ‖∫ U, A U * A' U ∂(wilsonLaw g l β haar) - (∫ U, A U ∂(wilsonLaw g l β haar)) * ∫ U, A' U ∂(wilsonLaw g l β haar)‖ ^ 2 ≤
      K ^ 2 * (K * ((4 * R + 7) ^ 4 : ℕ) ^ 2 / (1 + K * ((4 * R + 7) ^ 4 : ℕ) ^ 2)) ^ k := by
  classical
  have : NeZero l.val := ⟨l.pos.ne'⟩
  have : NeZero P.val := ⟨P.pos.ne'⟩
  have hD : 1 ≤ D.val := D.pos
  have hD0 : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
  let τ : Site l × Axis → ℕ := fun e => (e.1 timeAxis - y timeAxis).valMinAbs.natAbs
  have hsp : ∀ (S : Set (Site l × Axis)) (F : C(Configuration g l, ℂ)), ∫ U, F U ∂(wilsonLaw g l β haar) =
      ∫ U, F U * ((wt β S U * rest haar β S U : ℝ) : ℂ) ∂(Measure.pi fun _ => haar) := fun S F => by
    rw [law_int]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    rw [split]
  have high : ∀ e ∈ {e : Site l × Axis | near (D.val : ℤ) (e.1 timeAxis - x timeAxis)} ∪ slab D R x,
      (R + 2) * D.val + k * (((4 * R + 7) ^ 4 + 1) * ((2 * R + 1) * D.val)) < τ e := by
    intro e he
    have n1 : near (((R + 1) * D.val : ℕ) : ℤ) (e.1 timeAxis - x timeAxis) := by
      rcases he with he | he
      · refine near.mono he ?_
        push_cast; nlinarith
      · refine near.mono he ?_
        push_cast; nlinarith
    obtain ⟨j, hj, ej⟩ := n1
    have hD' : (1 : ℤ) ≤ D.val := by exact_mod_cast hD
    push_cast at hj
    have hj' := abs_le.1 hj
    have hPn' : (2 * (n + R + 5) : ℤ) ≤ P.val := by exact_mod_cast hPn
    have hn' : (k * (((4 * R + 7) ^ 4 + 1) * (2 * R + 1)) + (2 * R + 6) : ℤ) ≤ n := by exact_mod_cast hn
    have m1 : (2 * (n + R + 5) : ℤ) * D.val ≤ P.val * D.val := mul_le_mul_of_nonneg_right hPn' (by omega)
    have m2 := mul_le_mul_of_nonneg_right hn' (by omega : (0 : ℤ) ≤ D.val)
    have v : (e.1 timeAxis - y timeAxis).valMinAbs = j - c := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [← ej, ← hc]; ring
      · rw [hl]; push_cast
        nlinarith [hj'.1, hj'.2]
      · rw [hl]; push_cast
        nlinarith [hj'.1, hj'.2, (Nat.cast_nonneg n : (0 : ℤ) ≤ n), (Nat.cast_nonneg R : (0 : ℤ) ≤ R), mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (by omega : (0 : ℤ) ≤ D.val), mul_nonneg (Nat.cast_nonneg R : (0 : ℤ) ≤ R) (by omega : (0 : ℤ) ≤ D.val)]
    change _ < (e.1 timeAxis - y timeAxis).valMinAbs.natAbs
    rw [v]
    zify
    have : (j - c) ≤ |j - c| := le_abs_self _
    have : -(j - c) ≤ |j - c| := neg_le_abs _
    nlinarith [hj'.1, hj'.2]

  let f := avg haar (slab D R y) (wt β (slab D R y)) (fun _ => Real.exp_pos _) A'
  have ad := adj haar (fun _ : Unit => slab D R y) (fun _ => wt β (slab D R y)) (fun _ => rest haar β (slab D R y)) (fun _ _ => Real.exp_pos _)
    (fun _ => rest_dep haar β _) (wilsonLaw g l β haar) (fun _ => hsp _) ()
  have me := mean_E haar (fun _ : Unit => slab D R y) (fun _ => wt β (slab D R y)) (fun _ => rest haar β (slab D R y)) (fun _ _ => Real.exp_pos _)
    (fun _ => rest_dep haar β _) (wilsonLaw g l β haar) (fun _ => hsp _) () A'
  have hf : ∫ U, (A * f) U ∂(wilsonLaw g l β haar) = ∫ U, (A * A') U ∂(wilsonLaw g l β haar) := by
    have a1 := ad A A'
    have a2 : avg haar (slab D R y) (wt β (slab D R y)) (fun _ => Real.exp_pos _) A = A := avg_off _ _ _ _ (hA.mono fun e he hb => by
      have h3 := high e (Or.inl he)
      have h4 : τ e ≤ R * D.val := abs_near hb
      have h5 : R * D.val ≤ (R + 2) * D.val := Nat.mul_le_mul_right _ (by omega)
      omega)
    change ∫ U, (avg haar (slab D R y) (wt β (slab D R y)) (fun _ => Real.exp_pos _) A * A') U ∂_ = _ at a1
    rw [a2] at a1
    exact a1.symm
  have main := Slab.decay haar (box l P D R) (big l P D R) (box_big R) (fun w => wt β (box l P D R w)) (fun w => rest haar β (box l P D R w))
    (fun w U => Real.exp_pos _) (wt_dep β R) (fun w => rest_dep haar β _) (wilsonLaw g l β haar) (fun w F => hsp _ F) τ ((2 * R + 1) * D.val) ?_
    (G := (4 * R + 7) ^ 4) (degree hl R) hK hP hK (A := A) (f := f) me
    (avg_norm haar (slab D R y) _ _ _ (rest_dep haar β _) (wilsonLaw g l β haar) (hsp _) hK h1) (h := (R + 2) * D.val) (k := k) ?_ h0 hA high
  · rw [hf] at main; exact main
  · rintro w h ⟨e, he, h2⟩ e' he'
    refine abs_near ?_
    have := ((he' timeAxis).add (inb_near he timeAxis).neg).add (near_abs h2)
    rw [show e'.1 timeAxis - (((w timeAxis).val * D.val : ℕ) : ZMod l.val) + -(e.1 timeAxis - (((w timeAxis).val * D.val : ℕ) : ZMod l.val)) +
      (e.1 timeAxis - y timeAxis) = e'.1 timeAxis - y timeAxis by ring] at this
    refine this.mono ?_
    push_cast
    linarith
  · refine (avg_dep haar (slab D R y) _ _ hA' (slab_wt_dep (D := D) β R y)).mono fun e he => ?_
    rcases he.1 with h | h
    · refine abs_near (near.mono h ?_)
      push_cast; nlinarith
    · refine abs_near (near.mono h ?_)
      push_cast; nlinarith

end Lattice

/-- **The patch inequality and the slab bound**, for one token and one sequence of periods, at infinitely many periods and meshes. -/
def SlabBounds {g : GaugeGroup} (C : WilsonFamily g) [IsProbabilityMeasure C.haar] (v : C.Token) (order : ℕ → ℕ) : Prop :=
  ∃ (R S : ℕ) (K δ : ℝ), 1 ≤ R ∧ 0 < K ∧ 0 < δ ∧ ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    PatchOn C.haar (C.beta N (order k)) (C.period (order k) * C.denominator N) (C.period (order k)) (C.denominator N) R S δ ∧
    ∀ x (F : C(Configuration g (C.period (order k) * C.denominator N), ℂ)), Dep (slab (C.denominator N) R x)ᶜ F →
      ‖∫ U, C.insertion N (order k) v x U * F U ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ^ 2 ≤
        K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)

/-- **A variance inequality on boxes and the slab bound**, for one token and one sequence of periods, at infinitely many periods and meshes. -/
def VarBounds {g : GaugeGroup} (C : WilsonFamily g) [IsProbabilityMeasure C.haar] (v : C.Token) (order : ℕ → ℕ) : Prop :=
  ∃ (R : ℕ) (K : ℝ), 1 ≤ R ∧ 0 < K ∧ ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    (∀ (F : C(Configuration g (C.period (order k) * C.denominator N), ℂ)) (F' : (Axis → ZMod (C.period (order k)).val) → C(Configuration g (C.period (order k) * C.denominator N), ℂ)),
      (∀ w, Dep (box _ (C.period (order k)) (C.denominator N) R w)ᶜ (F' w)) →
      ∫ U, ‖F U - ∫ V, F V ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar) ≤
      K * ∑ w, ∫ U, ‖F U - F' w U‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)) ∧
    ∀ x (F : C(Configuration g (C.period (order k) * C.denominator N), ℂ)), Dep (slab (C.denominator N) R x)ᶜ F →
      ‖∫ U, C.insertion N (order k) v x U * F U ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)‖ ^ 2 ≤
        K * ∫ U, ‖F U‖ ^ 2 ∂(wilsonLaw g _ (C.beta N (order k)) C.haar)

theorem var_of_slabs {g : GaugeGroup} (C : WilsonFamily g) [IsProbabilityMeasure C.haar] (w : C.Token) (order : ℕ → ℕ) (h : SlabBounds C w order) :
    VarBounds C w order := by
  obtain ⟨R, S, K₀, δ, hR, hK₀, hδ, h⟩ := h
  refine ⟨R, max K₀ (2 / min δ 1), hR, lt_max_of_lt_left hK₀, h.mono fun k hk => hk.mono fun N hN => ⟨fun F F' hF' => ?_, fun x F hF => ?_⟩⟩
  · refine (variance_of_patch C.haar _ rfl hR hδ hN.1 F F' hF').trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun w _ => integral_nonneg fun U => sq_nonneg _)
  · refine (hN.2 x F hF).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun U => sq_nonneg _)

open YMGap.Blocks

set_option maxHeartbeats 1000000 in
/-- **Steps at single sites from the variance inequality and slabs.** -/
theorem sparse_of_var {g : GaugeGroup} (C : WilsonFamily g) [IsProbabilityMeasure C.haar] (hr : WilsonRegularity C)
    (ht : ∀ N p v (x b : Site (C.period p * C.denominator N)) U, C.insertion N p v (x + b) U = C.insertion N p v x (fun e => U (e.1 + b, e.2)))
    {order : ℕ → ℕ} (ho : StrictMono order) (w : C.Token) (h : VarBounds C w order) : Lat.SparseDecay C w order := by
  let v : Fin 2 → C.Token := fun _ => w
  obtain ⟨R, K, hR, hK, h⟩ := h
  replace h := (Eventually.of_forall fun _ : ℕ => h).frequently (f := atTop)
  let κ : ℝ := 1
  have hκ : 0 < κ := one_pos
  obtain ⟨s0, hs0⟩ := ins_dep hr (v 0)
  obtain ⟨s1, hs1⟩ := ins_dep hr (v 1)
  let G : ℕ := (4 * R + 7) ^ 4
  let Q : ℕ := (G + 1) * (2 * R + 1)
  have hQ : 0 < Q := by positivity
  let θ : ℝ := K * (G : ℝ) ^ 2 / (1 + K * (G : ℝ) ^ 2)
  have hG : (0 : ℝ) < G := by simp only [G]; positivity
  have θ0 : 0 < θ := by positivity
  have θ1 : θ < 1 := by rw [div_lt_one (by positivity)]; linarith
  let L : ℝ := -Real.log θ
  have hL : 0 < L := neg_pos.2 (Real.log_neg θ0 θ1)
  have hθ : ∀ j : ℕ, θ ^ j = Real.exp (-(L * j)) := fun j => by
    rw [show -(L * j) = j * Real.log θ by simp only [L]; ring, Real.exp_nat_mul, Real.exp_log θ0]
  let c : ℕ := 2 * R + 6
  let a : ℝ := L / (2 * Q)
  have ha : 0 < a := by positivity
  let K' : ℝ := K * Real.exp (L * (c / (2 * Q) + 1))
  let b : ℝ := min κ a
  have hb : 0 < b := lt_min hκ ha
  have hlim : Tendsto (fun n : ℕ => (2 * K' + 1) * Real.exp (-(b / 2 * n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => b / 2 * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * K' + 1)
    simpa [Function.comp_def] using this
  refine ⟨b / 2, half_pos hb, (h.and_eventually ((eventually_ge_atTop c).and (hlim.eventually (gt_mem_nhds one_pos)))).mono
    fun n ⟨h, hn, hsm⟩ => ?_⟩
  have eP : ∀ᶠ k : ℕ in atTop, 2 * (n + R + 5) ≤ (C.period (order k)).val :=
    (C.periodStrict.tendsto_atTop.comp ho.tendsto_atTop).eventually_ge_atTop _
  have eD : ∀ᶠ N : ℕ in atTop, s0 ≤ (C.denominator N).val ∧ s1 ≤ (C.denominator N).val :=
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop _).and (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop _)
  refine (h.and_eventually eP).mono fun k ⟨h, hP⟩ => (h.and_eventually eD).mono fun N ⟨⟨h1, h2'⟩, d0, d1⟩ => ?_
  have h2 := fun _ : Fin 2 => h2'
  let x : Site (C.period (order k) * C.denominator N) := 0
  let y : Site (C.period (order k) * C.denominator N) := Lat.timeSite C N (order k) n
  have hy' : y + unit C N (order k) = Lat.timeSite C N (order k) (n + 1) := by
    simp only [y, Blocks.unit, Lat.timeSite]
    rw [show (timeAxis : Axis) = 3 from rfl, ← Pi.single_add]
    rw [show (n + 1) * (C.denominator N).val = n * (C.denominator N).val + (C.denominator N).val by ring, Nat.cast_add]
  have hx1 : ‖C.place N (order k) x‖ < 1 := by simp only [x]; rw [Lat.place_zero, norm_zero]; exact one_pos
  have hy1 : ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < 1 := by
    simp only [y]
    rw [Lat.place_time N (order k) n (by omega), show (timeAxis : Axis) = 3 from rfl, sub_self, norm_zero]; exact one_pos
  have ev : (![w, w] : Fin 2 → C.Token) = v := by ext i; fin_cases i <;> rfl
  unfold Lat.latticeTwo
  rw [ev, ← hy']
  change ‖C.finiteMoment N (order k) v ![x, y] - C.finiteMoment N (order k) v ![x, y + unit C N (order k)]‖ ≤ _
  set μ := wilsonLaw g (C.period (order k) * C.denominator N) (C.beta N (order k)) C.haar with hμ
  let I : Fin 2 → Site (C.period (order k) * C.denominator N) → C(Configuration g (C.period (order k) * C.denominator N), ℂ) :=
    fun i x => ⟨C.insertion N (order k) (v i) x, hr.continuous N (order k) (v i) x⟩
  have mom : ∀ y, C.finiteMoment N (order k) v ![x, y] = ∫ U, I 0 x U * I 1 y U ∂μ := fun y => by
    unfold WilsonFamily.finiteMoment
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [Fin.prod_univ_two]
    rfl
  have px : ∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧ x i = (j : ZMod (C.period (order k) * C.denominator N).val) := fun i => by
    obtain ⟨j, hj, e⟩ := int_place C N (order k) x i 0 (by
      have := (PiLp.norm_apply_le (C.place N (order k) x) i).trans_lt hx1
      simpa using this)
    exact ⟨j, hj, by rw [e]; simp⟩
  have py : ∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧
      y i = (((if i = timeAxis then (n : ℤ) else 0) * (C.denominator N).val + j : ℤ) : ZMod (C.period (order k) * C.denominator N).val) := fun i =>
    int_place C N (order k) y i _ (by
      have := (PiLp.norm_apply_le (C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)) i).trans_lt hy1
      rw [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs] at this
      by_cases hi : i = timeAxis
      · simpa [hi] using this
      · simpa [hi] using this)
  have py' : ∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧
      (y + unit C N (order k)) i = (((if i = timeAxis then ((n + 1 : ℕ) : ℤ) else 0) * (C.denominator N).val + j : ℤ) : ZMod (C.period (order k) * C.denominator N).val) := fun i => by
    obtain ⟨j, hj, e⟩ := py i
    refine ⟨j, hj, ?_⟩
    by_cases hi : i = timeAxis
    · subst hi
      rw [unit_time, e, if_pos rfl, if_pos rfl]; exact g1 _ _ _
    · rw [unit_ne _ _ _ _ hi, e, if_neg hi, if_neg hi]
  let j : ℕ := (n - c) / (2 * Q)
  have hj : 2 * j * Q + c ≤ n := by
    have := Nat.div_mul_le_self (n - c) (2 * Q)
    have e : 2 * j * Q = (n - c) / (2 * Q) * (2 * Q) := by simp only [j]; ring
    omega
  have hj2 : (n : ℝ) ≤ (j + 1) * (2 * Q) + c := by
    have := Nat.lt_div_mul_add (a := n - c) (b := 2 * Q) (by omega)
    have e : n ≤ (j + 1) * (2 * Q) + c := by
      have : (j + 1) * (2 * Q) = (n - c) / (2 * Q) * (2 * Q) + 2 * Q := by simp only [j]; ring
      omega
    exact_mod_cast e
  have est : ∀ m : ℕ, (m = n ∨ m = n + 1) → ∀ y : Site (C.period (order k) * C.denominator N),
      (∀ i, ∃ j : ℤ, |j| ≤ (C.denominator N).val ∧ y i = (((if i = timeAxis then (m : ℤ) else 0) * (C.denominator N).val + j : ℤ) : ZMod (C.period (order k) * C.denominator N).val)) →
      ‖∫ U, I 0 x U * I 1 y U ∂μ - (∫ U, I 0 x U ∂μ) * ∫ U, I 1 y U ∂μ‖ ≤ K' * Real.exp (-(b * n)) := fun m hm y hy => by
    have : NeZero (C.period (order k)).val := ⟨(C.period (order k)).pos.ne'⟩
    have mP : m < (C.period (order k)).val := by omega
    have i0 : inb (C.period (order k) * C.denominator N) (C.period (order k)) (C.denominator N) 1 0 x := fun i => by
      obtain ⟨j, hj, e⟩ := px i
      exact ⟨j, by simpa using hj, by rw [e]; exact g2 _ _⟩
    have i1 : inb (C.period (order k) * C.denominator N) (C.period (order k)) (C.denominator N) 1 (fun i => if i = timeAxis then (m : ZMod (C.period (order k)).val) else 0) y := fun i => by
      obtain ⟨j, hj, e⟩ := hy i
      refine ⟨j, by simpa using hj, ?_⟩
      rw [e]
      by_cases hi : i = timeAxis
      · simp only [hi, if_true]
        rw [ZMod.val_natCast_of_lt mP]; exact g3 _ _ _
      · simp only [hi, if_false, zero_mul, zero_add]; exact g2 _ _
    obtain ⟨jx, hjx, ex⟩ := px timeAxis
    obtain ⟨jy, hjy, ey⟩ := hy timeAxis
    rw [if_pos rfl] at ey
    have q1 := abs_le.1 hjx
    have q2 := abs_le.1 hjy
    have hD : (1 : ℤ) ≤ (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
    have hm' : (n : ℤ) ≤ m ∧ (m : ℤ) ≤ n + 1 := by omega
    have r1 := mul_le_mul_of_nonneg_right hm'.1 (by omega : (0 : ℤ) ≤ (C.denominator N).val)
    have r2 := mul_le_mul_of_nonneg_right hm'.2 (by omega : (0 : ℤ) ≤ (C.denominator N).val)
    have main := cov (haar := C.haar) (β := C.beta N (order k)) (PNat.mul_coe _ _) R n (2 * j) hK.le h1 (A := I 0 x) (A' := I 1 y)
      (h2 0 x) (h2 1 y) ((hs0 N (order k) x d0).mono fun e he => he timeAxis) ((hs1 N (order k) y d1).mono fun e he => he timeAxis)
      (c := m * (C.denominator N).val + jy - jx) (by rw [ey, ex]; exact g4 _ _) (by nlinarith) (by nlinarith) hj hP
    have e2 : K ^ 2 * (K * ((4 * R + 7) ^ 4 : ℕ) ^ 2 / (1 + K * ((4 * R + 7) ^ 4 : ℕ) ^ 2)) ^ (2 * j) = (K * θ ^ j) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm j 2]
    rw [e2] at main
    have m2 := le_of_sq_le_sq main (by positivity)
    refine m2.trans ?_
    rw [hθ, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le
    have b1 : b * n ≤ a * n := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    have b2 : a * n ≤ L * (j + 1 + c / (2 * Q)) := by
      have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
      have : a * n ≤ a * ((j + 1) * (2 * Q) + c) := mul_le_mul_of_nonneg_left hj2 ha.le
      refine this.trans_eq ?_
      simp only [a]; field_simp
    linarith
  have e1 := est n (Or.inl rfl) y py
  have e2 := est (n + 1) (Or.inr rfl) _ py'
  have e3 : ‖∫ U, I 0 x U ∂μ‖ * ‖∫ U, I 1 y U ∂μ - ∫ U, I 1 (y + unit C N (order k)) U ∂μ‖ ≤ Real.exp (-(κ * n)) := by
    have : ∫ U, I 1 (y + unit C N (order k)) U ∂μ = ∫ U, I 1 y U ∂μ := mean_shift C hr.continuous ht N (order k) w y (unit C N (order k))
    rw [this, sub_self, norm_zero, mul_zero]; exact (Real.exp_pos _).le
  have e3' : ‖(∫ U, I 0 x U ∂μ) * (∫ U, I 1 y U ∂μ - ∫ U, I 1 (y + unit C N (order k)) U ∂μ)‖ ≤ Real.exp (-(b * n)) := by
    rw [norm_mul]
    exact e3.trans (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))))
  rw [mom, mom]
  set p := ∫ U, I 0 x U * I 1 y U ∂μ
  set p' := ∫ U, I 0 x U * I 1 (y + unit C N (order k)) U ∂μ
  set α := ∫ U, I 0 x U ∂μ
  set γ := ∫ U, I 1 y U ∂μ
  set γ' := ∫ U, I 1 (y + unit C N (order k)) U ∂μ
  have e : p - p' = (p - α * γ) - (p' - α * γ') + α * (γ - γ') := by ring
  rw [e]
  have f1 := norm_add_le ((p - α * γ) - (p' - α * γ')) (α * (γ - γ'))
  have f2 := norm_sub_le (p - α * γ) (p' - α * γ')
  have f3 : Real.exp (-(b * n)) = Real.exp (-(b / 2 * n)) * Real.exp (-(b / 2 * n)) := by rw [← Real.exp_add]; congr 1; ring
  have f4 : (2 * K' + 1) * Real.exp (-(b * n)) ≤ Real.exp (-(b / 2 * n)) := by
    rw [f3, ← mul_assoc]
    have := mul_le_mul_of_nonneg_right hsm.le (Real.exp_pos (-(b / 2 * n))).le
    linarith
  linarith


/-- The patch inequality and the slab bound for the energy density along some sequence of periods. -/
def SlabInequality {g : GaugeGroup} (run : Construction g) : Prop :=
  have := run.family.probability
  ∃ (p : ℕ → ℕ) (hp : StrictMono p) (v : run.family.Token), (run.refine p hp).hierarchy.project v = energy (run.refine p hp).hierarchy ∧
    SlabBounds run.family v (p ∘ (run.refine p hp).indices)

/-- The variance inequality and the slab bound for the energy density along some sequence of periods. -/
def VarInequality {g : GaugeGroup} (run : Construction g) : Prop :=
  have := run.family.probability
  ∃ (p : ℕ → ℕ) (hp : StrictMono p) (v : run.family.Token), (run.refine p hp).hierarchy.project v = energy (run.refine p hp).hierarchy ∧
    VarBounds run.family v (p ∘ (run.refine p hp).indices)

theorem hasMass_of_var {g : GaugeGroup} {B : Maxwell.Reference g} {run : Construction g} (hR : run.Realizes B) (h : VarInequality run) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p), Clay.HasMass (run.refine p hp).hierarchy := by
  have := run.family.probability
  obtain ⟨p, hp, v, hv, hb⟩ := h
  obtain ⟨_, lattice, values, hF, hL⟩ := hR
  have L := hL p hp
  have hm := hp.comp (run.refine p hp).increasing
  obtain ⟨W⟩ := L.ward
  obtain ⟨P⟩ := L.vacuumSectors
  have hs := sparse_of_var run.family lattice.regular lattice.translate hm v hb
  obtain ⟨κ, A, hκ, hu⟩ := (Lat.sparse_iff_uniform _ L.reconstruction P hF hm L.pointwise hv).1 hs
  obtain ⟨m, hmm⟩ := hu (run.refine p hp).hierarchy.selected
  exact ⟨p, hp, (Clay.hasMass_iff L).2 ⟨κ, m, A, hκ, hmm⟩⟩

/-- **Existence, the variance inequality and the slab bound give the Clay problem.** None of them is proved here. -/
theorem clay_of_var (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g),
    run.Realizes B ∧ VarInequality run) : Clay.YangMillsExistenceAndMassGap := fun g hg => by
  obtain ⟨B, run, hR, hb⟩ := h g hg
  exact ⟨B, run, hR, hasMass_of_var hR hb⟩

/-- **Existence, the patch inequality and the slab bound give the Clay problem.** None of them is proved here. -/
theorem clay_of_slabs (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (B : Maxwell.Reference g) (run : Construction g),
    run.Realizes B ∧ SlabInequality run) : Clay.YangMillsExistenceAndMassGap := clay_of_var fun g hg => by
  obtain ⟨B, run, hR, p, hp, v, hv, hb⟩ := h g hg
  have := run.family.probability
  exact ⟨B, run, hR, p, hp, v, hv, var_of_slabs _ v _ hb⟩

end YMGap.Slab
end
#print axioms YMGap.Slab.clay_of_slabs

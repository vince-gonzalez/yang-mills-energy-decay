import YMGap.BoxProj
import YMGap.BoxAvg

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.BoxDecay
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {β : Type*} [Fintype β] [DecidableEq β] (B D : β → Set ι) (hBD : ∀ b, B b ⊆ D b)
  (u t : β → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ (b : β) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m))

/-- The average over a box. -/
abbrev E (b : β) : C(ι → X, ℂ) →ₗ[ℂ] C(ι → X, ℂ) := avg m (B b) (u b) (hu b)

/-- Two boxes that feel each other. -/
def R (a b : β) : Prop := (D a ∩ B b).Nonempty ∨ (D b ∩ B a).Nonempty

lemma R_symm (a b : β) (h : R B D a b) : R B D b a := h.symm

/-- Continuous functions as square integrable functions. -/
def J : C(ι → X, ℂ) →ₗ[ℂ] Lp ℂ 2 μ := (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap

lemma J_inner (f g : C(ι → X, ℂ)) : ⟪J μ f, J μ g⟫_ℂ = ∫ U, (g * star f) U ∂μ := ContinuousMap.inner_toLp (𝕜 := ℂ) μ f g

lemma J_norm (f : C(ι → X, ℂ)) : ‖J μ f‖ ^ 2 = ∫ U, ‖f U‖ ^ 2 ∂μ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (J μ f)
  rw [J_inner] at h
  have h1 : ∀ U, (f * star f) U = ((‖f U‖ ^ 2 : ℝ) : ℂ) := fun U => by
    change f U * (starRingEnd ℂ) (f U) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1] at h
  rw [integral_complex_ofReal] at h
  rw [← Complex.ofReal_inj, h]
  push_cast
  rfl

lemma Eoff (b : β) (f : C(ι → X, ℂ)) : Dep (B b)ᶜ (E m B u hu b f) := avg_dep_off m (B b) (u b) (hu b) f

/-- One pass through a list of boxes. -/
abbrev rn (l : List β) (f : C(ι → X, ℂ)) : C(ι → X, ℂ) := run (V := C(ι → X, ℂ)) (fun b f => E m B u hu b f) l f

include ht hμ in
lemma adj (b : β) (f g : C(ι → X, ℂ)) : ∫ U, (E m B u hu b f * g) U ∂μ = ∫ U, (f * E m B u hu b g) U ∂μ := by
  rw [hμ b, hμ b]
  exact avg_symm m (B b) (u b) (hu b) (ht b) f g

include ht hμ in
lemma symm (b : β) (f g : C(ι → X, ℂ)) : ⟪J μ (E m B u hu b f), J μ g⟫_ℂ = ⟪J μ f, J μ (E m B u hu b g)⟫_ℂ := by
  rw [J_inner, J_inner, ← avg_star]
  exact (adj m B u t hu ht μ hμ b g (star f)).symm

include ht hμ in
lemma mean_E (b : β) (f : C(ι → X, ℂ)) : ∫ U, E m B u hu b f U ∂μ = ∫ U, f U ∂μ := by
  have := adj m B u t hu ht μ hμ b f 1
  rw [avg_one, mul_one, mul_one] at this
  exact this

include huD in
lemma keep {a b : β} (h : ¬ R B D a b) {f : C(ι → X, ℂ)} (hf : Dep (B b)ᶜ f) : Dep (B b)ᶜ (E m B u hu a f) := by
  refine (avg_dep m (B a) (u a) (hu a) hf (huD a)).mono fun e he => ?_
  rcases he.1 with h1 | h1
  · exact h1
  · exact fun h2 => h (Or.inl ⟨e, h1, h2⟩)

include huD ht hμ in
/-- Averages over boxes that do not feel each other commute. -/
lemma comm (a b : β) (hab : ¬ R B D a b) (f : C(ι → X, ℂ)) :
    J μ (E m B u hu a (E m B u hu b f)) = J μ (E m B u hu b (E m B u hu a f)) := by
  have hba : ¬ R B D b a := fun h => hab h.symm
  have sub : ∀ (S : Set ι) (p q : C(ι → X, ℂ)), Dep S p → Dep S q → Dep S (p - q : C(ι → X, ℂ)) := fun S p q hp hq U V h => by
    rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, hp U V h, hq U V h]
  set h := E m B u hu a (E m B u hu b f) - E m B u hu b (E m B u hu a f) with hh
  have ha : E m B u hu a h = h := avg_off _ _ _ _ (sub _ _ _ (Eoff m B u hu a _) (keep m B D u hu huD hba (Eoff m B u hu a _)))
  have hb : E m B u hu b h = h := avg_off _ _ _ _ (sub _ _ _ (keep m B D u hu huD hab (Eoff m B u hu b _)) (Eoff m B u hu b _))
  have s := symm m B u t hu ht μ hμ
  have h0 : ⟪J μ h, J μ h⟫_ℂ = 0 := by
    have w : ∀ p q z : C(ι → X, ℂ), ⟪J μ (p - q), J μ z⟫_ℂ = ⟪J μ p, J μ z⟫_ℂ - ⟪J μ q, J μ z⟫_ℂ := fun p q z => by
      rw [map_sub, inner_sub_left]
    refine (w _ _ h).trans ?_
    rw [s, s, s, s, ha, hb, ha, sub_self]
  rw [← sub_eq_zero, ← map_sub]
  exact inner_self_eq_zero.1 h0

variable (τ : ι → ℕ) (q : ℕ) (hq : ∀ b h, (∃ e ∈ B b, τ e ≤ h) → ∀ e ∈ D b, τ e ≤ h + q)

include hBD huD ht hμ hq in
/-- A group of boxes that do not feel each other moves the support by one step. -/
lemma cone_group (l : List β) (hl : l.Pairwise fun a b => ¬ R B D a b) {h : ℕ} {f A : C(ι → X, ℂ)} {SA : Set ι}
    (hf : Dep {e | τ e ≤ h} f) (hA : Dep SA A) (hSA : ∀ e ∈ SA, h + q < τ e) :
    Dep {e | τ e ≤ h + q} (rn m B u hu l f) ∧ ∫ U, (A * rn m B u hu l f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  have key : ∃ S : Set ι, Dep S (rn m B u hu l f) ∧ (∀ e ∈ S, τ e ≤ h + q) ∧
      (∀ b', (∀ b ∈ l, ¬ R B D b' b) → (∀ e ∈ B b', ¬ τ e ≤ h) → ∀ e ∈ B b', e ∉ S) ∧
      ∫ U, (A * rn m B u hu l f) U ∂μ = ∫ U, (A * f) U ∂μ := by
    induction l with
    | nil => exact ⟨_, hf, fun e he => le_trans he (Nat.le_add_right _ _), fun b' _ h2 e he => h2 e he, rfl⟩
    | cons a l ih =>
      obtain ⟨hla, hl'⟩ := List.pairwise_cons.1 hl
      obtain ⟨S, s1, s2, s3, s4⟩ := ih hl'
      by_cases hm : ∃ e ∈ B a, τ e ≤ h
      · have h5 := hq a h hm
        refine ⟨S ∪ D a, (avg_dep m (B a) (u a) (hu a) s1 (huD a)).mono fun e he => he.1, ?_, ?_, ?_⟩
        · rintro e (he | he)
          exacts [s2 e he, h5 e he]
        · rintro b' h1 h2 e he (h3 | h3)
          · exact s3 b' (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2 e he h3
          · exact h1 a List.mem_cons_self (Or.inr ⟨e, h3, he⟩)
        · refine Eq.trans ?_ s4
          have hA' : E m B u hu a A = A := avg_off _ _ _ _ (hA.mono fun e he hb => absurd (h5 e (hBD a hb)) (not_le.2 (hSA e he)))
          have := adj m B u t hu ht μ hμ a A (rn m B u hu l f)
          rw [hA'] at this
          exact this.symm
      · have h6 : E m B u hu a (rn m B u hu l f) = rn m B u hu l f :=
          avg_off _ _ _ _ (s1.mono fun e he hb => s3 a hla (fun e he h => hm ⟨e, he, h⟩) e hb he)
        refine ⟨S, ?_, s2, fun b' h1 h2 => s3 b' (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2, ?_⟩
        · change Dep S (E m B u hu a (rn m B u hu l f)); rw [h6]; exact s1
        · change ∫ U, (A * E m B u hu a (rn m B u hu l f)) U ∂μ = _; rw [h6]; exact s4
  obtain ⟨S, s1, s2, _, s4⟩ := key
  exact ⟨s1.mono s2, s4⟩

include hBD huD ht hμ hq in
lemma cone_pass (L : List (List β)) (hL : ∀ l ∈ L, l.Pairwise fun a b => ¬ R B D a b) {h : ℕ} {f A : C(ι → X, ℂ)} {SA : Set ι}
    (hf : Dep {e | τ e ≤ h} f) (hA : Dep SA A) (hSA : ∀ e ∈ SA, h + L.length * q < τ e) :
    Dep {e | τ e ≤ h + L.length * q} (rn m B u hu L.flatten f) ∧
      ∫ U, (A * rn m B u hu L.flatten f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  induction L with
  | nil => exact ⟨hf.mono fun e he => le_trans he (Nat.le_add_right _ _), rfl⟩
  | cons l L ih =>
    have e1 : h + (l :: L).length * q = h + L.length * q + q := by rw [List.length_cons]; ring
    rw [e1] at hSA ⊢
    obtain ⟨a1, a2⟩ := ih (fun l hl => hL l (List.mem_cons_of_mem _ hl)) fun e he => (Nat.le_add_right _ _).trans_lt (hSA e he)
    rw [List.flatten_cons, show rn m B u hu (l ++ L.flatten) f = rn m B u hu l (rn m B u hu L.flatten f) from run_append _ _ _ _]
    obtain ⟨b1, b2⟩ := cone_group m B D hBD u t hu huD ht μ hμ τ q hq l (hL l List.mem_cons_self) a1 hA hSA
    exact ⟨b1, b2.trans a2⟩

include hBD huD ht hμ hq in
lemma cone (L : List (List β)) (hL : ∀ l ∈ L, l.Pairwise fun a b => ¬ R B D a b) (k : ℕ) {h : ℕ} {f A : C(ι → X, ℂ)} {SA : Set ι}
    (hf : Dep {e | τ e ≤ h} f) (hA : Dep SA A) (hSA : ∀ e ∈ SA, h + k * (L.length * q) < τ e) :
    Dep {e | τ e ≤ h + k * (L.length * q)} ((rn m B u hu L.flatten)^[k] f) ∧
      ∫ U, (A * (rn m B u hu L.flatten)^[k] f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  induction k with
  | zero => exact ⟨hf.mono fun e he => le_trans he (Nat.le_add_right _ _), rfl⟩
  | succ k ih =>
    have e1 : h + (k + 1) * (L.length * q) = h + k * (L.length * q) + L.length * q := by ring
    rw [e1] at hSA ⊢
    obtain ⟨a1, a2⟩ := ih fun e he => (Nat.le_add_right _ _).trans_lt (hSA e he)
    rw [Function.iterate_succ_apply']
    obtain ⟨b1, b2⟩ := cone_pass m B D hBD u t hu huD ht μ hμ τ q hq L hL a1 hA hSA
    exact ⟨b1, b2.trans a2⟩

lemma run_sub (l : List β) (f g : C(ι → X, ℂ)) :
    rn m B u hu l (f - g) = rn m B u hu l f - rn m B u hu l g := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [rn, run] at ih ⊢; rw [ih, map_sub]

lemma run_const (l : List β) (c : ℂ) : rn m B u hu l (ContinuousMap.const (ι → X) c) = ContinuousMap.const (ι → X) c := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [rn, run] at ih ⊢; rw [ih]; exact avg_off _ _ _ _ fun _ _ _ => rfl

include ht hμ in
lemma run_mean (l : List β) (f : C(ι → X, ℂ)) : ∫ U, rn m B u hu l f U ∂μ = ∫ U, f U ∂μ := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [rn, run] at ih ⊢; rw [mean_E m B u t hu ht μ hμ, ih]

open Classical in
include hBD hu huD ht hμ hq in
/-- **Decay from an inequality about boxes.** -/
theorem decay {G : ℕ} (hG : ∀ b, (Finset.univ.filter fun a => R B D a b).card ≤ G) {C : ℝ} (hC : 0 ≤ C)
    {h k : ℕ} (hP : ∀ (F : C(ι → X, ℂ)) (F' : β → C(ι → X, ℂ)), Dep {e | τ e ≤ h + k * ((G + 1) * q)} F → (∀ b, Dep (B b)ᶜ (F' b)) →
      ∫ U, ‖F U - ∫ V, F V ∂μ‖ ^ 2 ∂μ ≤ C * ∑ b, ∫ U, ‖F U - F' b U‖ ^ 2 ∂μ)
    {M : ℝ} (hM : 0 ≤ M) {A A' : C(ι → X, ℂ)} {b0 b1 : β}
    (h0 : ∀ F : C(ι → X, ℂ), Dep (B b0)ᶜ F → ‖∫ U, (A * F) U ∂μ‖ ^ 2 ≤ M * ∫ U, ‖F U‖ ^ 2 ∂μ)
    (h1 : ∀ F : C(ι → X, ℂ), Dep (B b1)ᶜ F → ‖∫ U, (A' * F) U ∂μ‖ ^ 2 ≤ M * ∫ U, ‖F U‖ ^ 2 ∂μ)
    {SA : Set ι} (hA : Dep SA A) (hA' : Dep {e | τ e ≤ h} A') (hb1 : ∀ e ∈ D b1, τ e ≤ h)
    (hs : ∀ e ∈ SA ∪ B b0, h + k * ((G + 1) * q) < τ e) :
    ‖∫ U, (A * A') U ∂μ - (∫ U, A U ∂μ) * ∫ U, A' U ∂μ‖ ^ 2 ≤ M ^ 2 * (C * G ^ 2 / (1 + C * G ^ 2)) ^ k := by
  obtain ⟨L, l1, l2, l3, l4⟩ := groups (R B D) (fun a b h => R_symm B D a b h) hG
  set T := rn m B u hu L.flatten with hT
  set f := E m B u hu b1 A' with hf
  set c := ∫ U, A' U ∂μ with hc
  have f1 : Dep {e | τ e ≤ h} f := (avg_dep m (B b1) (u b1) (hu b1) hA' (huD b1)).mono fun e he => he.1.elim id (hb1 e)
  have cA := cone m B D hBD u t hu huD ht μ hμ τ q hq L l2 k f1 hA (by rw [l1]; exact fun e he => hs e (Or.inl he))
  rw [l1, ← hT] at cA
  have off : Dep (B b0)ᶜ (T^[k] f) := cA.1.mono fun e he hb => absurd he (not_le.2 (hs e (Or.inr hb)))
  have pair : ∫ U, (A * T^[k] f) U ∂μ = ∫ U, (A * A') U ∂μ := by
    rw [cA.2]
    have hA1 : E m B u hu b1 A = A := avg_off _ _ _ _ (hA.mono fun e he hb =>
      absurd (hb1 e (hBD b1 hb)) (not_le.2 ((Nat.le_add_right _ _).trans_lt (hs e (Or.inl he)))))
    have := adj m B u t hu ht μ hμ b1 A A'
    rw [hA1] at this
    exact this.symm
  have it : ∀ k, T^[k] (f - ContinuousMap.const (ι → X) c) = T^[k] f - ContinuousMap.const (ι → X) c := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hT, run_sub, run_const, Function.iterate_succ_apply']
  have mean : ∀ k, ∫ U, (T^[k] (f - ContinuousMap.const (ι → X) c)) U ∂μ = 0 := fun k => by
    induction k with
    | zero =>
      change ∫ U, (f U - c) ∂μ = 0
      rw [integral_sub (int_cont μ f.continuous) (integrable_const c), mean_E m B u t hu ht μ hμ, integral_const]
      simp [hc]
    | succ k ih => rw [Function.iterate_succ_apply', hT, run_mean m B u t hu ht μ hμ, ← hT, ih]
  have sup : ∀ j, j ≤ k → Dep {e | τ e ≤ h + k * ((G + 1) * q)} (T^[j] (f - ContinuousMap.const (ι → X) c)) := fun j hj => by
    have a1 := (cone m B D hBD u t hu huD ht μ hμ τ q hq L l2 j f1 (A := 1) (SA := ∅) (fun _ _ _ => rfl) (fun e he => absurd he (notMem_empty e))).1
    rw [l1, ← hT] at a1
    have a2 := a1.mono (S' := {e | τ e ≤ h + k * ((G + 1) * q)}) fun e he => le_trans he (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
    rw [it j]
    exact fun U V h => by rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, a2 U V h]; rfl
  have one : ∀ ψ : C(ι → X, ℂ), Dep {e | τ e ≤ h + k * ((G + 1) * q)} (T ψ) → ∫ U, T ψ U ∂μ = 0 → ‖J μ (T ψ)‖ ^ 2 ≤ C * G ^ 2 / (1 + C * G ^ 2) * ‖J μ ψ‖ ^ 2 := fun ψ hd hψ => by
    have a1 := hP (T ψ) (fun b => E m B u hu b (T ψ)) hd fun b => Eoff m B u hu b _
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
      have hd := sup (j + 1) hj
      rw [Function.iterate_succ_apply'] at this hd ⊢
      refine (one _ hd this).trans ?_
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
    refine b1'.trans ?_
    have b2 := h1 (star f) (fun U V h => congrArg star (avg_dep_off m (B b1) (u b1) (hu b1) A' U V h))
    have b3 : ∫ U, (A' * star f) U ∂μ = ((‖J μ f‖ ^ 2 : ℝ) : ℂ) := by
      have e1 := adj m B u t hu ht μ hμ b1 A' (star f)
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
  have fin := h0 (T^[k] (f - ContinuousMap.const (ι → X) c)) (by
    rw [it k]
    exact fun U V h => by rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, off U V h]; rfl)
  rw [← J_norm] at fin
  have e5 : ∫ U, (A * T^[k] (f - ContinuousMap.const (ι → X) c)) U ∂μ = ∫ U, (A * A') U ∂μ - (∫ U, A U ∂μ) * c := by
    rw [it k, mul_sub, ← pair]
    change ∫ U, ((A * T^[k] f) U - A U * c) ∂μ = _
    rw [integral_sub (int_cont μ (A * T^[k] f).continuous) ((int_cont μ A.continuous).mul_const c), integral_mul_const]
  rw [e5] at fin
  refine fin.trans ?_
  rw [sq M, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((all k le_rfl).trans (mul_le_mul_of_nonneg_left start (by positivity))).trans_eq (mul_comm _ _)) hM

end YMGap.BoxDecay

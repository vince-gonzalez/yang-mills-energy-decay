import YMGap.BoxDecay

/-! # Gentle averages

`BoxDecay` replaces a function by its average over each box in turn. Here only a part `η` of the average is mixed in. With `G` boxes that feel a given box, one pass
then loses a factor of order `G` and not `G ^ 2`. -/

open MeasureTheory Set Filter Function YMGap.BoxProj YMGap.BoxAvg YMGap.BoxDecay
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Damp

section Bound
variable {β V H : Type*} [Fintype β] [DecidableEq β] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (J : V →ₗ[ℂ] H) (E : β → V →ₗ[ℂ] V) (η : ℝ)

/-- A part `η` of the average. -/
def F (b : β) : V →ₗ[ℂ] V := LinearMap.id - (η : ℂ) • (LinearMap.id - E b)

lemma F_eq (b : β) (f : V) : F E η b f = f - (η : ℂ) • (f - E b f) := rfl

lemma F_fix {b : β} {f : V} (h : E b f = f) : F E η b f = f := by rw [F_eq, h, sub_self, smul_zero, sub_zero]

/-- What each map of a list could take away. -/
def res : List β → V → β → ℝ
  | [], _, _ => 0
  | b :: l, f, j => if j = b then ‖J (run (fun b => F E η b) l f - E b (run (fun b => F E η b) l f))‖ else res l f j

lemma res_nonneg (l : List β) (f : V) (j : β) : 0 ≤ res J E η l f j := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => unfold res; split_ifs; exacts [norm_nonneg _, ih]

lemma res_off (l : List β) (f : V) (j : β) (h : j ∉ l) : res J E η l f j = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold res
    rw [if_neg (show ¬ j = b from fun e => h (by rw [e]; exact List.mem_cons_self)), ih fun e => h (List.mem_cons_of_mem _ e)]

lemma res_cons (a : β) (l : List β) (ha : a ∉ l) (f : V) (j : β) : res J E η (a :: l) f j = res J E η l f j +
    if j = a then ‖J (run (fun b => F E η b) l f - E a (run (fun b => F E η b) l f))‖ else 0 := by
  by_cases h : j = a
  · subst h; rw [res_off J E η l f j ha]; simp [res]
  · simp [res, h]

variable (hs : ∀ b f g, ⟪J (E b f), J g⟫_ℂ = ⟪J f, J (E b g)⟫_ℂ) (hi : ∀ b f, E b (E b f) = E b f)
include hs hi

lemma drop (b : β) (f : V) : ‖J f‖ ^ 2 = ‖J (F E η b f)‖ ^ 2 + (2 * η - η ^ 2) * ‖J (f - E b f)‖ ^ 2 := by
  have h1 := pyth J E hs hi b f
  have h2 := pyth J E hs hi b (F E η b f)
  have e1 : E b (F E η b f) = E b f := by rw [F_eq, map_sub, map_smul, map_sub, hi, sub_self, smul_zero, sub_zero]
  have e2 : F E η b f - E b f = ((1 - η : ℝ) : ℂ) • (f - E b f) := by
    rw [F_eq]; push_cast; rw [sub_smul, one_smul]; abel
  rw [e1, e2, map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  rw [h1, h2]; ring

lemma contr (h0 : 0 ≤ η) (h1 : η ≤ 1) (b : β) (f : V) : ‖J (F E η b f)‖ ≤ ‖J f‖ := by
  have := drop J E η hs hi b f
  have h2 : 0 ≤ (2 * η - η ^ 2) * ‖J (f - E b f)‖ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

lemma res_sum (l : List β) (hl : l.Nodup) (f : V) :
    (2 * η - η ^ 2) * ∑ j, res J E η l f j ^ 2 = ‖J f‖ ^ 2 - ‖J (run (fun b => F E η b) l f)‖ ^ 2 := by
  induction l with
  | nil => simp [res, run]
  | cons b l ih =>
    have hb := (List.nodup_cons.1 hl).1
    have h1 : ∀ j, res J E η (b :: l) f j ^ 2 = res J E η l f j ^ 2 +
        if j = b then ‖J (run (fun b => F E η b) l f - E b (run (fun b => F E η b) l f))‖ ^ 2 else 0 := fun j => by
      by_cases h : j = b
      · subst h; rw [res_off J E η l f j hb]; simp [res]
      · simp [res, h]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, mul_add, ih (List.nodup_cons.1 hl).2, Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ _)]
    have := drop J E η hs hi b (run (fun b => F E η b) l f)
    simp only [run]
    linarith

variable (R : β → β → Prop) [DecidableRel R] (hc : ∀ a b, ¬ R a b → ∀ f, J (E a (E b f)) = J (E b (E a f)))
include hc

lemma far (h0 : 0 ≤ η) (h1 : η ≤ 1) (l : List β) (hl : l.Nodup) (f : V) (b : β) (hb : b ∈ l) :
    ‖J (run (fun b => F E η b) l f - E b (run (fun b => F E η b) l f))‖ ≤
      res J E η l f b + η * ∑ j ∈ Finset.univ.filter (fun j => R j b), res J E η l f j := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    set ψ := run (fun b => F E η b) l f with hψ
    have hr : run (fun b => F E η b) (a :: l) f = F E η a ψ := rfl
    have rc := res_cons J E η a l ha f
    rw [← hψ] at rc
    have s0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => R j b), res J E η (a :: l) f j := Finset.sum_nonneg fun j _ => res_nonneg J E η _ f j
    rw [hr]
    by_cases hab : b = a
    · subst hab
      have e : F E η b ψ - E b (F E η b ψ) = ((1 - η : ℝ) : ℂ) • (ψ - E b ψ) := by
        rw [F_eq, map_sub, map_smul, map_sub, hi, sub_self, smul_zero, sub_zero]; push_cast; rw [sub_smul, one_smul]; abel
      rw [e, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), rc, res_off J E η l f b ha, if_pos rfl, zero_add]
      have := norm_nonneg (J (ψ - E b ψ))
      nlinarith [mul_nonneg h0 s0]
    have hb' : b ∈ l := (List.mem_cons.1 hb).resolve_left hab
    have i0 := ih hl' hb'
    have rb : res J E η (a :: l) f b = res J E η l f b := by rw [rc, if_neg hab, add_zero]
    rw [rb]
    by_cases hR : R a b
    · have h2 : ∑ j ∈ Finset.univ.filter (fun j => R j b), res J E η (a :: l) f j =
          (∑ j ∈ Finset.univ.filter (fun j => R j b), res J E η l f j) + ‖J (ψ - E a ψ)‖ := by
        simp_rw [rc]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ a, if_pos (by simp [hR])]
      rw [h2, mul_add, ← add_assoc]
      have e : F E η a ψ - E b (F E η a ψ) = (ψ - E b ψ) - (η : ℂ) • ((ψ - E a ψ) - E b (ψ - E a ψ)) := by
        simp only [F_eq, map_sub, map_smul, smul_sub]; abel
      rw [e, map_sub, map_smul]
      refine (norm_sub_le _ _).trans (add_le_add i0 ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (contr' J E hs hi b _) h0
    · have e : J (F E η a ψ - E b (F E η a ψ)) = J (F E η a (ψ - E b ψ)) := by
        rw [F_eq, F_eq]
        simp only [map_sub, map_smul]
        rw [hc a b hR]
        simp only [smul_sub]; abel
      rw [e]
      refine (contr J E η hs hi h0 h1 a _).trans (i0.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) h0) _))
      rw [rc]; split_ifs
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · rw [add_zero]

/-- **One gentle pass**: what is still uneven is bounded by what was lost. -/
theorem lost (h0 : 0 ≤ η) (h1 : η ≤ 1) (hR : ∀ a b, R a b → R b a) {G : ℕ} (hG : ∀ b, (Finset.univ.filter fun a => R a b).card ≤ G)
    (l : List β) (hl : l.Nodup) (hm : ∀ b, b ∈ l) (f : V) :
    (2 * η - η ^ 2) * ∑ b, ‖J (run (fun b => F E η b) l f - E b (run (fun b => F E η b) l f))‖ ^ 2 ≤
      (1 + η * G) ^ 2 * (‖J f‖ ^ 2 - ‖J (run (fun b => F E η b) l f)‖ ^ 2) := by
  set r := res J E η l f with hr
  have r0 : ∀ j, 0 ≤ r j := res_nonneg J E η l f
  have h2 : ∀ b, ‖J (run (fun b => F E η b) l f - E b (run (fun b => F E η b) l f))‖ ^ 2 ≤
      (1 + η * G) * (r b ^ 2 + η * ∑ j ∈ Finset.univ.filter (fun j => R j b), r j ^ 2) := fun b => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (far J E η hs hi R hc h0 h1 l hl f b (hm b)) 2).trans ?_
    set N := Finset.univ.filter (fun j => R j b)
    have c : (N.card : ℝ) ≤ G := by exact_mod_cast hG b
    have q0 : 0 ≤ ∑ j ∈ N, r j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have q1 : (∑ j ∈ N, r j) ^ 2 ≤ G * ∑ j ∈ N, r j ^ 2 := sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right c q0)
    have q2 : 2 * r b * ∑ j ∈ N, r j ≤ G * r b ^ 2 + ∑ j ∈ N, r j ^ 2 := by
      have : 2 * r b * ∑ j ∈ N, r j ≤ ∑ j ∈ N, (r b ^ 2 + r j ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (r b - r j)]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
      exact this.trans (add_le_add_left (mul_le_mul_of_nonneg_right c (sq_nonneg _)) _)
    nlinarith [mul_le_mul_of_nonneg_left q1 (sq_nonneg η), mul_le_mul_of_nonneg_left q2 h0]
  have h3 : ∑ b, ∑ j ∈ Finset.univ.filter (fun j => R j b), r j ^ 2 ≤ G * ∑ j, r j ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : (Finset.univ.filter fun b => R j b) = Finset.univ.filter fun b => R b j := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hR _ _, hR _ _⟩
    rw [this]
    exact_mod_cast hG j
  have p : 0 ≤ 1 + η * G := by positivity
  have h4 : ∑ b, ‖J (run (fun b => F E η b) l f - E b (run (fun b => F E η b) l f))‖ ^ 2 ≤ (1 + η * G) ^ 2 * ∑ j, r j ^ 2 := by
    refine (Finset.sum_le_sum fun b _ => h2 b).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ p
    nlinarith [mul_le_mul_of_nonneg_left h3 h0]
  refine (mul_le_mul_of_nonneg_left h4 (by nlinarith)).trans_eq ?_
  rw [← res_sum J E η hs hi l hl f]; ring

end Bound

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]
  {β : Type*} [Fintype β] [DecidableEq β] (B D : β → Set ι) (hBD : ∀ b, B b ⊆ D b)
  (u t : β → C(ι → X, ℝ)) (hu : ∀ b U, 0 < u b U) (huD : ∀ b, Dep (D b) (u b)) (ht : ∀ b, Dep (B b)ᶜ (t b))
  (μ : Measure (ι → X)) [IsProbabilityMeasure μ]
  (hμ : ∀ (b : β) (F : C(ι → X, ℂ)), ∫ U, F U ∂μ = ∫ U, F U * ((u b U * t b U : ℝ) : ℂ) ∂(Measure.pi fun _ : ι => m)) (η : ℝ)

/-- The gentle average over a box. -/
abbrev Fb (b : β) : C(ι → X, ℂ) →ₗ[ℂ] C(ι → X, ℂ) := F (fun b => E m B u hu b) η b
/-- One gentle pass through a list of boxes. -/
abbrev rn (l : List β) (f : C(ι → X, ℂ)) : C(ι → X, ℂ) := run (V := C(ι → X, ℂ)) (fun b f => Fb m B u hu η b f) l f

lemma F_dep {b : β} {S : Set ι} {f : C(ι → X, ℂ)} (hf : Dep S f) (hD : Dep (D b) (u b)) : Dep (S ∪ D b) (Fb m B u hu η b f) := fun U V h => by
  have h1 := hf U V fun e he => h e (Or.inl he)
  have h2 := avg_dep m (B b) (u b) (hu b) hf hD U V fun e he => h e he.1
  change f U - (η : ℂ) * (f U - E m B u hu b f U) = f V - (η : ℂ) * (f V - E m B u hu b f V)
  rw [h1, show E m B u hu b f U = E m B u hu b f V from h2]

include ht hμ in
/-- A gentle average is not seen by a function that the average leaves alone. -/
lemma F_pair {b : β} {A : C(ι → X, ℂ)} (hA : E m B u hu b A = A) (f : C(ι → X, ℂ)) : ∫ U, (A * Fb m B u hu η b f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  have h := adj m B u t hu ht μ hμ b A f
  rw [hA] at h
  have i : ∀ g : C(ι → X, ℂ), Integrable (fun U => (A * g) U) μ := fun g => int_cont μ (A * g).continuous
  have e : ∀ U, (A * Fb m B u hu η b f) U = (A * f) U - (η : ℂ) * ((A * f) U - (A * E m B u hu b f) U) := fun U => by
    change A U * (f U - (η : ℂ) * (f U - E m B u hu b f U)) = A U * f U - (η : ℂ) * (A U * f U - A U * E m B u hu b f U); ring
  simp_rw [e]
  have j : Integrable (fun U => (A * f) U - (A * E m B u hu b f) U) μ := (i f).sub (i _)
  rw [integral_sub (i f) (j.const_mul _), integral_const_mul, integral_sub (i f) (i _), h, sub_self, mul_zero, sub_zero]

variable (τ : ι → ℕ) (q : ℕ) (hq : ∀ b h, (∃ e ∈ B b, τ e ≤ h) → ∀ e ∈ D b, τ e ≤ h + q)

include hBD huD ht hμ hq in
lemma cone_group (l : List β) (hl : l.Pairwise fun a b => ¬ R B D a b) {h : ℕ} {f A : C(ι → X, ℂ)} {SA : Set ι}
    (hf : Dep {e | τ e ≤ h} f) (hA : Dep SA A) (hSA : ∀ e ∈ SA, h + q < τ e) :
    Dep {e | τ e ≤ h + q} (rn m B u hu η l f) ∧ ∫ U, (A * rn m B u hu η l f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  have key : ∃ S : Set ι, Dep S (rn m B u hu η l f) ∧ (∀ e ∈ S, τ e ≤ h + q) ∧
      (∀ b', (∀ b ∈ l, ¬ R B D b' b) → (∀ e ∈ B b', ¬ τ e ≤ h) → ∀ e ∈ B b', e ∉ S) ∧
      ∫ U, (A * rn m B u hu η l f) U ∂μ = ∫ U, (A * f) U ∂μ := by
    induction l with
    | nil => exact ⟨_, hf, fun e he => le_trans he (Nat.le_add_right _ _), fun b' _ h2 e he => h2 e he, rfl⟩
    | cons a l ih =>
      obtain ⟨hla, hl'⟩ := List.pairwise_cons.1 hl
      obtain ⟨S, s1, s2, s3, s4⟩ := ih hl'
      by_cases hm : ∃ e ∈ B a, τ e ≤ h
      · have h5 := hq a h hm
        refine ⟨S ∪ D a, F_dep m B D u hu η s1 (huD a), ?_, ?_, ?_⟩
        · rintro e (he | he)
          exacts [s2 e he, h5 e he]
        · rintro b' h1 h2 e he (h3 | h3)
          · exact s3 b' (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2 e he h3
          · exact h1 a List.mem_cons_self (Or.inr ⟨e, h3, he⟩)
        · have hA' : E m B u hu a A = A := avg_off _ _ _ _ (hA.mono fun e he hb => absurd (h5 e (hBD a hb)) (not_le.2 (hSA e he)))
          exact (F_pair m B u t hu ht μ hμ η hA' (rn m B u hu η l f)).trans s4
      · have h6 : Fb m B u hu η a (rn m B u hu η l f) = rn m B u hu η l f :=
          F_fix _ η (avg_off _ _ _ _ (s1.mono fun e he hb => s3 a hla (fun e he h => hm ⟨e, he, h⟩) e hb he))
        refine ⟨S, ?_, s2, fun b' h1 h2 => s3 b' (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) h2, ?_⟩
        · change Dep S (Fb m B u hu η a (rn m B u hu η l f)); rw [h6]; exact s1
        · change ∫ U, (A * Fb m B u hu η a (rn m B u hu η l f)) U ∂μ = _; rw [h6]; exact s4
  obtain ⟨S, s1, s2, _, s4⟩ := key
  exact ⟨s1.mono s2, s4⟩

include hBD huD ht hμ hq in
lemma cone_pass (L : List (List β)) (hL : ∀ l ∈ L, l.Pairwise fun a b => ¬ R B D a b) {h : ℕ} {f A : C(ι → X, ℂ)} {SA : Set ι}
    (hf : Dep {e | τ e ≤ h} f) (hA : Dep SA A) (hSA : ∀ e ∈ SA, h + L.length * q < τ e) :
    Dep {e | τ e ≤ h + L.length * q} (rn m B u hu η L.flatten f) ∧
      ∫ U, (A * rn m B u hu η L.flatten f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  induction L with
  | nil => exact ⟨hf.mono fun e he => le_trans he (Nat.le_add_right _ _), rfl⟩
  | cons l L ih =>
    have e1 : h + (l :: L).length * q = h + L.length * q + q := by rw [List.length_cons]; ring
    rw [e1] at hSA ⊢
    obtain ⟨a1, a2⟩ := ih (fun l hl => hL l (List.mem_cons_of_mem _ hl)) fun e he => (Nat.le_add_right _ _).trans_lt (hSA e he)
    rw [List.flatten_cons, show rn m B u hu η (l ++ L.flatten) f = rn m B u hu η l (rn m B u hu η L.flatten f) from run_append _ _ _ _]
    obtain ⟨b1, b2⟩ := cone_group m B D hBD u t hu huD ht μ hμ η τ q hq l (hL l List.mem_cons_self) a1 hA hSA
    exact ⟨b1, b2.trans a2⟩

include hBD huD ht hμ hq in
lemma cone (L : List (List β)) (hL : ∀ l ∈ L, l.Pairwise fun a b => ¬ R B D a b) (k : ℕ) {h : ℕ} {f A : C(ι → X, ℂ)} {SA : Set ι}
    (hf : Dep {e | τ e ≤ h} f) (hA : Dep SA A) (hSA : ∀ e ∈ SA, h + k * (L.length * q) < τ e) :
    Dep {e | τ e ≤ h + k * (L.length * q)} ((rn m B u hu η L.flatten)^[k] f) ∧
      ∫ U, (A * (rn m B u hu η L.flatten)^[k] f) U ∂μ = ∫ U, (A * f) U ∂μ := by
  induction k with
  | zero => exact ⟨hf.mono fun e he => le_trans he (Nat.le_add_right _ _), rfl⟩
  | succ k ih =>
    have e1 : h + (k + 1) * (L.length * q) = h + k * (L.length * q) + L.length * q := by ring
    rw [e1] at hSA ⊢
    obtain ⟨a1, a2⟩ := ih fun e he => (Nat.le_add_right _ _).trans_lt (hSA e he)
    rw [Function.iterate_succ_apply']
    obtain ⟨b1, b2⟩ := cone_pass m B D hBD u t hu huD ht μ hμ η τ q hq L hL a1 hA hSA
    exact ⟨b1, b2.trans a2⟩

lemma run_sub (l : List β) (f g : C(ι → X, ℂ)) : rn m B u hu η l (f - g) = rn m B u hu η l f - rn m B u hu η l g := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [rn, run] at ih ⊢; rw [ih, map_sub]

lemma run_const (l : List β) (c : ℂ) : rn m B u hu η l (ContinuousMap.const (ι → X) c) = ContinuousMap.const (ι → X) c := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [rn, run] at ih ⊢; rw [ih]; exact F_fix _ η (avg_off _ _ _ _ fun _ _ _ => rfl)

include ht hμ in
lemma run_mean (l : List β) (f : C(ι → X, ℂ)) : ∫ U, rn m B u hu η l f U ∂μ = ∫ U, f U ∂μ := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h := F_pair m B u t hu ht μ hμ η (b := b) (A := 1) (avg_one _ _ _ _) (rn m B u hu η l f)
    rw [one_mul, one_mul] at h
    exact h.trans ih

/-- The loss of one pass. -/
def cost (C η : ℝ) (G : ℕ) : ℝ := C * (1 + η * G) ^ 2 / (2 * η - η ^ 2)

open Classical in
include hBD hu huD ht hμ hq in
/-- **Decay from a variance inequality with gentle averages.** -/
theorem decay (e0 : 0 < η) (e1 : η ≤ 1) {G : ℕ} (hG : ∀ b, (Finset.univ.filter fun a => R B D a b).card ≤ G) {C : ℝ} (hC : 0 ≤ C)
    {h k : ℕ} (hP : ∀ (F : C(ι → X, ℂ)) (F' : β → C(ι → X, ℂ)), (∀ b, Dep (B b)ᶜ (F' b)) →
      ∫ U, ‖F U - ∫ V, F V ∂μ‖ ^ 2 ∂μ ≤ C * ∑ b, ∫ U, ‖F U - F' b U‖ ^ 2 ∂μ)
    {M : ℝ} (hM : 0 ≤ M) {A f : C(ι → X, ℂ)} (hfM : ‖J μ f‖ ^ 2 ≤ M) (hAM : ‖J μ A‖ ^ 2 ≤ M) (f1 : Dep {e | τ e ≤ h} f)
    {SA : Set ι} (hA : Dep SA A) (hs : ∀ e ∈ SA, h + k * ((G + 1) * q) < τ e) :
    ‖∫ U, (A * f) U ∂μ - (∫ U, A U ∂μ) * ∫ U, f U ∂μ‖ ^ 2 ≤ M ^ 2 * (cost C η G / (1 + cost C η G)) ^ k := by
  obtain ⟨L, l1, l2, l3, l4⟩ := groups (R B D) (fun a b h => R_symm B D a b h) hG
  set T := rn m B u hu η L.flatten with hT
  set c := ∫ U, f U ∂μ with hc
  have p2 : 0 < 2 * η - η ^ 2 := by nlinarith
  have c0 : 0 ≤ cost C η G := div_nonneg (mul_nonneg hC (sq_nonneg _)) p2.le
  have cA := cone m B D hBD u t hu huD ht μ hμ η τ q hq L l2 k f1 hA (by rw [l1]; exact hs)
  rw [l1, ← hT] at cA
  have it : ∀ k, T^[k] (f - ContinuousMap.const (ι → X) c) = T^[k] f - ContinuousMap.const (ι → X) c := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hT, run_sub, run_const, Function.iterate_succ_apply']
  have mean : ∀ k, ∫ U, (T^[k] (f - ContinuousMap.const (ι → X) c)) U ∂μ = 0 := fun k => by
    induction k with
    | zero =>
      change ∫ U, (f U - c) ∂μ = 0
      rw [integral_sub (int_cont μ f.continuous) (integrable_const c), integral_const]
      simp [hc]
    | succ k ih => rw [Function.iterate_succ_apply', hT, run_mean m B u t hu ht μ hμ, ← hT, ih]
  have one : ∀ ψ : C(ι → X, ℂ), ∫ U, T ψ U ∂μ = 0 → ‖J μ (T ψ)‖ ^ 2 ≤ cost C η G / (1 + cost C η G) * ‖J μ ψ‖ ^ 2 := fun ψ hψ => by
    have a1 := hP (T ψ) (fun b => E m B u hu b (T ψ)) fun b => Eoff m B u hu b _
    rw [hψ] at a1
    simp_rw [sub_zero] at a1
    have a2 : ∀ b, ∫ U, ‖T ψ U - E m B u hu b (T ψ) U‖ ^ 2 ∂μ = ‖J μ (T ψ - E m B u hu b (T ψ))‖ ^ 2 := fun b => (J_norm μ (T ψ - E m B u hu b (T ψ))).symm
    simp_rw [a2] at a1
    rw [← J_norm] at a1
    have a3 := lost (J μ) (fun b => E m B u hu b) η (symm m B u t hu ht μ hμ) (fun b f => avg_idem ..) (R B D)
      (comm m B D u t hu huD ht μ hμ) e0.le e1 (fun a b h => R_symm B D a b h) hG L.flatten l3 l4 ψ
    rw [mul_comm, ← le_div_iff₀ p2] at a3
    have a4 : ‖J μ (T ψ)‖ ^ 2 ≤ cost C η G * (‖J μ ψ‖ ^ 2 - ‖J μ (T ψ)‖ ^ 2) :=
      (a1.trans (mul_le_mul_of_nonneg_left a3 hC)).trans_eq (by unfold cost; ring)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have all : ∀ j, ‖J μ (T^[j] (f - ContinuousMap.const (ι → X) c))‖ ^ 2 ≤ (cost C η G / (1 + cost C η G)) ^ j * ‖J μ (f - ContinuousMap.const (ι → X) c)‖ ^ 2 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have := mean (j + 1)
      rw [Function.iterate_succ_apply'] at this ⊢
      refine (one _ this).trans ?_
      rw [pow_succ' (cost C η G / (1 + cost C η G)) j, mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
  have start : ‖J μ (f - ContinuousMap.const (ι → X) c)‖ ^ 2 ≤ M := by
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
  have cs : ∀ F : C(ι → X, ℂ), ‖∫ U, (A * F) U ∂μ‖ ^ 2 ≤ M * ‖J μ F‖ ^ 2 := fun F => by
    have x1 : ∫ U, (A * F) U ∂μ = ⟪J μ (star F), J μ A⟫_ℂ := by rw [J_inner, star_star]
    have x2 : ‖J μ (star F)‖ ^ 2 = ‖J μ F‖ ^ 2 := by rw [J_norm, J_norm]; simp
    rw [x1, ← x2]
    calc _ ≤ (‖J μ (star F)‖ * ‖J μ A‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖J μ A‖ ^ 2 * ‖J μ (star F)‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAM (sq_nonneg _)
  have fin := cs (T^[k] (f - ContinuousMap.const (ι → X) c))
  have e5 : ∫ U, (A * T^[k] (f - ContinuousMap.const (ι → X) c)) U ∂μ = ∫ U, (A * f) U ∂μ - (∫ U, A U ∂μ) * c := by
    rw [it k, mul_sub, ← cA.2]
    change ∫ U, ((A * T^[k] f) U - A U * c) ∂μ = _
    rw [integral_sub (int_cont μ (A * T^[k] f).continuous) ((int_cont μ A.continuous).mul_const c), integral_mul_const]
  rw [e5] at fin
  refine fin.trans ?_
  rw [sq M, mul_assoc]
  exact mul_le_mul_of_nonneg_left (((all k).trans (mul_le_mul_of_nonneg_left start (by positivity))).trans_eq (mul_comm _ _)) hM

end YMGap.Damp
end
#print axioms YMGap.Damp.decay

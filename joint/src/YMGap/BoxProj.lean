import YMGap.Definitions

open MeasureTheory Set Filter Function
open scoped Topology InnerProductSpace
noncomputable section

set_option linter.unusedSectionVars false

namespace YMGap.BoxProj

section Color
variable {β : Type*} [Fintype β] [DecidableEq β]

open Classical in
/-- A finite graph with at most `G` neighbours at each vertex has a proper colouring with `G + 1` colours. -/
lemma coloring (R : β → β → Prop) (hR : ∀ a b, R a b → R b a) {G : ℕ}
    (hG : ∀ b, (Finset.univ.filter fun a => R a b).card ≤ G) :
    ∃ c : β → Fin (G + 1), ∀ a b, a ≠ b → R a b → c a ≠ c b := by
  have key : ∀ s : Finset β, ∃ c : β → Fin (G + 1), ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → c a ≠ c b := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun a ha => by simp at ha⟩
    | insert x s hx ih =>
      obtain ⟨c, hc⟩ := ih
      have h1 : ((Finset.univ.filter fun a => R a x).image c).card < (Finset.univ : Finset (Fin (G + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (Finset.card_image_le.trans (hG x))
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
      have hk' : ∀ a, R a x → c a ≠ k := fun a ha h =>
        hk (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, h⟩)
      refine ⟨Function.update c x k, fun a ha b hb hab hr => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · rw [Function.update_self, Function.update_of_ne hab.symm]
        exact (hk' b (hR _ _ hr)).symm
      · rw [Function.update_self, Function.update_of_ne hab]
        exact hk' a hr
      · rw [Function.update_of_ne (show a ≠ x from fun h => hx (by rwa [← h])), Function.update_of_ne (show b ≠ x from fun h => hx (by rwa [← h]))]
        exact hc a ha' b hb' hab hr
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨c, fun a b => hc a (Finset.mem_univ _) b (Finset.mem_univ _)⟩

open Classical in
/-- All vertices in `G + 1` groups without neighbours inside a group. -/
lemma groups (R : β → β → Prop) (hR : ∀ a b, R a b → R b a) {G : ℕ}
    (hG : ∀ b, (Finset.univ.filter fun a => R a b).card ≤ G) :
    ∃ L : List (List β), L.length = G + 1 ∧ (∀ l ∈ L, l.Pairwise fun a b => ¬ R a b) ∧ L.flatten.Nodup ∧ ∀ b, b ∈ L.flatten := by
  obtain ⟨c, hc⟩ := coloring R hR hG
  refine ⟨(List.finRange (G + 1)).map fun k => (Finset.univ.filter fun b => c b = k).toList, by simp, ?_, ?_, fun b => ?_⟩
  · intro l hl
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
    refine (Finset.nodup_toList _).imp_of_mem fun {a b} ha hb hab hr => ?_
    rw [Finset.mem_toList, Finset.mem_filter] at ha hb
    exact hc a b hab hr (ha.2.trans hb.2.symm)
  · rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
      exact Finset.nodup_toList _
    · rw [List.pairwise_map]
      refine (List.nodup_finRange _).imp fun {i j} hij => ?_
      intro b hb hb'
      rw [Finset.mem_toList, Finset.mem_filter] at hb hb'
      exact hij (hb.2.symm.trans hb'.2)
  · refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨c b, List.mem_finRange _, rfl⟩, ?_⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩

end Color

section Run
variable {β V : Type*}

/-- Apply the maps of a list, the last one first. -/
def run (E : β → V → V) : List β → V → V
  | [], f => f
  | b :: l, f => E b (run E l f)

lemma run_append (E : β → V → V) (l l' : List β) (f : V) : run E (l ++ l') f = run E l (run E l' f) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.cons_append, run, ih]

end Run

section Bound
variable {β V H : Type*} [Fintype β] [DecidableEq β] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (J : V →ₗ[ℂ] H) (E : β → V →ₗ[ℂ] V)

/-- What each map of a list takes away. -/
def res : List β → V → β → ℝ
  | [], _, _ => 0
  | b :: l, f, j => if j = b then ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ else res l f j

lemma res_nonneg (l : List β) (f : V) (j : β) : 0 ≤ res J E l f j := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => unfold res; split_ifs; exacts [norm_nonneg _, ih]

lemma res_off (l : List β) (f : V) (j : β) (h : j ∉ l) : res J E l f j = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold res
    rw [if_neg (show ¬ j = b from fun e => h (by rw [e]; exact List.mem_cons_self)), ih fun e => h (List.mem_cons_of_mem _ e)]

variable (hs : ∀ b f g, ⟪J (E b f), J g⟫_ℂ = ⟪J f, J (E b g)⟫_ℂ) (hi : ∀ b f, E b (E b f) = E b f)
include hs hi

lemma pyth (b : β) (f : V) : ‖J f‖ ^ 2 = ‖J (E b f)‖ ^ 2 + ‖J (f - E b f)‖ ^ 2 := by
  have h : ⟪J (E b f), J (f - E b f)⟫_ℂ = 0 := by rw [hs, map_sub, hi, sub_self, map_zero, inner_zero_right]
  have := norm_add_sq (𝕜 := ℂ) (J (E b f)) (J (f - E b f))
  rw [h, ← map_add, add_sub_cancel] at this
  simpa using this

lemma contr (b : β) (f : V) : ‖J (E b f)‖ ≤ ‖J f‖ := by
  have := pyth J E hs hi b f
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖J (f - E b f)‖]) (norm_nonneg _)

lemma contr' (b : β) (f : V) : ‖J (f - E b f)‖ ≤ ‖J f‖ := by
  have := pyth J E hs hi b f
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖J (E b f)‖]) (norm_nonneg _)

lemma res_sum (l : List β) (hl : l.Nodup) (f : V) :
    ∑ j, res J E l f j ^ 2 = ‖J f‖ ^ 2 - ‖J (run (fun b => E b) l f)‖ ^ 2 := by
  induction l with
  | nil => simp [res, run]
  | cons b l ih =>
    have hb := (List.nodup_cons.1 hl).1
    have h1 : ∀ j, res J E (b :: l) f j ^ 2 = res J E l f j ^ 2 +
        if j = b then ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ ^ 2 else 0 := fun j => by
      by_cases h : j = b
      · subst h; rw [res_off J E l f j hb]; simp [res]
      · simp [res, h]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ih (List.nodup_cons.1 hl).2, Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ _)]
    have := pyth J E hs hi b (run (fun b => E b) l f)
    simp only [run]
    linarith

variable (R : β → β → Prop) [DecidableRel R] (hc : ∀ a b, ¬ R a b → ∀ f, J (E a (E b f)) = J (E b (E a f)))
include hc

lemma far (l : List β) (hl : l.Nodup) (f : V) (b : β) (hb : b ∈ l) :
    ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ ≤ ∑ j ∈ Finset.univ.filter (fun j => R j b), res J E l f j := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    set ψ := run (fun b => E b) l f with hψ
    have hr : run (fun b => E b) (a :: l) f = E a ψ := rfl
    rw [hr]
    by_cases hab : b = a
    · subst hab
      rw [hi, sub_self, map_zero, norm_zero]
      exact Finset.sum_nonneg fun j _ => res_nonneg J E _ f j
    have hb' : b ∈ l := (List.mem_cons.1 hb).resolve_left hab
    have h0 := ih hl' hb'
    have hmono : ∀ j, res J E l f j ≤ res J E (a :: l) f j := fun j => by
      by_cases h : j = a
      · subst h; rw [res_off J E l f j ha]; exact res_nonneg J E _ f j
      · simp [res, h]
    by_cases hR : R a b
    · have h1 : ∑ j ∈ Finset.univ.filter (fun j => R j b), res J E (a :: l) f j =
          (∑ j ∈ Finset.univ.filter (fun j => R j b), res J E l f j) + ‖J (ψ - E a ψ)‖ := by
        have h2 : ∀ j, res J E (a :: l) f j = res J E l f j + if j = a then ‖J (ψ - E a ψ)‖ else 0 := fun j => by
          by_cases h : j = a
          · subst h; rw [res_off J E l f j ha]; simp [res, hψ]
          · simp [res, h]
        simp_rw [h2]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ a, if_pos (by simp [hR])]
      rw [h1]
      have e : E a ψ - E b (E a ψ) = (ψ - E b ψ) - ((ψ - E a ψ) - E b (ψ - E a ψ)) := by rw [map_sub]; abel
      rw [e, map_sub]
      exact (norm_sub_le _ _).trans (add_le_add h0 (contr' J E hs hi b _))
    · have e : J (E a ψ - E b (E a ψ)) = J (E a (ψ - E b ψ)) := by
        rw [map_sub J, map_sub (E a), map_sub J, hc a b hR]
      rw [e]
      exact (contr J E hs hi a _).trans (h0.trans (Finset.sum_le_sum fun j _ => hmono j))

/-- **One pass through all boxes**: what is still uneven is bounded by what was lost. -/
theorem lost (hR : ∀ a b, R a b → R b a) {G : ℕ} (hG : ∀ b, (Finset.univ.filter fun a => R a b).card ≤ G)
    (l : List β) (hl : l.Nodup) (hm : ∀ b, b ∈ l) (f : V) :
    ∑ b, ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ ^ 2 ≤
      (G : ℝ) ^ 2 * (‖J f‖ ^ 2 - ‖J (run (fun b => E b) l f)‖ ^ 2) := by
  have h1 : ∀ b, ‖J (run (fun b => E b) l f - E b (run (fun b => E b) l f))‖ ^ 2 ≤
      G * ∑ j ∈ Finset.univ.filter (fun j => R j b), res J E l f j ^ 2 := fun b => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (far J E hs hi R hc l hl f b (hm b)) 2).trans ?_
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (Finset.sum_le_sum fun b _ => h1 b).trans ?_
  rw [← Finset.mul_sum]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, ← res_sum J E hs hi l hl f, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have : (Finset.univ.filter fun b => R j b) = Finset.univ.filter fun b => R b j := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hR _ _, hR _ _⟩
  rw [this]
  exact_mod_cast hG j

end Bound
end YMGap.BoxProj

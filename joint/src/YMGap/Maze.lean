import Mathlib

/-! # A gap does not give the row inequality

A random walk on `F ^ s`, `F` the field with `p` elements: choose `i` and `a` in `F` and add `a (1, i, i ^ 2, ...)`. For large `p` the gap is as close to 1 as one likes. But any `s`
of the directions are independent. So two walks that differ only in a short window have used the same steps: what a closed walk has added up along one
direction cannot be changed in a window. The variance inequality for windows fails for this function with every constant. -/

set_option autoImplicit false
open Finset
open scoped Fin.NatCast Fin.CommRing
noncomputable section
namespace YMGap.Maze

variable {p : ℕ} [Fact p.Prime] {s : ℕ}

/-- The direction of `i`. -/
def dir (s : ℕ) (i : ZMod p) : Fin s → ZMod p := fun j => i ^ (j : ℕ)
/-- Where a list of steps leads, `c i` in direction `i`. -/
def go (s : ℕ) (c : ZMod p → ZMod p) : Fin s → ZMod p := ∑ i, c i • dir s i

lemma go_add (c c' : ZMod p → ZMod p) : go s (c + c') = go s c + go s c' := by simp [go, add_smul, sum_add_distrib]
lemma go_sub (c c' : ZMod p → ZMod p) : go s (c - c') = go s c - go s c' := by simp [go, sub_smul, sum_sub_distrib]
lemma go_sum {α : Type*} (A : Finset α) (c : α → ZMod p → ZMod p) : go s (∑ a ∈ A, c a) = ∑ a ∈ A, go s (c a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [go]
  | insert a A h ih => rw [sum_insert h, sum_insert h, go_add, ih]
lemma go_single (i a : ZMod p) : go s (Pi.single i a) = a • dir s i := by
  unfold go
  rw [sum_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp), Pi.single_eq_same]

/-- **Few directions are independent.** -/
lemma indep (hp : s ≤ p) {c : ZMod p → ZMod p} {A : Finset (ZMod p)} (hA : A.card ≤ s) (hc : ∀ i ∉ A, c i = 0) (h : go s c = 0) : c = 0 := by
  classical
  obtain ⟨B, hAB, -, hB⟩ := exists_subsuperset_card_eq (subset_univ A) hA (by rw [card_univ, ZMod.card]; exact hp)
  let e := B.equivFinOfCardEq hB
  have hinj : Function.Injective fun j => ((e.symm j : B) : ZMod p) := Subtype.val_injective.comp e.symm.injective
  have z := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun j => c (e.symm j)) hinj fun k => by
    have := congrFun h k
    simp only [go, Finset.sum_apply, Pi.smul_apply, dir, smul_eq_mul, Pi.zero_apply] at this
    rw [← this, ← sum_subset (subset_univ B) fun i _ hi => by rw [hc i fun h => hi (hAB h), zero_mul], ← sum_coe_sort B]
    exact e.symm.sum_comp (fun i : B => c i * (i : ZMod p) ^ (k : ℕ))
  funext i
  by_cases hi : i ∈ B
  · have := congrFun z (e ⟨i, hi⟩); simpa using this
  · exact hc i fun h => hi (hAB h)

/-- The step probabilities. -/
def step (p s : ℕ) [Fact p.Prime] (x y : Fin s → ZMod p) : ℝ := ((p : ℝ) ^ 2)⁻¹ * ∑ i : ZMod p, ∑ a : ZMod p, if y = x + a • dir s i then 1 else 0

lemma step_nonneg (x y : Fin s → ZMod p) : 0 ≤ step p s x y := by unfold step; positivity

lemma step_symm (x y : Fin s → ZMod p) : step p s x y = step p s y x := by
  unfold step; congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
  refine sum_congr rfl fun a _ => ?_
  have : (y = x + (Equiv.neg (ZMod p)) a • dir s i) ↔ (x = y + a • dir s i) := by
    rw [Equiv.neg_apply, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  simp only [this]

lemma step_apply (f : (Fin s → ZMod p) → ℝ) (x : Fin s → ZMod p) : ∑ y, step p s x y * f y = ((p : ℝ) ^ 2)⁻¹ * ∑ i : ZMod p, ∑ a : ZMod p, f (x + a • dir s i) := by
  unfold step
  simp_rw [mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]; congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp

lemma p_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

lemma step_sum (x : Fin s → ZMod p) : ∑ y, step p s x y = 1 := by
  have h := step_apply (p := p) (s := s) (fun _ => 1) x
  simp only [mul_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
  rw [h]; have := (p_pos (p := p)).ne'; field_simp

lemma step_pos {x y : Fin s → ZMod p} (i a : ZMod p) (h : y = x + a • dir s i) : step p s x y ≠ 0 := by
  unfold step
  have := p_pos (p := p)
  refine (mul_pos (by positivity) ?_).ne'
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) ⟨i, mem_univ _, sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨a, mem_univ _, by rw [if_pos h]; exact one_pos⟩⟩

/-- The walk is a positive operator, like a transfer matrix. -/
lemma step_psd (f : (Fin s → ZMod p) → ℝ) : 0 ≤ ∑ x, f x * ∑ y, step p s x y * f y := by
  have hp := p_pos (p := p)
  have key : ∀ i : ZMod p, ∑ x, f x * ∑ a : ZMod p, f (x + a • dir s i) = (p : ℝ)⁻¹ * ∑ x, (∑ a : ZMod p, f (x + a • dir s i)) ^ 2 := fun i => by
    have h1 : ∀ b : ZMod p, ∑ x, f (x + b • dir s i) * ∑ a : ZMod p, f (x + a • dir s i) = ∑ x, f x * ∑ a : ZMod p, f (x + a • dir s i) := fun b => by
      rw [← Equiv.sum_comp (Equiv.addRight (b • dir s i)) (fun x => f x * ∑ a : ZMod p, f (x + a • dir s i))]
      refine sum_congr rfl fun x _ => ?_
      simp only [Equiv.coe_addRight]
      congr 1
      rw [← Equiv.sum_comp (Equiv.addLeft b) (fun a => f (x + a • dir s i))]
      refine sum_congr rfl fun a _ => ?_
      rw [Equiv.coe_addLeft, add_smul, add_assoc]
    have h2 : ∑ x, (∑ a : ZMod p, f (x + a • dir s i)) ^ 2 = ∑ b : ZMod p, ∑ x, f (x + b • dir s i) * ∑ a : ZMod p, f (x + a • dir s i) := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [sq, sum_mul]
    rw [h2]; simp_rw [h1]
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, inv_mul_cancel_left₀ hp.ne']
  have e : ∑ x, f x * ∑ y, step p s x y * f y = ((p : ℝ) ^ 2)⁻¹ * ∑ i : ZMod p, ∑ x, f x * ∑ a : ZMod p, f (x + a • dir s i) := by
    simp_rw [step_apply]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum]; ring
  rw [e]; simp_rw [key]
  exact mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (by positivity) (sum_nonneg fun x _ => sq_nonneg _))

/-- `m` steps. -/
lemma steps {f : (Fin s → ZMod p) → ℝ} {l : ℝ} (hl : ∀ x, ∑ y, step p s x y * f y = l * f x) : ∀ (m : ℕ) (x : Fin s → ZMod p),
    l ^ m * f x = ((p : ℝ) ^ 2)⁻¹ ^ m * ∑ I : Fin m → ZMod p, ∑ a : Fin m → ZMod p, f (x + ∑ j, a j • dir s (I j))
  | 0, x => by simp
  | m + 1, x => by
    have h1 : l ^ (m + 1) * f x = ((p : ℝ) ^ 2)⁻¹ * ∑ i : ZMod p, ∑ b : ZMod p, l ^ m * f (x + b • dir s i) := by
      rw [pow_succ l m, mul_assoc, ← hl x, step_apply]; simp_rw [← mul_sum]; ring
    rw [h1, pow_succ' ((p : ℝ) ^ 2)⁻¹ m, mul_assoc]
    congr 1
    simp_rw [steps hl m, ← mul_sum]
    congr 1
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ZMod p).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun I _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ZMod p).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ]
    simp [Fin.consEquiv, add_assoc]

/-- **The gap.** All eigenvalues but the top one are small. -/
theorem gap (hp : s ≤ p) {f : (Fin s → ZMod p) → ℝ} {l : ℝ} (hl : ∀ x, ∑ y, step p s x y * f y = l * f x) (h0 : ∑ x, f x = 0) (hf : f ≠ 0) :
    |l| ^ s ≤ s ^ 2 / p := by
  classical
  have p0 := p_pos (p := p)
  obtain ⟨x, -, hx⟩ := exists_max_image (univ : Finset (Fin s → ZMod p)) (fun x => |f x|) univ_nonempty
  have M0 : 0 < |f x| := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
    exact (abs_pos.2 hy).trans_le (hx y (mem_univ _))
  have inner : ∀ I : Fin s → ZMod p, |∑ a : Fin s → ZMod p, f (x + ∑ j, a j • dir s (I j))| ≤ if Function.Injective I then 0 else (p : ℝ) ^ s * |f x| := fun I => by
    split_ifs with hI
    · have inj : Function.Injective fun a : Fin s → ZMod p => x + ∑ j, a j • dir s (I j) := fun a b hab => by
        have h1 : ∑ j, (a j - b j) • dir s (I j) = 0 := by
          simp_rw [sub_smul, sum_sub_distrib]; exact sub_eq_zero.2 (add_left_cancel hab)
        have z := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun j => a j - b j) hI fun k => by
          have := congrFun h1 k
          simpa only [Finset.sum_apply, Pi.smul_apply, dir, smul_eq_mul, Pi.zero_apply] using this
        funext j; exact sub_eq_zero.1 (congrFun z j)
      have b := Finite.injective_iff_bijective.1 inj
      rw [b.sum_comp f, h0, abs_zero]
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hx _ (mem_univ _)).trans_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have cnt : ((univ.filter fun I : Fin s → ZMod p => ¬ Function.Injective I).card : ℝ) ≤ (p : ℝ) ^ s * (s ^ 2 / p) := by
    have c1 : (univ.filter fun I : Fin s → ZMod p => Function.Injective I).card = p.descFactorial s := by
      rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin s) (ZMod p)), Fintype.card_embedding_eq, ZMod.card, Fintype.card_fin]
    have c2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin s → ZMod p))) (fun I => Function.Injective I)
    rw [c1, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at c2
    have c3 : ((p.descFactorial s : ℕ) : ℝ) + ((univ.filter fun I : Fin s → ZMod p => ¬ Function.Injective I).card : ℝ) = (p : ℝ) ^ s := by exact_mod_cast c2
    have c4 : ((p + 1 - s : ℕ) : ℝ) ^ s ≤ (p.descFactorial s : ℕ) := by exact_mod_cast Nat.pow_sub_le_descFactorial p s
    have c5 : ((p + 1 - s : ℕ) : ℝ) = p * (1 + (1 - s) / p) := by rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    have sp : (s : ℝ) ≤ p := by exact_mod_cast hp
    have c6 : 1 + (s : ℝ) * ((1 - s) / p) ≤ (1 + (1 - s) / p) ^ s := by
      refine one_add_mul_le_pow ?_ s
      rw [le_div_iff₀ p0]; linarith
    rw [c5, mul_pow] at c4
    have pp : (0 : ℝ) < (p : ℝ) ^ s := by positivity
    have c7 := mul_le_mul_of_nonneg_left c6 pp.le
    have c8 : (s : ℝ) * ((1 - s) / p) ≥ -(s ^ 2 / p) := by
      rw [ge_iff_le, neg_le_iff_add_nonneg, ← mul_div_assoc, ← add_div]
      exact div_nonneg (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]) p0.le
    nlinarith [mul_le_mul_of_nonneg_left c8 pp.le]
  have h := congrArg abs (steps hl s x)
  rw [abs_mul, abs_pow, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ ^ s)] at h
  have b : |∑ I : Fin s → ZMod p, ∑ a : Fin s → ZMod p, f (x + ∑ j, a j • dir s (I j))| ≤ (p : ℝ) ^ s * (s ^ 2 / p) * ((p : ℝ) ^ s * |f x|) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun I _ => inner I).trans ?_)
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cnt (by positivity)
  have : |l| ^ s * |f x| ≤ (s ^ 2 / p) * |f x| := by
    rw [h]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
    rw [inv_pow, ← pow_mul, two_mul, pow_add]; field_simp
  exact le_of_mul_le_mul_right this M0

open Classical in
/-- The step that leads from `x` to `y`. -/
def lift (x y : Fin s → ZMod p) : ZMod p → ZMod p := if h : ∃ q : ZMod p × ZMod p, y = x + q.2 • dir s q.1 then Pi.single h.choose.1 h.choose.2 else 0

lemma lift_go {x y : Fin s → ZMod p} (h : step p s x y ≠ 0) : go s (lift x y) = y - x := by
  have h' : ∃ q : ZMod p × ZMod p, y = x + q.2 • dir s q.1 := by
    by_contra hh; push Not at hh
    refine h ?_
    unfold step
    rw [sum_eq_zero fun i _ => sum_eq_zero fun a _ => if_neg (hh (i, a)), mul_zero]
  unfold lift
  rw [dif_pos h', go_single]
  exact (sub_eq_of_eq_add' h'.choose_spec).symm

lemma lift_supp (x y : Fin s → ZMod p) : ∃ i, ∀ j ≠ i, lift x y j = 0 := by
  unfold lift
  split_ifs with h
  · exact ⟨_, fun j hj => Pi.single_eq_of_ne hj _⟩
  · exact ⟨0, fun _ _ => rfl⟩

lemma lift_eq (hp : s ≤ p) (hs : 2 ≤ s) (x : Fin s → ZMod p) (i a : ZMod p) : lift x (x + a • dir s i) = Pi.single i a := by
  classical
  have h := lift_go (step_pos (x := x) i a rfl)
  obtain ⟨i', hi'⟩ := lift_supp x (x + a • dir s i)
  refine sub_eq_zero.1 (indep (s := s) (A := {i, i'}) hp (card_le_two.trans hs) (fun j hj => ?_) ?_)
  · rw [mem_insert, mem_singleton, not_or] at hj
    rw [Pi.sub_apply, hi' j hj.2, Pi.single_eq_of_ne hj.1, sub_zero]
  · rw [go_sub, h, go_single, add_sub_cancel_left, sub_self]

/-- The weight of a closed walk of `n + 1` steps. -/
def weight {n : ℕ} (x : Fin (n + 1) → Fin s → ZMod p) : ℝ := ∏ t, step p s (x t) (x (t + 1))
/-- What a closed walk has added up, direction by direction. -/
def total {n : ℕ} (x : Fin (n + 1) → Fin s → ZMod p) : ZMod p → ZMod p := ∑ t, lift (x t) (x (t + 1))

lemma weight_nonneg {n : ℕ} (x : Fin (n + 1) → Fin s → ZMod p) : 0 ≤ weight x := prod_nonneg fun _ _ => step_nonneg _ _

lemma total_go {n : ℕ} {x : Fin (n + 1) → Fin s → ZMod p} (h : weight x ≠ 0) : go s (total x) = 0 := by
  unfold total
  rw [go_sum, sum_congr rfl fun t _ => lift_go (prod_ne_zero_iff.1 h t (mem_univ t)), sum_sub_distrib,
    show ∑ t, x (t + 1) = ∑ t, x t from Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) x, sub_self]

/-- The window of `N` times that starts at `t`. -/
def window {n : ℕ} (N : ℕ) (t : Fin (n + 1)) : Finset (Fin (n + 1)) := (range N).image fun j : ℕ => t + (j : Fin (n + 1))

/-- **A window cannot change the total.** -/
theorem frozen (hp : s ≤ p) {n N : ℕ} (hN : 2 * (N + 1) ≤ s) (t : Fin (n + 1)) {x y : Fin (n + 1) → Fin s → ZMod p} (hx : weight x ≠ 0) (hy : weight y ≠ 0)
    (h : ∀ u ∉ window N t, x u = y u) : total x = total y := by
  classical
  let Z : Finset (Fin (n + 1)) := (range (N + 1)).image fun j : ℕ => t - 1 + (j : Fin (n + 1))
  have hZ : Z.card ≤ N + 1 := card_image_le.trans_eq (card_range _)
  have out : ∀ u ∉ Z, lift (x u) (x (u + 1)) = lift (y u) (y (u + 1)) := fun u hu => by
    rw [h u fun hw => hu ?_, h (u + 1) fun hw => hu ?_]
    · obtain ⟨j, hj, e⟩ := mem_image.1 hw
      refine mem_image.2 ⟨j, mem_range.2 (by have := mem_range.1 hj; omega), ?_⟩
      rw [← add_right_cancel_iff (a := (1 : Fin (n + 1))), ← e]; abel
    · obtain ⟨j, hj, e⟩ := mem_image.1 hw
      refine mem_image.2 ⟨j + 1, mem_range.2 (by have := mem_range.1 hj; omega), ?_⟩
      rw [← e]; push_cast; abel
  choose ix hix using fun u => lift_supp (x u) (x (u + 1))
  choose iy hiy using fun u => lift_supp (y u) (y (u + 1))
  have e : total x - total y = ∑ u ∈ Z, (lift (x u) (x (u + 1)) - lift (y u) (y (u + 1))) := by
    unfold total
    rw [← sum_sub_distrib]
    exact (sum_subset (subset_univ Z) fun u _ hu => by rw [out u hu, sub_self]).symm
  refine sub_eq_zero.1 (indep (A := Z.image ix ∪ Z.image iy) hp ?_ (fun j hj => ?_) (by rw [go_sub, total_go hx, total_go hy, sub_self]))
  · exact (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans (by omega))
  · rw [mem_union, not_or] at hj
    rw [e, Finset.sum_apply]
    refine sum_eq_zero fun u hu => ?_
    rw [Pi.sub_apply, hix u j fun h => hj.1 (mem_image.2 ⟨u, hu, h.symm⟩), hiy u j fun h => hj.2 (mem_image.2 ⟨u, hu, h.symm⟩), sub_zero]

/-- **Some closed walk has a total that is not zero.** -/
theorem loop (hp : s < p) (hs : 2 ≤ s) {n : ℕ} (hn : s ≤ n) : ∃ (x : Fin (n + 1) → Fin s → ZMod p) (i : ZMod p), weight x ≠ 0 ∧ total x i ≠ 0 := by
  classical
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (show s + 1 ≤ (univ : Finset (ZMod p)).card by rw [card_univ, ZMod.card]; exact hp)
  let e := B.equivFinOfCardEq hB
  let d : Fin (s + 1) → ZMod p := fun j => (e.symm j : B)
  have dinj : Function.Injective d := Subtype.val_injective.comp e.symm.injective
  let Φ : (Fin (s + 1) → ZMod p) →ₗ[ZMod p] (Fin s → ZMod p) := Fintype.linearCombination (ZMod p) fun j => dir s (d j)
  obtain ⟨c, hc, c0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) (by simp))
  have hc' : ∑ j, c j • dir s (d j) = 0 := by have := LinearMap.mem_ker.1 hc; simpa [Φ, Fintype.linearCombination_apply] using this
  let i : ℕ → ZMod p := fun m => if h : m < s + 1 then d ⟨m, h⟩ else 0
  let a : ℕ → ZMod p := fun m => if h : m < s + 1 then c ⟨m, h⟩ else 0
  have ea : ∀ j : Fin (s + 1), a j = c j := fun j => dif_pos j.isLt
  have ei : ∀ j : Fin (s + 1), i j = d j := fun j => dif_pos j.isLt
  have tail : ∀ m, s + 1 ≤ m → a m = 0 := fun m hm => dif_neg (by omega)
  let y : ℕ → Fin s → ZMod p := fun m => ∑ j ∈ range m, a j • dir s (i j)
  have full : ∀ {M : Type} [AddCommMonoid M] (g : ℕ → M), (∀ m, s + 1 ≤ m → g m = 0) → ∑ j ∈ range (n + 1), g j = ∑ j : Fin (s + 1), g j := fun {M} _ g hg => by
    rw [Fin.sum_univ_eq_sum_range g (s + 1)]
    exact (sum_subset (range_mono (by omega)) fun m _ hm => hg m (by simpa using hm)).symm
  have yend : y (n + 1) = 0 := by
    change ∑ j ∈ range (n + 1), a j • dir s (i j) = 0
    rw [full _ fun m hm => by rw [tail m hm, zero_smul], ← hc']
    exact sum_congr rfl fun j _ => by rw [ea, ei]
  let x : Fin (n + 1) → Fin s → ZMod p := fun t => y t
  have next : ∀ t : Fin (n + 1), x (t + 1) = x t + a t • dir s (i t) := fun t => by
    have h1 : y (t + 1) = y t + a t • dir s (i t) := sum_range_succ _ _
    rw [show x t = y t from rfl, ← h1]
    change y ((t + 1 : Fin (n + 1)) : ℕ) = y (t + 1)
    by_cases h : t = Fin.last n
    · subst h; rw [Fin.last_add_one, Fin.val_last, yend]; simp [y]
    · rw [Fin.val_add_one, if_neg h]
  have tot : total x = ∑ j : Fin (s + 1), Pi.single (d j) (c j) := by
    unfold total
    simp_rw [next, lift_eq hp.le hs]
    rw [Fin.sum_univ_eq_sum_range (fun m => (Pi.single (i m) (a m) : ZMod p → ZMod p)) (n + 1), full _ fun m hm => by rw [tail m hm, Pi.single_zero]]
    exact sum_congr rfl fun j _ => by rw [ea, ei]
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 c0
  refine ⟨x, d j0, prod_ne_zero_iff.2 fun t _ => step_pos (i t) (a t) (next t), ?_⟩
  rw [tot, Finset.sum_apply, sum_eq_single j0 (fun j _ h => Pi.single_eq_of_ne (fun e => h (dinj e).symm) _) (by simp), Pi.single_eq_same]
  exact hj0

/-- **Maze Theorem.** For every window length `N` and every `ε > 0` there is a symmetric positive random walk on a finite set whose eigenvalues other than the top one are at most `ε`, and on every
long circle there is a function of the closed walks for which the variance inequality over windows of length `N` fails with every constant `K`. So a gap alone does not give the inequality. -/
theorem maze (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ (V : Type) (_ : Fintype V) (k : V → V → ℝ),
    (∀ x y, 0 ≤ k x y) ∧ (∀ x y, k x y = k y x) ∧ (∀ x, ∑ y, k x y = 1) ∧ (∀ f : V → ℝ, 0 ≤ ∑ x, f x * ∑ y, k x y * f y) ∧
    (∀ (f : V → ℝ) (l : ℝ), (∀ x, ∑ y, k x y * f y = l * f x) → ∑ x, f x = 0 → f ≠ 0 → |l| ≤ ε) ∧
    ∀ n, 2 * (N + 1) ≤ n → ∃ (F : (Fin (n + 1) → V) → ℝ) (F' : Fin (n + 1) → (Fin (n + 1) → V) → ℝ),
      (∀ t x y, (∀ u ∉ window N t, x u = y u) → F' t x = F' t y) ∧
      ∀ K m : ℝ, K * ∑ t, ∑ x, (∏ u, k (x u) (x (u + 1))) * (F x - F' t x) ^ 2 < ∑ x, (∏ u, k (x u) (x (u + 1))) * (F x - m) ^ 2 := by
  classical
  set s := 2 * (N + 1) with hs
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (max (s + 1) (⌈(s : ℝ) ^ 2 / ε ^ s⌉₊ + 1))
  have : Fact p.Prime := ⟨pp⟩
  have p1 : s < p := lt_of_lt_of_le (Nat.lt_succ_self s) ((le_max_left _ _).trans hp)
  have p2 : (s : ℝ) ^ 2 / ε ^ s ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hp))
  refine ⟨Fin s → ZMod p, inferInstance, step p s, step_nonneg, step_symm, step_sum, step_psd, fun f l hl h0 hf => ?_, fun n hn => ?_⟩
  · have h := gap p1.le hl h0 hf
    have h2 : (s : ℝ) ^ 2 / p ≤ ε ^ s := by
      rw [div_le_iff₀ (by positivity)] at p2
      rw [div_le_iff₀ (p_pos (p := p))]; linarith
    exact le_of_pow_le_pow_left₀ (by omega) hε.le (h.trans h2)
  · obtain ⟨z, i, hz, hi⟩ := loop p1 (by omega) hn
    let F : (Fin (n + 1) → Fin s → ZMod p) → ℝ := fun x => if total x i = 0 then 0 else 1
    let pick : Fin (n + 1) → (Fin (n + 1) → Fin s → ZMod p) → (Fin (n + 1) → Fin s → ZMod p) := fun t x =>
      Classical.epsilon fun x' => weight x' ≠ 0 ∧ ∀ u ∉ window N t, x' u = x u
    refine ⟨F, fun t x => F (pick t x), fun t x y h => ?_, fun K m => ?_⟩
    · have : (fun x' : Fin (n + 1) → Fin s → ZMod p => weight x' ≠ 0 ∧ ∀ u ∉ window N t, x' u = x u) = fun x' => weight x' ≠ 0 ∧ ∀ u ∉ window N t, x' u = y u := by
        funext x'; exact propext (and_congr_right fun _ => forall₂_congr fun u hu => by rw [h u hu])
      simp only [pick, this]
    · have left : ∑ t, ∑ x, weight x * (F x - F (pick t x)) ^ 2 = 0 := sum_eq_zero fun t _ => sum_eq_zero fun x _ => by
        by_cases hx : weight x = 0
        · rw [hx, zero_mul]
        · have h := Classical.epsilon_spec (p := fun x' => weight x' ≠ 0 ∧ ∀ u ∉ window N t, x' u = x u) ⟨x, hx, fun _ _ => rfl⟩
          have e : total (pick t x) = total x := frozen p1.le le_rfl t h.1 hx h.2
          simp only [F, e, sub_self]; ring
      change K * ∑ t, ∑ x, weight x * (F x - F (pick t x)) ^ 2 < ∑ x, weight x * (F x - m) ^ 2
      rw [left, mul_zero]
      have zero : total (fun _ : Fin (n + 1) => (0 : Fin s → ZMod p)) = 0 := by
        unfold total
        refine sum_eq_zero fun t _ => ?_
        have := lift_eq (p := p) p1.le (by omega) (0 : Fin s → ZMod p) 0 0
        rwa [zero_smul, add_zero, Pi.single_zero] at this
      have w0 : weight (fun _ : Fin (n + 1) => (0 : Fin s → ZMod p)) ≠ 0 := prod_ne_zero_iff.2 fun t _ => step_pos 0 0 (by simp)
      have nn : ∀ x, 0 ≤ weight x * (F x - m) ^ 2 := fun x => mul_nonneg (weight_nonneg x) (sq_nonneg _)
      have pos : ∀ x, weight x ≠ 0 → F x ≠ m → 0 < weight x * (F x - m) ^ 2 := fun x h1 h2 =>
        mul_pos (lt_of_le_of_ne (weight_nonneg x) h1.symm) (by have := sub_ne_zero.2 h2; positivity)
      have f1 : F z = 1 := if_neg hi
      have f0 : F (fun _ => 0) = 0 := if_pos (by rw [zero]; rfl)
      by_cases hm : m = 1
      · exact sum_pos' (fun x _ => nn x) ⟨_, mem_univ _, pos _ w0 (by rw [f0, hm]; norm_num)⟩
      · exact sum_pos' (fun x _ => nn x) ⟨z, mem_univ _, pos z hz (by rw [f1]; exact fun h => hm h.symm)⟩

end YMGap.Maze
end
#print axioms YMGap.Maze.maze

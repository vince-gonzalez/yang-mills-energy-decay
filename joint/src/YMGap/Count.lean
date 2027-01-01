import YMGap.Patches

/-! # Counting patches on the periodic lattice -/

open OpenAI YangMills
open MeasureTheory Set Filter Function YMGap.BoxAvg YMGap.BoxWilson
noncomputable section
set_option linter.unusedSectionVars false

namespace YMGap.Count
variable {l P D : ℕ+}

/-- Boxes that feel each other have close centres. -/
lemma related (hl : l.val = P.val * D.val) {R : ℕ} {w' w : Axis → ZMod P.val} (h : BoxDecay.R (box l P D R) (big l P D R) w' w) (i : Axis) :
    ∃ z : ℤ, |z| ≤ 2 * R + 3 ∧ w' i = w i + (z : ZMod P.val) := by
  have : NeZero l.val := ⟨l.pos.ne'⟩
  have hD : (1 : ℤ) ≤ D.val := by exact_mod_cast D.pos
  have n1 : near ((R * D.val : ℕ) + 1 + (R * D.val : ℕ) : ℤ) ((((w' i).val * D.val : ℕ) : ZMod l.val) - (((w i).val * D.val : ℕ) : ZMod l.val)) := by
    rcases h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · have := (h1 i).neg.add (inb_near h2 i)
      rwa [neg_sub, sub_add_sub_cancel] at this
    · have := ((h1 i).add (inb_near h2 i).neg)
      rw [neg_sub] at this
      convert this using 1; ring
  obtain ⟨j, hj, e⟩ := n1
  have e2 : (((((w' i).val * D.val : ℕ) : ℤ) - (((w i).val * D.val : ℕ) : ℤ) - j : ℤ) : ZMod l.val) = 0 := by
    push_cast at e ⊢; rw [e, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e2
  rw [hl] at hc
  push_cast at hc
  have e3 : j = D.val * (((w' i).val : ℤ) - (w i).val - P.val * c) := by linarith
  set z : ℤ := ((w' i).val : ℤ) - (w i).val - P.val * c with hz
  refine ⟨z, ?_, ?_⟩
  · rw [e3, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ D.val)] at hj
    push_cast at hj
    by_contra h
    have : (2 * R + 4 : ℤ) ≤ |z| := by omega
    nlinarith
  · have : NeZero P.val := ⟨P.pos.ne'⟩
    rw [hz]
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring

open Classical in
/-- The blocks within `r` units of a block. -/
def ball (P : ℕ+) (r : ℕ) (s : Axis → ZMod P.val) : Finset (Axis → ZMod P.val) :=
  Fintype.piFinset fun i => (Finset.Icc (-(r : ℤ)) r).image fun j : ℤ => s i + (j : ZMod P.val)

open Classical in
/-- The same set seen from the block. -/
def line (P : ℕ+) (r : ℕ) (x : ZMod P.val) : Finset (ZMod P.val) := (Finset.Icc (-(r : ℤ)) r).image fun j : ℤ => x - (j : ZMod P.val)

lemma mem_ball {r : ℕ} {s b : Axis → ZMod P.val} : b ∈ ball P r s ↔ ∀ i, s i ∈ line P r (b i) := by
  classical
  unfold ball line
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, e⟩; exact ⟨j, hj, by rw [← e]; ring⟩
  · rintro ⟨j, hj, e⟩; exact ⟨j, hj, by rw [← e]; ring⟩

lemma cast_inj' {r : ℕ} (hP : 2 * r + 1 ≤ P.val) {j j' : ℤ} (h : |j| ≤ r) (h' : |j'| ≤ r) (e : (j : ZMod P.val) = (j' : ZMod P.val)) : j = j' := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (j - j') P.val).1 (by push_cast; rw [e, sub_self])
  have h1 := abs_le.1 h
  have h2 := abs_le.1 h'
  have hP' : (2 * r + 1 : ℤ) ≤ P.val := by exact_mod_cast hP
  have : c = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h3 | h3
    · have : c ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ c := by omega
      nlinarith
  rw [this, mul_zero] at hc
  omega

lemma line_card {r : ℕ} (hP : 2 * r + 1 ≤ P.val) (x : ZMod P.val) : (line P r x).card = 2 * r + 1 := by
  classical
  unfold line
  rw [Finset.card_image_of_injOn, Int.card_Icc]
  · omega
  · intro j hj j' hj' e
    have h1 := Finset.mem_coe.1 hj
    have h2 := Finset.mem_coe.1 hj'
    rw [Finset.mem_Icc] at h1 h2
    exact cast_inj' hP (abs_le.2 h1) (abs_le.2 h2) (sub_right_injective e)

open Classical in
lemma line_inter {r q : ℕ} (hP : 2 * r + 1 ≤ P.val) (x y : ZMod P.val) {z : ℤ} (hz : |z| ≤ q) (e : x = y + (z : ZMod P.val)) :
    2 * r + 1 - q ≤ (line P r x ∩ line P r y).card := by
  have hz' := abs_le.1 hz
  have sub : (Finset.Icc (-(r : ℤ) + max z 0) (r + min z 0)).image (fun j : ℤ => x - (j : ZMod P.val)) ⊆ line P r x ∩ line P r y := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
    rw [Finset.mem_Icc] at hj
    refine Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 (by omega), rfl⟩,
      Finset.mem_image.2 ⟨j - z, Finset.mem_Icc.2 (by omega), ?_⟩⟩
    rw [e]; push_cast; ring
  refine le_trans ?_ (Finset.card_le_card sub)
  rw [Finset.card_image_of_injOn, Int.card_Icc]
  · omega
  · intro j hj j' hj' e
    have h1 := Finset.mem_coe.1 hj
    have h2 := Finset.mem_coe.1 hj'
    rw [Finset.mem_Icc] at h1 h2
    exact cast_inj' hP (abs_le.2 (by omega)) (abs_le.2 (by omega)) (sub_right_injective e)

open Classical in
lemma both_ball (r : ℕ) (b v : Axis → ZMod P.val) : Patch.both (ball P r) b v = ∏ i, (line P r (b i) ∩ line P r (v i)).card := by
  rw [← Fintype.card_piFinset]
  unfold Patch.both
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ball, Fintype.mem_piFinset, Finset.mem_inter]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

open Classical in
/-- **Large enough patches lose little at their boundaries**, on every lattice. -/
theorem patches (R : ℕ) : ∃ S : ℕ, ∀ l P D : ℕ+, l.val = P.val * D.val →
    ∃ (A : (Axis → ZMod P.val) → Finset (Axis → ZMod P.val)) (a : ℕ) (d : ℝ), 0 < a ∧ (∀ s, (A s).card ≤ S) ∧ (∀ b, Patch.both A b b = a) ∧
      (∀ b, ∑ v ∈ Finset.univ.filter (fun v => b ≠ v ∧ BoxDecay.R (box l P D R) (big l P D R) b v), ((a : ℝ) - Patch.both A b v) ≤ d) ∧ d / a ≤ 1 / 4 := by
  let q := 2 * R + 3
  let G := (4 * R + 7) ^ 4
  let r := 8 * q * G
  let n := 2 * r + 1
  refine ⟨n ^ 4, fun l P D hl => ?_⟩
  have hax : Fintype.card Axis = 4 := by simp [Axis]
  rcases lt_or_ge P.val n with hP | hP
  · refine ⟨fun _ => Finset.univ, P.val ^ 4, 0, pow_pos P.pos 4, fun s => ?_, fun b => ?_, fun b => ?_, by simp⟩
    · rw [Finset.card_univ, Fintype.card_fun, ZMod.card, hax]; exact Nat.pow_le_pow_left hP.le 4
    · simp [Patch.both, hax]
    · simp [Patch.both, hax]
  · have hn : 0 < n := by omega
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hqG : q ≤ q * G := Nat.le_mul_of_pos_right _ (by positivity)
    have hqn : q ≤ n := by simp only [n, r]; nlinarith
    refine ⟨ball P r, n ^ 4, G * (4 * q * (n : ℝ) ^ 3), pow_pos hn 4, fun s => ?_, fun b => ?_, fun b => ?_, ?_⟩
    · unfold ball
      rw [Fintype.card_piFinset]
      refine (Finset.prod_le_prod' fun i _ => (Finset.card_image_le.trans (by rw [Int.card_Icc]; omega : _ ≤ n))).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, hax]
    · rw [both_ball]
      simp_rw [Finset.inter_self, line_card hP]
      rw [Finset.prod_const, Finset.card_univ, hax]
    · have each : ∀ v ∈ Finset.univ.filter (fun v => b ≠ v ∧ BoxDecay.R (box l P D R) (big l P D R) b v),
          (((n ^ 4 : ℕ) : ℝ) - Patch.both (ball P r) b v) ≤ 4 * q * (n : ℝ) ^ 3 := fun v hv => by
        have h1 : (n - q) ^ 4 ≤ Patch.both (ball P r) b v := by
          have hp : (n - q) ^ 4 = ∏ _i : Axis, (n - q) := by rw [Finset.prod_const, Finset.card_univ, hax]
          rw [both_ball, hp]
          refine Finset.prod_le_prod' fun i _ => ?_
          obtain ⟨z, hz, e⟩ := related hl (Finset.mem_filter.1 hv).2.2 i
          exact line_inter hP _ _ (by push_cast [q]; exact hz) e
        have h2 : ((n : ℝ) - q) ^ 4 ≤ Patch.both (ball P r) b v := by
          rw [← Nat.cast_sub hqn]; exact_mod_cast h1
        have q0 : (0 : ℝ) ≤ q := by positivity
        have qn : (q : ℝ) ≤ n := by exact_mod_cast hqn
        have h3 : (n : ℝ) ^ 4 - ((n : ℝ) - q) ^ 4 ≤ 4 * q * (n : ℝ) ^ 3 := by
          have a1 : 0 ≤ (n : ℝ) - q := sub_nonneg.2 qn
          have a2 : (n : ℝ) - q ≤ n := by linarith
          have b2 := pow_le_pow_left₀ a1 a2 2
          have b3 := pow_le_pow_left₀ a1 a2 3
          have e : (n : ℝ) ^ 4 - ((n : ℝ) - q) ^ 4 = q * (n ^ 3 + n ^ 2 * (n - q) + n * (n - q) ^ 2 + (n - q) ^ 3) := by ring
          rw [e]
          have c1 : (n : ℝ) ^ 2 * (n - q) ≤ n ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left a2 (sq_nonneg (n : ℝ))]
          have c2 : (n : ℝ) * (n - q) ^ 2 ≤ n ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left b2 n0.le]
          nlinarith
        push_cast
        linarith
      refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine Nat.cast_le.2 ((Finset.card_le_card fun v hv => ?_).trans (degree hl R b))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, BoxDecay.R_symm _ _ _ _ (Finset.mem_filter.1 hv).2.2⟩
    · push_cast
      rw [div_le_iff₀ (by positivity)]
      have h1 : (16 : ℝ) * (q * G) ≤ n := by exact_mod_cast (by simp only [n, r]; nlinarith : 16 * (q * G) ≤ n)
      have h2 : (0 : ℝ) ≤ n ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h1 h2]

end YMGap.Count
end
#print axioms YMGap.Count.patches

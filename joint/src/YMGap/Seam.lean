import Mathlib

/-! # Two boxes that differ only by what wraps around

Two cubes with sides `Y` and `2 Y` go through the same block steps, from the mesh `N` down to the mesh of side one. At the mesh `1/n` the step in one cube is assumed to differ from that in the other by at most `K exp(-a n)`, because only terms that reach around the cube can tell them apart (`a` is proportional to `Y`). The step is assumed to stretch distances by at most `1 + l`, where the sum of the `l` is bounded.

Then the two states stay close at every mesh, with the same exponential bound (`clutch`), and for a step in the form of an abstract estimate in the source of the existence proof the couplings do (`yoked`). The constants per cell, which add up over all meshes with the weight `n ^ 4`, stay close too (`seam`, `toll`). The assumptions on one step are not proved here for the gauge field. -/

set_option autoImplicit false
open Finset
noncomputable section
namespace YMGap.Seam

/-- A geometric bound for exponentials at increasing whole numbers. -/
lemma geo {n : ℕ → ℕ} (hn : StrictMono n) {b : ℝ} (b1 : 1 ≤ b) (k : ℕ) : ∑ j ∈ range k, Real.exp (-(b * n j)) ≤ 2 * Real.exp (-(b * n 0)) := by
  have h : ∀ j : ℕ, n 0 + j ≤ n j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => have := hn (show j < j + 1 by omega); omega
  have r0 : 0 < Real.exp (-1) := Real.exp_pos _
  have r1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.exp_one_gt_d9])
  have t : ∀ j ∈ range k, Real.exp (-(b * n j)) ≤ Real.exp (-(b * n 0)) * (1 / 2) ^ j := fun j _ => by
    have q : Real.exp (-(b * n j)) ≤ Real.exp (-(b * n 0)) * Real.exp (-1) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have c : (n 0 : ℝ) + j ≤ n j := by exact_mod_cast h j
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ b), mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    exact q.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.le r1 j) (Real.exp_pos _).le)
  refine (sum_le_sum t).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have g := (summable_geometric_two).sum_le_tsum (range k) fun i _ => by positivity
  rwa [tsum_geometric_two] at g

/-- The distance of the two states, from the mesh `M + k` down to the mesh `M`. -/
lemma descend {D l e : ℕ → ℝ} (l0 : ∀ M, 0 ≤ l M) (e0 : ∀ M, 0 ≤ e M) (k : ℕ) : ∀ M, D (M + k) = 0 → (∀ j < k, D (M + j) ≤ (1 + l (M + j)) * D (M + j + 1) + e (M + j)) →
    D M ≤ Real.exp (∑ j ∈ range k, l (M + j)) * ∑ j ∈ range k, e (M + j) := by
  induction k with
  | zero => intro M h _; simpa using h.le
  | succ k ih =>
    intro M h s
    have i := ih (M + 1) (by rw [← h]; congr 1; omega) fun j hj => by
      have := s (j + 1) (by omega)
      rwa [show M + (j + 1) = M + 1 + j by omega] at this
    have f := s 0 (by omega)
    simp only [add_zero] at f
    have sh : ∀ j, M + 1 + j = M + (j + 1) := fun j => by omega
    simp only [sh] at i
    rw [sum_range_succ', sum_range_succ', add_zero]
    set A := ∑ j ∈ range k, l (M + (j + 1))
    set E := ∑ j ∈ range k, e (M + (j + 1))
    have A0 : 0 ≤ A := sum_nonneg fun _ _ => l0 _
    have E0 : 0 ≤ E := sum_nonneg fun _ _ => e0 _
    have p : 1 + l M ≤ Real.exp (l M) := by linarith [Real.add_one_le_exp (l M)]
    have q : 1 ≤ Real.exp (A + l M) := Real.one_le_exp (add_nonneg A0 (l0 M))
    calc D M ≤ (1 + l M) * D (M + 1) + e M := f
      _ ≤ (1 + l M) * (Real.exp A * E) + e M := by gcongr; linarith [l0 M]
      _ ≤ Real.exp (l M) * (Real.exp A * E) + Real.exp (A + l M) * e M := by
        have := mul_le_mul_of_nonneg_right p (mul_nonneg (Real.exp_pos A).le E0)
        have := mul_le_mul_of_nonneg_right q (e0 M)
        linarith
      _ = Real.exp (A + l M) * (E + e M) := by rw [Real.exp_add]; ring

/-- **The Latch Lemma.** `D` measures the distance of two boxes that start equal at the mesh `N`. The bound for one step is only assumed while the distance is at most `ρ`. If the final bound is at most `ρ`, the distance never leaves this range. -/
theorem latch {D l : ℕ → ℝ} {n : ℕ → ℕ} (hn : StrictMono n) {a K Λ ρ : ℝ} (a1 : 1 ≤ a) (K0 : 0 ≤ K) (l0 : ∀ M, 0 ≤ l M) (hΛ : ∀ M k, ∑ j ∈ range k, l (M + j) ≤ Λ) {N : ℕ} (start : D N = 0)
    (room : 2 * K * Real.exp Λ * Real.exp (-(a * n 0)) ≤ ρ) (step : ∀ M < N, D (M + 1) ≤ ρ → D M ≤ (1 + l M) * D (M + 1) + K * Real.exp (-(a * n M))) :
    ∀ M ≤ N, D M ≤ 2 * K * Real.exp Λ * Real.exp (-(a * n M)) := by
  have main : ∀ k M, M + k = N → D M ≤ 2 * K * Real.exp Λ * Real.exp (-(a * n M)) := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro M hM
      have d := descend (D := D) (l := l) (e := fun M => K * Real.exp (-(a * n M))) l0 (fun _ => by positivity) k M (by rw [hM, start]) fun j hj => by
        refine step (M + j) (by omega) ((ih (k - j - 1) (by omega) (M + j + 1) (by omega)).trans (le_trans ?_ room))
        have c : (n 0 : ℝ) ≤ n (M + j + 1) := by exact_mod_cast hn.monotone (Nat.zero_le _)
        gcongr
      have g : ∑ j ∈ range k, Real.exp (-(a * n (M + j))) ≤ 2 * Real.exp (-(a * n M)) := geo (n := fun j => n (M + j)) (fun i j h => hn (by omega)) a1 k
      rw [← mul_sum] at d
      calc D M ≤ _ := d
        _ ≤ Real.exp Λ * (K * (2 * Real.exp (-(a * n M)))) := by
          gcongr
          exact hΛ M k
        _ = _ := by ring
  exact fun M hM => main (N - M) M (by omega)

/-- **The Clutch Theorem.** `x` and `y` are the states of two boxes at the meshes, equal at the mesh `N`. While they are within `ρ`, one step stretches by at most `1 + l M`, and the steps of the two boxes differ by at most `K exp(-a n_M)`. Then the states stay within `2 K exp(Λ) exp(-a n_M)` at every mesh, where `Λ` bounds the sum of the `l`. -/
theorem clutch {S : Type*} [PseudoMetricSpace S] {f f' : ℕ → S → S} {x y : ℕ → S} {n : ℕ → ℕ} (hn : StrictMono n) {l : ℕ → ℝ} {a K Λ ρ : ℝ} (a1 : 1 ≤ a) (K0 : 0 ≤ K) (l0 : ∀ M, 0 ≤ l M)
    (hΛ : ∀ M k, ∑ j ∈ range k, l (M + j) ≤ Λ) {N : ℕ} (start : x N = y N) (hx : ∀ M < N, x M = f M (x (M + 1))) (hy : ∀ M < N, y M = f' M (y (M + 1)))
    (room : 2 * K * Real.exp Λ * Real.exp (-(a * n 0)) ≤ ρ)
    (stretch : ∀ M < N, dist (x (M + 1)) (y (M + 1)) ≤ ρ → dist (f M (x (M + 1))) (f M (y (M + 1))) ≤ (1 + l M) * dist (x (M + 1)) (y (M + 1)))
    (wrap : ∀ M < N, dist (x (M + 1)) (y (M + 1)) ≤ ρ → dist (f M (y (M + 1))) (f' M (y (M + 1))) ≤ K * Real.exp (-(a * n M))) :
    ∀ M ≤ N, dist (x M) (y M) ≤ 2 * K * Real.exp Λ * Real.exp (-(a * n M)) :=
  latch (D := fun M => dist (x M) (y M)) hn a1 K0 l0 hΛ (by simp [start]) room fun M hM r => by
    show dist (x M) (y M) ≤ _
    rw [hx M hM, hy M hM]
    exact (dist_triangle _ (f M (y (M + 1))) _).trans (add_le_add (stretch M hM r) (wrap M hM r))

/-- One step in the form of the abstract contraction estimate `Tail.Lipschitz` in the source of the existence proof, with an error `u` for the fields and `q` for the coupling. In the distance `max d (r s)` it stretches by at most `1 + (7/3) e / r'`. -/
lemma yoke {s d s' d' r r' e u q : ℝ} (r0 : 0 < r) (rr : r ≤ r') (s0 : 0 ≤ s') (d0 : 0 ≤ d') (e0 : 0 ≤ e)
    (hs : s ≤ 1 / 3 * s' + 1 / 4 * (d' / r') + u) (hd : d ≤ d' + e * (4 / 3 * s' + d' / r') + q) :
    max d (r * s) ≤ (1 + 7 / 3 * (e / r')) * max d' (r' * s') + max q (r * u) := by
  have r1 : 0 < r' := r0.trans_le rr
  set m := max d' (r' * s')
  have a : d' ≤ m := le_max_left _ _
  have b : r' * s' ≤ m := le_max_right _ _
  have m0 : 0 ≤ m := d0.trans a
  have a' : d' / r' ≤ m / r' := by gcongr
  have b' : s' ≤ m / r' := by rw [le_div_iff₀ r1]; linarith
  have t : 0 ≤ 7 / 3 * (e / r') * m := by positivity
  refine max_le ?_ ?_
  · have h : e * (4 / 3 * s' + d' / r') ≤ e * (7 / 3 * (m / r')) := mul_le_mul_of_nonneg_left (by linarith) e0
    have h' : e * (7 / 3 * (m / r')) = 7 / 3 * (e / r') * m := by ring
    linarith [le_max_left q (r * u)]
  · have h : r * s ≤ r * (1 / 3 * s' + 1 / 4 * (d' / r') + u) := mul_le_mul_of_nonneg_left hs r0.le
    have h' : r * (1 / 3 * s' + 1 / 4 * (d' / r')) ≤ r' * (1 / 3 * s' + 1 / 4 * (d' / r')) := mul_le_mul_of_nonneg_right rr (by positivity)
    have h'' : r' * (1 / 3 * s' + 1 / 4 * (d' / r')) = 1 / 3 * (r' * s') + 1 / 4 * d' := by field_simp
    linarith [le_max_right q (r * u)]

/-- **The Yoke Theorem.** `s M` is the distance of the fields of the two boxes at the mesh `M` and `d M` that of the couplings. The step has the form and the bound `∑ ε/r ≤ 1/10` of `Tail.Lipschitz` there, which is abstract; that the gauge step has it is a hypothesis. Also the two boxes differ in one step by at most `K exp(-a n_M)`. If both start from the same bare coupling, the couplings stay within `2 K exp(7/30) exp(-a n_M)` at every mesh. -/
theorem yoked {s d r ε u q : ℕ → ℝ} {n : ℕ → ℕ} (hn : StrictMono n) {a K ρ : ℝ} (a1 : 1 ≤ a) (K0 : 0 ≤ K) (r0 : ∀ M, 0 < r M) (rm : Monotone r) (ε0 : ∀ M, 0 ≤ ε M)
    (small : ∀ k, ∑ i ∈ range k, ε (i + 1) / r (i + 1) ≤ 1 / 10) (s0 : ∀ M, 0 ≤ s M) (d0 : ∀ M, 0 ≤ d M) {N : ℕ} (sN : s N = 0) (dN : d N = 0)
    (room : 2 * K * Real.exp (7 / 30) * Real.exp (-(a * n 0)) ≤ ρ)
    (step : ∀ M < N, d (M + 1) ≤ ρ → r (M + 1) * s (M + 1) ≤ ρ → s M ≤ 1 / 3 * s (M + 1) + 1 / 4 * (d (M + 1) / r (M + 1)) + u M ∧
      d M ≤ d (M + 1) + ε (M + 1) * (4 / 3 * s (M + 1) + d (M + 1) / r (M + 1)) + q M ∧ q M ≤ K * Real.exp (-(a * n M)) ∧ r M * u M ≤ K * Real.exp (-(a * n M))) :
    ∀ M ≤ N, d M ≤ 2 * K * Real.exp (7 / 30) * Real.exp (-(a * n M)) ∧ r M * s M ≤ 2 * K * Real.exp (7 / 30) * Real.exp (-(a * n M)) := by
  have t0 : ∀ M, 0 ≤ ε (M + 1) / r (M + 1) := fun M => div_nonneg (ε0 _) (r0 _).le
  have h := latch (D := fun M => max (d M) (r M * s M)) (l := fun M => 7 / 3 * (ε (M + 1) / r (M + 1))) (Λ := 7 / 30) hn a1 K0 (fun M => mul_nonneg (by norm_num) (t0 M))
    (fun M k => by
      rw [← mul_sum]
      have c := small (M + k)
      rw [sum_range_add] at c
      have c' : 0 ≤ ∑ i ∈ range M, ε (i + 1) / r (i + 1) := sum_nonneg fun i _ => t0 i
      linarith)
    (by show max (d N) (r N * s N) = 0; rw [sN, dN, mul_zero, max_self]) room fun M hM R => by
      obtain ⟨hs, hd, hq, hu⟩ := step M hM ((le_max_left _ _).trans R) ((le_max_right _ _).trans R)
      exact (yoke (r0 M) (rm (Nat.le_succ M)) (s0 _) (d0 _) (ε0 _) hs hd).trans (add_le_add le_rfl (max_le hq hu))
  exact fun M hM => ⟨(le_max_left _ _).trans (h M hM), (le_max_right _ _).trans (h M hM)⟩

/-- The cost of the meshes with the weight `n ^ 4`. -/
lemma weigh {n : ℕ → ℕ} (hn : StrictMono n) (n0 : 1 ≤ n 0) {a : ℝ} (a2 : 2 ≤ a) (k : ℕ) :
    ∑ M ∈ range k, (n M : ℝ) ^ 4 * Real.exp (-(a * n M)) ≤ 768 / a ^ 4 * Real.exp (-(a / 2)) := by
  have a0 : 0 < a := by linarith
  have t : ∀ M ∈ range k, (n M : ℝ) ^ 4 * Real.exp (-(a * n M)) ≤ 384 / a ^ 4 * Real.exp (-(a / 2 * n M)) := fun M _ => by
    have p := Real.pow_div_factorial_le_exp (a / 2 * n M) (by positivity) 4
    have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [f] at p
    have q : (n M : ℝ) ^ 4 ≤ 384 / a ^ 4 * Real.exp (a / 2 * n M) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : (a / 2 * n M) ^ 4 / 24 = (n M : ℝ) ^ 4 * a ^ 4 / 384 := by ring
      rw [this] at p; linarith
    calc (n M : ℝ) ^ 4 * Real.exp (-(a * n M)) ≤ 384 / a ^ 4 * Real.exp (a / 2 * n M) * Real.exp (-(a * n M)) := mul_le_mul_of_nonneg_right q (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine (sum_le_sum t).trans ?_
  rw [← mul_sum]
  have g := geo hn (by linarith : 1 ≤ a / 2) k
  have m : Real.exp (-(a / 2 * n 0)) ≤ Real.exp (-(a / 2)) := Real.exp_le_exp.2 (by
    have : (1 : ℝ) ≤ n 0 := by exact_mod_cast n0
    nlinarith)
  calc _ ≤ 384 / a ^ 4 * (2 * Real.exp (-(a / 2))) := mul_le_mul_of_nonneg_left (g.trans (by linarith)) (by positivity)
    _ = _ := by ring

/-- **The Seam Theorem.** The constant per cell of each box is a sum over the meshes of `n ^ 4` times a constant per site. If the constants per site of the two boxes differ by at most `J exp(-κ Y n)`, the cost `16 Y ^ 4 (c - c')` is at most `12288 J / κ ^ 4 exp(-κ Y / 2)`, for every number of meshes. It goes to zero when `Y` grows. -/
theorem seam {n : ℕ → ℕ} (hn : StrictMono n) (n0 : 1 ≤ n 0) {κ Y J : ℝ} (κ0 : 0 < κ) (Y0 : 0 < Y) (big : 2 ≤ κ * Y) (J0 : 0 ≤ J) {d d' : ℕ → ℝ} {N : ℕ}
    (h : ∀ M < N, |d M - d' M| ≤ J * Real.exp (-(κ * Y * n M))) :
    16 * Y ^ 4 * |∑ M ∈ range N, (n M : ℝ) ^ 4 * d M - ∑ M ∈ range N, (n M : ℝ) ^ 4 * d' M| ≤ 12288 * J / κ ^ 4 * Real.exp (-(κ * Y / 2)) := by
  rw [← sum_sub_distrib]
  have b : |∑ M ∈ range N, ((n M : ℝ) ^ 4 * d M - (n M : ℝ) ^ 4 * d' M)| ≤ J * (768 / (κ * Y) ^ 4 * Real.exp (-(κ * Y / 2))) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (weigh hn n0 big N) J0))
    rw [mul_sum]
    refine sum_le_sum fun M hM => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n M : ℝ) ^ 4)]
    have := mul_le_mul_of_nonneg_left (h M (mem_range.1 hM)) (by positivity : (0 : ℝ) ≤ (n M : ℝ) ^ 4)
    linarith
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
  field_simp; ring

/-- **The cost of two cubes with the same bare coupling.** If the constant per site depends on the state with the slope `J₀`, and the two boxes differ at equal states by at most `J₁ exp(-κ Y n)`, then the cost goes to zero when `Y` grows, for every number of meshes. -/
theorem toll {n : ℕ → ℕ} (hn : StrictMono n) (n0 : 1 ≤ n 0) {κ Y J₀ J₁ C : ℝ} (κ0 : 0 < κ) (Y0 : 0 < Y) (big : 2 ≤ κ * Y) (j0 : 0 ≤ J₀) (j1 : 0 ≤ J₁) (C0 : 0 ≤ C) {D d d' : ℕ → ℝ} {N : ℕ}
    (near : ∀ M ≤ N, D M ≤ C * Real.exp (-(κ * Y * n M))) (h : ∀ M < N, |d M - d' M| ≤ J₀ * D (M + 1) + J₁ * Real.exp (-(κ * Y * n M))) :
    16 * Y ^ 4 * |∑ M ∈ range N, (n M : ℝ) ^ 4 * d M - ∑ M ∈ range N, (n M : ℝ) ^ 4 * d' M| ≤ 12288 * (J₀ * C + J₁) / κ ^ 4 * Real.exp (-(κ * Y / 2)) :=
  seam hn n0 κ0 Y0 big (by positivity) fun M hM => by
    have a := near (M + 1) hM
    have c : (n M : ℝ) ≤ n (M + 1) := by exact_mod_cast (hn (Nat.lt_succ_self M)).le
    have b : Real.exp (-(κ * Y * n (M + 1))) ≤ Real.exp (-(κ * Y * n M)) := by gcongr
    have e := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left b C0)) j0
    have := h M hM
    linarith

end YMGap.Seam
end
#print axioms YMGap.Seam.latch
#print axioms YMGap.Seam.clutch
#print axioms YMGap.Seam.yoked
#print axioms YMGap.Seam.seam
#print axioms YMGap.Seam.toll

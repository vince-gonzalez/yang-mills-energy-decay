import YMGap.Loop
import YMGap.Square
import YMGap.Area
import SylWilson

/-! # The area law at a fixed cross-section

The box has sides `t`, `r` in the plane of the twist and `c`, `d` across it. The cost of the twist is symmetric in `t` and `r`, and twice a side squares it. So finitely many boxes decide an area law. -/

set_option autoImplicit false
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5 YMGap.Center YMGap.Flux YMGap.Loop
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Surface

variable {dG : ℕ} {G : UGroup dG} {β : ℝ} {z : G.carrier}

/-- The corners of the twist on a torus with four sides. -/
def cor {N : Fin 4 → ℕ} (x : QTorus N) : Prop := x 0 = -1 ∧ x 1 = -1

instance {N : Fin 4 → ℕ} : DecidablePred (cor (N := N)) := fun x => by unfold cor; infer_instance

/-- The twisted partition function with sides `N` (`1` if some side vanishes). -/
def twZ (β : ℝ) (z : G.carrier) (N : Fin 4 → ℕ) : ℝ :=
  if h : ∀ μ, 0 < N μ then
    haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    fluxZ (X := QTorus N) β (at' z cor)
  else 1

lemma twZ_eq (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : twZ β z N = fluxZ (X := QTorus N) β (at' z cor) := by
  have h : ∀ μ, 0 < N μ := fun μ => Nat.pos_of_ne_zero (NeZero.ne _)
  rw [twZ, dif_pos h]

variable (hz : ∀ g, z * g = g * z) (z2 : z * z = 1)

lemma plane_swap : ∀ μ ν : Fin 4, plane μ ν ↔ plane ((Equiv.swap (0 : Fin 4) 1).symm μ) ((Equiv.swap (0 : Fin 4) 1).symm ν) := by unfold plane; decide

lemma cor_swap (N : Fin 4 → ℕ) (x : QTorus N) : cor x ↔ cor (qperm N (Equiv.swap 0 1) x) := ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

include hz z2 in
/-- The two sides of the plane can be exchanged. -/
lemma twZ_swap (N : Fin 4 → ℕ) : twZ β z N = twZ β z (N ∘ Equiv.swap 0 1) := by
  by_cases h : ∀ μ, 0 < N μ
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    haveI : ∀ μ, NeZero ((N ∘ Equiv.swap 0 1) μ) := fun μ => ⟨(h _).ne'⟩
    rw [twZ_eq, twZ_eq]
    refine flux_iso (at_twist hz z2 _) (at_twist hz z2 _) (qperm N (Equiv.swap 0 1)) (Equiv.swap (0 : Fin 4) 1).symm (qperm_shift N _) (fun x μ ν => ?_) β
    unfold at'
    exact if_congr (and_congr (cor_swap N x) (plane_swap μ ν)) rfl rfl
  · rw [twZ, twZ, dif_neg h, dif_neg fun h' => h fun μ => by simpa using h' (Equiv.swap 0 1 μ)]

include hz z2 in
lemma twZ_slices (n : ℕ) [NeZero n] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] : twZ β z (Fin.cons n S : Fin 4 → ℕ) = fluxZ β (at' z (corner (n := n) (S := S))) := by
  rw [twZ_eq]
  exact (flux_iso (at_twist hz z2 _) (at_twist hz z2 _) (rq n S) (Equiv.refl _) rq_shift (fun x μ ν => rfl) β).symm

/-- The cost of the twist. -/
def toll (β : ℝ) (z : G.carrier) (c d t r : ℕ) : ℝ := ZqG G β ![t, r, c, d] - twZ β z ![t, r, c, d]

include hz z2 in
lemma toll_symm (c d t r : ℕ) : toll β z c d t r = toll β z c d r t := by
  have e : (![r, t, c, d] : Fin 4 → ℕ) = ![t, r, c, d] ∘ Equiv.swap 0 1 := by funext μ; fin_cases μ <;> rfl
  unfold toll
  rw [e, ← twZ_swap hz z2, Zq_perm]

lemma sides {r c d : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c) (hd : 2 ≤ d) (k : Fin 3) : NeZero ((![r, c, d] : Fin 3 → ℕ) k) := ⟨by fin_cases k <;> simp <;> omega⟩

include hz z2 in
lemma toll_defect (hβ : 0 ≤ β) {r c d : ℕ} [∀ k, NeZero ((![r, c, d] : Fin 3 → ℕ) k)] (m : ℕ) :
    toll β z c d (m + 1) r = Square.defect β m (center (S := ![r, c, d]) 0 z) := by
  unfold toll Square.defect
  rw [vec_cons_eq, ← partition_rtorus_eq_Zq, partition_eq_trace hβ, twZ_slices hz z2, flux_trace hz hβ]

include hz z2 in
lemma center_two {S : Fin 3 → ℕ} (V : SConfigG G S) : center 0 z (center 0 z V) = V := by
  funext e
  unfold center
  rw [← mul_assoc]
  split_ifs
  · rw [z2, one_mul]
  · rw [one_mul, one_mul]

include hz z2 in
lemma toll_pos (hβ : 0 ≤ β) {c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (t r : ℕ) (e : Even t) (ht : 2 ≤ t) (hr : 2 ≤ r) : 0 ≤ toll β z c d t r := by
  haveI := sides hr hc hd
  obtain ⟨k, hk⟩ := e
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 + n + 1 := ⟨k - 1, by omega⟩
  rw [toll_defect hz z2 hβ]
  exact Square.defect_nonneg hβ (center_pres 0 z) (center_kernel hz 0) (center_two hz z2) n

include hz z2 in
/-- **Twice a side squares the cost of the twist.** -/
theorem toll_sq (hβ : 0 ≤ β) {c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) (t r : ℕ) (e : Even t) (ht : 2 ≤ t) (hr : 2 ≤ r) : toll β z c d (2 * t) r ≤ toll β z c d t r ^ 2 / 2 := by
  haveI := sides hr hc hd
  obtain ⟨k, hk⟩ := e
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 + n + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (n + 1 + n + 1) = n + 1 + n + 1 + (n + 1 + n) + 1 by omega, toll_defect hz z2 hβ, toll_defect hz z2 hβ]
  exact Square.defect_sq hβ (center_pres 0 z) (center_kernel hz 0) (center_two hz z2) n

/-- The untwisted boxes. -/
def box (G : UGroup dG) (β : ℝ) (c d t r : ℕ) : ℝ := ZqG G β ![t, r, c, d]

include hz z2 in
/-- **The Surface Theorem.** The cost of the twist, relative to the box, after `k` doublings of both sides of the plane. -/
theorem surface (hβ : 0 ≤ β) {c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) {T : ℕ} (e : Even T) (h2 : 2 ≤ T) (k : ℕ) :
    toll β z c d (2 ^ k * T) (2 ^ k * T) ≤ 2 * Area.rate (box G β c d) (toll β z c d) T ^ (2 ^ k * 2 ^ k) * box G β c d (2 ^ k * T) (2 ^ k * T) :=
  Area.area (Z := box G β c d) (D := toll β z c d) (fun t r => (SylWilson.symSpec G hβ).s01 t r c d) (toll_symm hz z2 c d)
    (fun r hr => (SylWilson.symSpec G hβ).spec r c d hr hc hd) (toll_pos hz z2 hβ hc hd) (toll_sq hz z2 hβ hc hd) e h2 k

lemma twZ_nonneg (N : Fin 4 → ℕ) : 0 ≤ twZ β z N := by
  unfold twZ
  split_ifs
  · exact integral_nonneg fun U => (Real.exp_pos _).le
  · exact zero_le_one

include hz z2 in
/-- **No twisted box is needed.** If the three untwisted boxes with sides `T` and `2 T` satisfy the inequality with `θ`, the twisted box has the share `1 - 2 θ ^ (4 ^ k)` at least. -/
theorem surface_untwisted (hβ : 0 ≤ β) {c d : ℕ} (hc : 2 ≤ c) (hd : 2 ≤ d) {T : ℕ} (e : Even T) (h2 : 2 ≤ T) {θ : ℝ}
    (h : box G β c d T T ^ 2 * box G β c d (2 * T) T ≤ 2 * θ * box G β c d (2 * T) (2 * T)) (k : ℕ) :
    (1 - 2 * θ ^ (2 ^ k * 2 ^ k)) * ZqG G β ![2 ^ k * T, 2 ^ k * T, c, d] ≤ twZ β z ![2 ^ k * T, 2 ^ k * T, c, d] := by
  have p : ∀ t r, 2 ≤ t → 2 ≤ r → 0 < box G β c d t r := fun t r ht hr => ((SylWilson.symSpec G hβ).spec r c d hr hc hd).pos ht
  have p1 := p T T h2 h2
  have p2 := p (2 * T) T (by omega) h2
  have p3 := p (2 * T) (2 * T) (by omega) (by omega)
  have big : 2 ≤ 2 ^ k * T := h2.trans (Nat.le_mul_of_pos_left T (Nat.two_pow_pos k))
  have p4 := p (2 ^ k * T) (2 ^ k * T) big big
  have t0 := toll_pos hz z2 hβ hc hd T T e h2 h2
  have t1 : toll β z c d T T ≤ box G β c d T T := sub_le_self _ (twZ_nonneg _)
  have r0 : 0 ≤ Area.rate (box G β c d) (toll β z c d) T := by unfold Area.rate; positivity
  have r1 : Area.rate (box G β c d) (toll β z c d) T ≤ θ := by
    unfold Area.rate
    calc _ ≤ box G β c d T T / 2 * (box G β c d (2 * T) T * box G β c d T T / box G β c d (2 * T) (2 * T)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = box G β c d T T ^ 2 * box G β c d (2 * T) T / (2 * box G β c d (2 * T) (2 * T)) := by field_simp
      _ ≤ θ := by rw [div_le_iff₀ (by positivity)]; linarith
  have s := surface hz z2 hβ hc hd e h2 k
  have q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 r1 (2 ^ k * 2 ^ k)) p4.le
  change _ * box G β c d _ _ ≤ _
  have u : toll β z c d (2 ^ k * T) (2 ^ k * T) = box G β c d (2 ^ k * T) (2 ^ k * T) - twZ β z ![2 ^ k * T, 2 ^ k * T, c, d] := rfl
  linarith

/-- The center of SU(2) satisfies the hypotheses. -/
lemma minusOne_two : minusOne * minusOne = 1 := Subtype.ext (by show (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1; simp)

end YMGap.Surface
end
#print axioms YMGap.Surface.toll_sq
#print axioms YMGap.Surface.surface
#print axioms YMGap.Surface.surface_untwisted

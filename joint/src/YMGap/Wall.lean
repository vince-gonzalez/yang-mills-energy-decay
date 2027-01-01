import YMGap.Between
import YMGap.Chain
import YMGap.Rows

/-! # For a gauge field a gap gives the row inequality

On a lattice with a fixed box in space, the variance inequality for rows follows from a gap of the transfer matrix, with the constant 4 and for every length in time, if the block length `D` is large enough:
`κ (D - 2) ≥ 4 E + 4`, where `κ` is the gap per time step and `E` is the range of the energy of one time step. `E` is `β` times the number of plaquettes of one step, so this block length is
not bounded in physical units when the mesh goes to zero. -/

set_option autoImplicit false
open MeasureTheory Filter Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.G5C YangMillsMassGap.R5
open YMGap.BoxAvg YMGap.BoxDecay YMGap.Overlap YMGap.LongTime YMGap.Between YMGap.Stretch YMGap.Rows
open YMGap.BoxWilson (near near.add near.neg near.mono)
open scoped Topology InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace YMGap.Wall

variable {d : ℕ} {G : UGroup d} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {n : ℕ} [NeZero n] {β : ℝ}

/-- The links whose time is in a set. -/
def at_ (A : Set (ZMod n)) : Set (Link (RTorus n S)) := {e | e.site.1 ∈ A}

lemma sliceV_in {A : Set (ZMod n)} {t : ZMod n} (h : t ∈ A) (U V : GaugeConfig G (RTorus n S)) : sliceV (gl (at_ A) U V) t = sliceV V t :=
  funext fun e => gl_in (show (⟨site t e.1, e.2.succ⟩ : Link (RTorus n S)) ∈ at_ A from h) U V
lemma sliceV_out {A : Set (ZMod n)} {t : ZMod n} (h : t ∉ A) (U V : GaugeConfig G (RTorus n S)) : sliceV (gl (at_ A) U V) t = sliceV U t :=
  funext fun e => gl_out (show (⟨site t e.1, e.2.succ⟩ : Link (RTorus n S)) ∉ at_ A from h) U V
lemma sliceW_in {A : Set (ZMod n)} {t : ZMod n} (h : t ∈ A) (U V : GaugeConfig G (RTorus n S)) : sliceW (gl (at_ A) U V) t = sliceW V t :=
  funext fun e => gl_in (show (⟨site t e, 0⟩ : Link (RTorus n S)) ∈ at_ A from h) U V
lemma sliceW_out {A : Set (ZMod n)} {t : ZMod n} (h : t ∉ A) (U V : GaugeConfig G (RTorus n S)) : sliceW (gl (at_ A) U V) t = sliceW U t :=
  funext fun e => gl_out (show (⟨site t e, 0⟩ : Link (RTorus n S)) ∉ at_ A from h) U V

/-- The normalized weight. -/
def dens (G : UGroup d) (n : ℕ) [NeZero n] (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) : C(GaugeConfig G (RTorus n S), ℝ) :=
  ⟨fun U => boltz β U / partitionG G (Site := RTorus n S) β, (continuous_boltz β).div_const _⟩

lemma T_dens (hβ : 0 ≤ β) (s : ZMod n) {M : ℕ} (hM : M + 1 < n) (U : GaugeConfig G (RTorus n S)) :
    T (haarG G) (inside (n := n) (S := S) s (M + 1)) (dens G n S β) U =
      outer β s (M + 1) U * kpowG G β M (sliceV U s, sliceV U (s + ((M + 1 : ℕ) : ZMod n))) / partitionG G (Site := RTorus n S) β := by
  rw [← window hβ s hM U, ← integral_div]; rfl

/-- The part outside the window does not see the exchange. -/
lemma outer_swap (s : ZMod n) {D : ℕ} {A R : Set (ZMod n)} (RA : R ⊆ A) (h0 : s ∉ R) (hD : s + (D : ZMod n) ∈ R)
    (h1 : ∀ j : ℕ, D ≤ j → j < n → s + (j : ZMod n) ∈ R → s + (j : ZMod n) + 1 ∈ R ∨ s + (j : ZMod n) + 1 ∉ A)
    (h2 : ∀ j : ℕ, D ≤ j → j < n → s + (j : ZMod n) + 1 ∈ R → s + (j : ZMod n) ∈ R) (U V : GaugeConfig G (RTorus n S)) :
    outer β s D U * outer β s D (gl (at_ A) U V) = outer β s D (gl (at_ R) U V) * outer β s D (gl (at_ R) (gl (at_ A) U V) U) := by
  unfold outer
  rw [sliceV_out h0, sliceV_out h0, sliceV_in hD, sliceV_in hD, sliceV_in (RA hD) U V]
  have p : (∏ j ∈ Finset.Ico D n, fac β (sliceV U (s + (j : ZMod n))) (sliceV U (s + (j : ZMod n) + 1)) (sliceW U (s + (j : ZMod n)))) *
      (∏ j ∈ Finset.Ico D n, fac β (sliceV (gl (at_ A) U V) (s + (j : ZMod n))) (sliceV (gl (at_ A) U V) (s + (j : ZMod n) + 1)) (sliceW (gl (at_ A) U V) (s + (j : ZMod n)))) =
      (∏ j ∈ Finset.Ico D n, fac β (sliceV (gl (at_ R) U V) (s + (j : ZMod n))) (sliceV (gl (at_ R) U V) (s + (j : ZMod n) + 1)) (sliceW (gl (at_ R) U V) (s + (j : ZMod n)))) *
      (∏ j ∈ Finset.Ico D n, fac β (sliceV (gl (at_ R) (gl (at_ A) U V) U) (s + (j : ZMod n))) (sliceV (gl (at_ R) (gl (at_ A) U V) U) (s + (j : ZMod n) + 1))
        (sliceW (gl (at_ R) (gl (at_ A) U V) U) (s + (j : ZMod n)))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    obtain ⟨a, b⟩ := Finset.mem_Ico.1 hj
    by_cases c : s + (j : ZMod n) ∈ R
    · rw [sliceV_in c, sliceV_in c, sliceW_in c, sliceW_in c, sliceV_in (RA c), sliceW_in (RA c)]
      by_cases c' : s + (j : ZMod n) + 1 ∈ R
      · rw [sliceV_in c', sliceV_in c', sliceV_in (RA c')]; ring
      · have o := (h1 j a b c).resolve_left c'
        rw [sliceV_out c', sliceV_out c', sliceV_out o]; ring
    · have c' : s + (j : ZMod n) + 1 ∉ R := fun h => c (h2 j a b h)
      rw [sliceV_out c, sliceV_out c, sliceW_out c, sliceW_out c, sliceV_out c', sliceV_out c']
  set a := Real.exp (-(β / 2) * sActionG G (sliceV U s))
  set a' := Real.exp (-(β / 2) * sActionG G (sliceV (gl (at_ A) U V) s))
  set b := Real.exp (β / 2 * sActionG G (sliceV U (s + (D : ZMod n))))
  set b' := Real.exp (β / 2 * sActionG G (sliceV V (s + (D : ZMod n))))
  linear_combination (a * b * (a' * b')) * p

lemma ratio {Z o1 o2 o3 o4 k1 k2 k3 k4 δ : ℝ} (hZ : 0 < Z) (h3 : 0 < o3) (h4 : 0 < o4) (o : o1 * o2 = o3 * o4)
    (f : |k1 * k2 - k3 * k4| ≤ δ * (k3 * k4)) : |o1 * k1 / Z * (o2 * k2 / Z) - o3 * k3 / Z * (o4 * k4 / Z)| ≤ δ * (o3 * k3 / Z * (o4 * k4 / Z)) := by
  have c : 0 < o3 * o4 / (Z * Z) := by positivity
  have e1 : o1 * k1 / Z * (o2 * k2 / Z) - o3 * k3 / Z * (o4 * k4 / Z) = o3 * o4 / (Z * Z) * (k1 * k2 - k3 * k4) := by
    have : o1 * k1 / Z * (o2 * k2 / Z) = (o1 * o2) * (k1 * k2) / (Z * Z) := by field_simp
    rw [this, o]; field_simp
  have e2 : δ * (o3 * k3 / Z * (o4 * k4 / Z)) = o3 * o4 / (Z * Z) * (δ * (k3 * k4)) := by field_simp
  rw [e1, e2, abs_mul, abs_of_pos c]
  exact mul_le_mul_of_nonneg_left f c.le

/-- **The later halves of two configurations can be exchanged** at a small cost, if the kernel forgets. -/
lemma cross (hβ : 0 ≤ β) (s : ZMod n) {M : ℕ} (hM : M + 1 < n) {A R : Set (ZMod n)} (RA : R ⊆ A) (h0 : s ∉ R) (hD : s + ((M + 1 : ℕ) : ZMod n) ∈ R)
    (h1 : ∀ j : ℕ, M + 1 ≤ j → j < n → s + (j : ZMod n) ∈ R → s + (j : ZMod n) + 1 ∈ R ∨ s + (j : ZMod n) + 1 ∉ A)
    (h2 : ∀ j : ℕ, M + 1 ≤ j → j < n → s + (j : ZMod n) + 1 ∈ R → s + (j : ZMod n) ∈ R) {δ : ℝ}
    (forget : ∀ x y x' y' : SConfigG G S, |kpowG G β M (x, y) * kpowG G β M (x', y') - kpowG G β M (x, y') * kpowG G β M (x', y)| ≤
      δ * (kpowG G β M (x, y') * kpowG G β M (x', y))) (U V : GaugeConfig G (RTorus n S)) :
    let t := T (haarG G) (inside (n := n) (S := S) s (M + 1)) (dens G n S β)
    |t U * t (gl (at_ A) U V) - t (gl (at_ R) U V) * t (gl (at_ R) (gl (at_ A) U V) U)| ≤ δ * (t (gl (at_ R) U V) * t (gl (at_ R) (gl (at_ A) U V) U)) := by
  intro t
  have Z0 : 0 < partitionG G (Site := RTorus n S) β := partition_pos hβ
  simp only [t, T_dens hβ s hM]
  rw [sliceV_out h0, sliceV_out h0, sliceV_in hD, sliceV_in hD, sliceV_in (RA hD) U V]
  exact ratio Z0 (outer_pos _ _ _) (outer_pos _ _ _) (outer_swap s RA h0 hD h1 h2 U V) (forget _ _ _ _)

section Geometry
variable {q D : ℕ} [NeZero q]

lemma near_iff (h k : ℤ) : near h ((k : ℤ) : ZMod n) ↔ ∃ c : ℤ, |k - n * c| ≤ h := by
  constructor
  · rintro ⟨j, hj, e⟩
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub j k n).1 e.symm
    exact ⟨c, by rw [← hc]; simpa using hj⟩
  · rintro ⟨c, hc⟩
    exact ⟨k - n * c, hc, by push_cast; simp⟩

/-- The middle of row `b`. -/
def cen (q D n : ℕ) (b : ZMod q) : ZMod n := ((b.val * 3 * D : ℕ) : ZMod n)

lemma cen_succ (hn : n = q * 3 * D) (b : ZMod q) : cen q D n (b + 1) = cen q D n b + ((3 * D : ℕ) : ZMod n) := by
  have h : (b + 1).val = (b.val + 1) % q := by rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have h2 := Nat.mod_add_div (b.val + 1) q
  rw [← h] at h2
  unfold cen
  have h3 : (b + 1).val * 3 * D + n * ((b.val + 1) / q) = b.val * 3 * D + 3 * D := by
    rw [hn]
    calc _ = ((b + 1).val + q * ((b.val + 1) / q)) * 3 * D := by ring
      _ = _ := by rw [h2]; ring
  have := congrArg (Nat.cast : ℕ → ZMod n) h3
  rw [Nat.cast_add, Nat.cast_mul n, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_add] at this
  exact this

/-- The times of row `b`. -/
def rowT (q D n : ℕ) (b : ZMod q) : Set (ZMod n) := {t | near ((2 * D : ℕ) : ℤ) (t - cen q D n b)}

lemma left_iff (hn : n = q * 3 * D) (hq : 4 ≤ q) (b : ZMod q) (t : ZMod n) :
    t ∈ rowT q D n b ↔ (t - (cen q D n b + (D : ZMod n))).val ≤ D ∨ n ≤ (t - (cen q D n b + (D : ZMod n))).val + 3 * D := by
  set τ := (t - (cen q D n b + (D : ZMod n))).val with hτ
  have τn : τ < n := ZMod.val_lt _
  have big : 12 * D ≤ n := by rw [hn]; nlinarith
  have e : t - cen q D n b = (((τ + D : ℕ) : ℤ) : ZMod n) := by
    push_cast; rw [hτ, ZMod.natCast_zmod_val]; ring
  show near _ _ ↔ _
  rw [e, near_iff]
  have n0 : (0 : ℤ) ≤ n := by positivity
  constructor
  · rintro ⟨c, hc⟩
    have ⟨a1, a2⟩ := abs_le.1 hc
    push_cast at a1 a2
    rcases lt_trichotomy c 0 with h | h | h
    · have : (n : ℤ) * c ≤ -n := by nlinarith
      omega
    · subst h; left; rw [mul_zero] at a1 a2; omega
    · have : (n : ℤ) ≤ n * c := by nlinarith
      right; omega
  · rintro (h | h)
    · exact ⟨0, by rw [mul_zero, abs_le]; push_cast; omega⟩
    · exact ⟨1, by rw [mul_one, abs_le]; push_cast; omega⟩

lemma right_iff (hn : n = q * 3 * D) (hq : 4 ≤ q) (b : ZMod q) (t : ZMod n) :
    t ∈ rowT q D n (b + 1) ↔ (t - (cen q D n b + (D : ZMod n))).val ≤ 4 * D := by
  set τ := (t - (cen q D n b + (D : ZMod n))).val with hτ
  have τn : τ < n := ZMod.val_lt _
  have big : 12 * D ≤ n := by rw [hn]; nlinarith
  have e : t - cen q D n (b + 1) = (((τ : ℤ) - 2 * D : ℤ) : ZMod n) := by
    rw [cen_succ hn]; push_cast; rw [hτ, ZMod.natCast_zmod_val]; ring
  show near _ _ ↔ _
  rw [e, near_iff]
  have n0 : (0 : ℤ) ≤ n := by positivity
  constructor
  · rintro ⟨c, hc⟩
    have ⟨a1, a2⟩ := abs_le.1 hc
    push_cast at a1 a2
    rcases lt_trichotomy c 0 with h | h | h
    · have : (n : ℤ) * c ≤ -n := by nlinarith
      omega
    · subst h; rw [mul_zero] at a1 a2; omega
    · have : (n : ℤ) ≤ n * c := by nlinarith
      omega
  · intro h
    exact ⟨0, by rw [mul_zero, abs_le]; push_cast; omega⟩

/-- Rows that are not neighbours are far apart. -/
lemma apart (hn : n = q * 3 * D) (hD : 2 ≤ D) {b v : ZMod q} (h0 : b ≠ v) (h1 : v ≠ b + 1) (h2 : b ≠ v + 1) :
    ¬ near ((4 * D + 1 : ℕ) : ℤ) (cen q D n v - cen q D n b) := by
  have e : cen q D n v - cen q D n b = (((v.val * 3 * D : ℕ) - (b.val * 3 * D : ℕ) : ℤ) : ZMod n) := by unfold cen; push_cast; ring
  rw [e, near_iff]
  rintro ⟨c, hc⟩
  set z : ℤ := (v.val : ℤ) - b.val - q * c with hz
  have e2 : (((v.val * 3 * D : ℕ) - (b.val * 3 * D : ℕ) : ℤ) - n * c) = 3 * D * z := by rw [hn, hz]; push_cast; ring
  have ⟨a1, a2⟩ := abs_le.1 (e2 ▸ hc)
  push_cast at a1 a2
  have D2 : (2 : ℤ) ≤ D := by exact_mod_cast hD
  have z1 : z ≤ 1 := by by_contra h; have : 2 ≤ z := by omega
                        nlinarith
  have z2 : -1 ≤ z := by by_contra h; have : z ≤ -2 := by omega
                         nlinarith
  have ev : v = b + (z : ZMod q) := by
    rw [hz]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
  have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases this with h | h | h <;> rw [h] at ev
  · exact h2 (by rw [ev]; push_cast; ring)
  · exact h0 (by rw [ev]; simp)
  · exact h1 (by rw [ev]; simp)

/-- Each time lies in some row. -/
lemma cover (hn : n = q * 3 * D) (hD : 1 ≤ D) (t : ZMod n) : ∃ b, t ∈ rowT q D n b := by
  have D3 : 0 < 3 * D := by omega
  set k := t.val / (3 * D) with hk
  have h1 := Nat.div_add_mod t.val (3 * D)
  have h2 := Nat.mod_lt t.val D3
  have kq : k < q := by
    rw [hk, Nat.div_lt_iff_lt_mul D3, ← mul_assoc, ← hn]; exact ZMod.val_lt t
  have c0 : cen q D n (k : ZMod q) = ((k * 3 * D : ℕ) : ZMod n) := by unfold cen; rw [ZMod.val_natCast_of_lt kq]
  have t0 : t = ((k * 3 * D : ℕ) : ZMod n) + ((t.val % (3 * D) : ℕ) : ZMod n) := by
    rw [← Nat.cast_add, show k * 3 * D + t.val % (3 * D) = t.val by rw [show k * 3 * D = 3 * D * k by ring]; exact h1, ZMod.natCast_zmod_val]
  set r := t.val % (3 * D)
  by_cases h : r ≤ 2 * D
  · refine ⟨(k : ZMod q), (r : ℤ), ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast h
    · rw [c0]; nth_rw 1 [t0]; push_cast; ring
  · refine ⟨(k : ZMod q) + 1, (r : ℤ) - 3 * D, ?_, ?_⟩
    · rw [abs_le]; push_cast; omega
    · rw [cen_succ hn, c0]; nth_rw 1 [t0]; push_cast; ring

end Geometry

/-- **A kernel that forgets gives the row inequality**, for every length in time. -/
theorem rows_of_forget (hβ : 0 ≤ β) {M q : ℕ} [NeZero q] (hq : 4 ≤ q) (hM : 1 ≤ M)
    (forget : ∀ x y x' y' : SConfigG G S, |kpowG G β M (x, y) * kpowG G β M (x', y') - kpowG G β M (x, y') * kpowG G β M (x', y)| ≤
      1 / 4 * (kpowG G β M (x, y') * kpowG G β M (x', y))) (hn : n = q * 3 * (M + 1)) : RowVariance (q * 3) (M + 1) G n S β 2 4 := by
  classical
  intro F F' hF'
  set D := M + 1 with hD
  have := isProbabilityMeasure_ymMeasure (G := G) (Site := RTorus n S) hβ
  have big : 12 * D ≤ n := by rw [hn]; nlinarith
  let c : ZMod q → ZMod (q * 3) := fun b => ((b.val * 3 : ℕ) : ZMod (q * 3))
  have cv : ∀ b, (c b).val = b.val * 3 := fun b => ZMod.val_natCast_of_lt (by have := ZMod.val_lt b; omega)
  have ci : Function.Injective c := fun a b h => ZMod.val_injective q (by have := congrArg ZMod.val h; rw [cv, cv] at this; omega)
  have rT : ∀ b, row (n := n) (S := S) D 2 (c b) = at_ (rowT q D n b) := fun b => by
    ext e
    change near _ _ ↔ near _ _
    rw [cv]; rfl
  have key := Chain.variance (haarG G) (ymMeasureG G (Site := RTorus n S) β) (dens G n S β) (fun U => div_pos (Real.exp_pos _) (partition_pos hβ)) (law_int hβ)
    (fun b => row D 2 (c b)) (fun b => wide D 2 (c b)) (fun b => wt β (row D 2 (c b))) (fun b => rest β (row D 2 (c b))) (fun b U => Real.exp_pos _)
    (fun b => wt_dep D β 2 (c b)) (fun b => rest_dep β _) (fun b F => law_split hβ _ F)
    (fun e => by
      obtain ⟨b, hb⟩ := cover hn (by omega) e.site.1
      exact ⟨b, by rw [rT]; exact hb⟩) (δ := 1 / 4) (by norm_num) le_rfl
    (fun b v h0 h1 h2 h => by
      have gen : ∀ x y : ZMod q, ∀ e : Link (RTorus n S), e ∈ wide (n := n) (S := S) D 2 (c x) → e ∈ row (n := n) (S := S) D 2 (c y) →
          near ((4 * D + 1 : ℕ) : ℤ) (cen q D n y - cen q D n x) := fun x y e ha hb => by
        have a1 : near ((2 * D : ℕ) + 1 : ℤ) (e.site.1 - (((c x).val * D : ℕ) : ZMod n)) := ha
        have a2 : near ((2 * D : ℕ) : ℤ) (e.site.1 - (((c y).val * D : ℕ) : ZMod n)) := hb
        rw [cv] at a1 a2
        have a3 := a1.add a2.neg
        rw [show e.site.1 - ((x.val * 3 * D : ℕ) : ZMod n) + -(e.site.1 - ((y.val * 3 * D : ℕ) : ZMod n)) = cen q D n y - cen q D n x by unfold cen; ring] at a3
        exact a3.mono (by push_cast; linarith)
      rcases h with ⟨e, ha, hb⟩ | ⟨e, ha, hb⟩
      · exact apart hn (by omega) h0 h1 h2 (gen b v e ha hb)
      · exact apart hn (by omega) (Ne.symm h0) h2 h1 (gen v b e ha hb))
    (fun b f => by
      set s : ZMod n := cen q D n b + (D : ZMod n) with hs
      let R : Set (ZMod n) := {t | D ≤ (t - s).val ∧ (t - s).val ≤ 4 * D}
      let A : Set (ZMod n) := rowT q D n b ∪ rowT q D n (b + 1)
      have un : row (n := n) (S := S) D 2 (c b) ∪ row D 2 (c (b + 1)) = at_ A := by rw [rT, rT]; rfl
      have L : ∀ t, t ∈ rowT q D n b ↔ (t - s).val ≤ D ∨ n ≤ (t - s).val + 3 * D := left_iff hn hq b
      have Rr : ∀ t, t ∈ rowT q D n (b + 1) ↔ (t - s).val ≤ 4 * D := right_iff hn hq b
      have RA : R ⊆ A := fun t ht => Or.inr ((Rr t).2 ht.2)
      have vs : ∀ j : ℕ, j < n → (s + (j : ZMod n) - s).val = j := fun j hj => val_from s hj
      have succ : ∀ j : ℕ, j + 1 < n → (s + (j : ZMod n) + 1 - s).val = j + 1 := fun j hj => by
        rw [show s + (j : ZMod n) + 1 = s + ((j + 1 : ℕ) : ZMod n) by push_cast; ring]; exact vs _ hj
      have last : ∀ j : ℕ, j + 1 = n → (s + (j : ZMod n) + 1 - s).val = 0 := fun j hj => by
        rw [show s + (j : ZMod n) + 1 - s = ((j + 1 : ℕ) : ZMod n) by push_cast; ring, hj, ZMod.natCast_self, ZMod.val_zero]
      refine Chain.pair (haarG G) (fun b => row D 2 (c b)) (fun b => wt β (row D 2 (c b))) (fun b => rest β (row D 2 (c b))) (fun b U => Real.exp_pos _)
        (fun b => rest_dep β _) (ymMeasureG G (Site := RTorus n S) β) (fun b F => law_split hβ _ F) (dens G n S β) (fun U => div_pos (Real.exp_pos _) (partition_pos hβ)) (law_int hβ)
        b (b + 1) (C := inside s D) (R := at_ R) ?_ ?_ ?_ (by norm_num) (by norm_num) ?_ f
      · rintro e ⟨h1, -⟩
        simp only [rT]
        exact ⟨(L _).2 (Or.inl h1.le), (Rr _).2 (by omega)⟩
      · simp only [rT]; exact fun e he => (Rr _).2 he.2
      · simp only [rT]
        rintro e ⟨h1, h2⟩
        refine ⟨?_, (Rr _).1 h1⟩
        by_contra h
        exact h2 ((L _).2 (Or.inl (by omega)))
      · simp only [un]
        refine cross hβ s (M := M) (by omega) RA (fun h => ?_) ?_ (fun j h1 h2 h3 => ?_) (fun j h1 h2 h3 => ?_) forget
        · have := h.1; rw [sub_self, ZMod.val_zero] at this; omega
        · refine ⟨?_, ?_⟩ <;> rw [vs (M + 1) (by omega)] <;> omega
        · have a := h3.2
          rw [vs j h2] at a
          have v1 := succ j (by omega)
          by_cases h4 : j + 1 ≤ 4 * D
          · left; refine ⟨?_, ?_⟩ <;> rw [v1] <;> omega
          · right
            rintro (h5 | h5)
            · have := (L _).1 h5; rw [v1] at this; omega
            · have := (Rr _).1 h5; rw [v1] at this; omega
        · obtain ⟨a, a'⟩ := h3
          rcases Nat.lt_or_ge (j + 1) n with h4 | h4
          · rw [succ j h4] at a a'
            refine ⟨?_, ?_⟩ <;> rw [vs j h2] <;> omega
          · rw [last j (by omega)] at a; omega)
    F (fun b => F' (c b)) (fun b => hF' (c b))
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← Finset.sum_image (s := Finset.univ) (g := c) (f := fun w => ∫ U, ‖F U - F' w U‖ ^ 2 ∂(ymMeasureG G (Site := RTorus n S) β)) fun a _ b _ h => ci h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun w _ _ => integral_nonneg fun U => sq_nonneg _

/-- The range of the energy of one time step. -/
def range (S : Fin 3 → ℕ) [∀ k, NeZero (S k)] (β : ℝ) : ℝ := β * (2 * Fintype.card (SPlaq S) + 2 * Fintype.card (SLink S))

lemma kmin_eq (β : ℝ) : kmin (S := S) β = Real.exp (-range S β) := by
  unfold kmin range; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- **The converse for gauge fields.** If all excited eigenvalues are at most `exp (-κ)` times the top one, the row inequality holds with the constant 4 for every block length `D` with
`4 E + 4 ≤ κ (D - 2)`, on infinitely many lengths in time. -/
theorem rows_of_gap {hβ : 0 ≤ β} (B : Basis G S hβ) {κ : ℝ} (gap : ∀ i, i ≠ B.j → B.μ i / B.μ B.j ≤ Real.exp (-κ)) {D : ℕ} [NeZero D] (h3 : 3 ≤ D)
    (hD : 4 * range S β + 4 ≤ κ * (D - 2)) : LongRows G S D β 2 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 2 + 1 := ⟨D - 3, by omega⟩
  have hn : Real.exp (-(κ * (m + 1))) ≤ kmin (S := S) β ^ 4 / 32 := by
    rw [kmin_eq, ← Real.exp_nat_mul, le_div_iff₀ (by norm_num)]
    have e4 : (32 : ℝ) ≤ Real.exp 4 := by
      have h1 := Real.exp_one_gt_d9
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (32 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    refine (mul_le_mul_of_nonneg_left e4 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast at hD ⊢
    linarith
  have f := Forget.forget B gap hn
  refine frequently_atTop.2 fun a => ⟨(a + 4) * 3 + 2, by omega, ?_⟩
  have tr : ∀ (p p' : ℕ) (_ : p = p') [NeZero p] [NeZero p'], RowVariance p' (m + 2 + 1) G (p' * (m + 2 + 1)) S β 2 4 → RowVariance p (m + 2 + 1) G (p * (m + 2 + 1)) S β 2 4 := by
    rintro p _ rfl _ _ h; exact h
  exact tr ((a + 4) * 3 + 2 + 1) ((a + 5) * 3) (by ring) (rows_of_forget hβ (q := a + 5) (by omega) (by omega) f rfl)

/-- **On each fixed lattice box the row inequality holds for long blocks**, without any assumption. Nothing is said about how long the blocks must be. -/
theorem rows_exist (hβ : 0 ≤ β) : ∃ (D : ℕ) (_ : NeZero D), LongRows G S D β 2 4 := by
  obtain ⟨B⟩ := exists_basis (G := G) (S := S) hβ
  obtain ⟨κ, k0, hk⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ i, i ≠ B.j → B.μ i / B.μ B.j ≤ Real.exp (-κ) := by
    have fin : {i | B.μ B.j ^ 2 / 4 ≤ B.μ i ^ (0 + 2)}.Finite := by
      have h := (B.sum 0).summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (show 0 < B.μ B.j ^ 2 / 4 by have := B.top; positivity))
      refine (Filter.eventually_cofinite.1 h).subset fun i hi => not_lt.2 hi
    have bd : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, i ≠ B.j → B.μ i / B.μ B.j ≤ r := by
      classical
      let s := fin.toFinset.erase B.j
      have small : ∀ i, i ∉ s → i ≠ B.j → B.μ i / B.μ B.j ≤ 1 / 2 := fun i hi hj => by
        have h1 : B.μ i ^ 2 < B.μ B.j ^ 2 / 4 := by
          by_contra h
          exact hi (Finset.mem_erase.2 ⟨hj, fin.mem_toFinset.2 (not_lt.1 h)⟩)
        rw [div_le_iff₀ B.top]
        have := B.nn i; have := B.top
        nlinarith
      rcases s.eq_empty_or_nonempty with h | h
      · exact ⟨1 / 2, by norm_num, by norm_num, fun i hi => small i (by rw [h]; exact Finset.notMem_empty i) hi⟩
      · obtain ⟨k, hks, hmax⟩ := s.exists_max_image (fun i => B.μ i / B.μ B.j) h
        refine ⟨max (1 / 2) (B.μ k / B.μ B.j), lt_max_of_lt_left (by norm_num), max_lt (by norm_num) ((div_lt_one B.top).2 (B.lt k (Finset.mem_erase.1 hks).1)), fun i hi => ?_⟩
        by_cases his : i ∈ s
        · exact (hmax i his).trans (le_max_right _ _)
        · exact (small i his hi).trans (le_max_left _ _)
    obtain ⟨r, r0, r1, hr⟩ := bd
    exact ⟨-Real.log r, neg_pos.2 (Real.log_neg r0 r1), fun i hi => by rw [neg_neg, Real.exp_log r0]; exact hr i hi⟩
  obtain ⟨m, hm⟩ := exists_nat_ge ((4 * range S β + 4) / κ)
  refine ⟨m + 3, inferInstance, rows_of_gap B hk (by omega) ?_⟩
  rw [div_le_iff₀ k0] at hm
  push_cast
  nlinarith

end YMGap.Wall
end
#print axioms YMGap.Wall.rows_of_gap
#print axioms YMGap.Wall.rows_exist

import HB114Faithful
import SPPoints
import SylWilson
import YMGap.Box
import YMGap.FiniteMass

/-! # One box at infinitely many meshes

José Cláudio da Silva Junior's bridge (MIT licence) from the box test to the mass gap and to one vacuum asks for a good box at every
sufficiently fine mesh. Every use of the box is followed by the limit in the mesh for one fixed period, and a limit satisfies a closed
inequality that holds infinitely often. So a good box at infinitely many meshes is enough, and the meshes may depend on the period.
That infinitely many meshes are enough is already in A. Çanlı's paper and Lean package of 23 December 2026, for a list of assumed properties of
the limit. Here it is for OpenAI's construction.
Sections 1 to 5 are his proofs with this change. -/

set_option autoImplicit false
noncomputable section

namespace YangMillsMassGap
open YangMills YangMills.Wilson Filter SeedPublic

/-- A good box at mesh `N` and period `p`. -/
def BoxOk {g : GaugeGroup} (C : WilsonFamily g) (ell : ℝ) (N p : ℕ) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ SeedAt g (C.beta N p) b 0.008 ∧ C.mesh N * b ≤ ell

/-- Good boxes at infinitely many periods and, for each of them, at infinitely many meshes. -/
structure OftenSeed {g : GaugeGroup} (C : WilsonFamily g) where
  ell : ℝ
  Pi : Set ℕ
  ell_pos : 0 < ell
  infinite : Pi.Infinite
  seed : ∀ p ∈ Pi, ∃ᶠ N in atTop, BoxOk C ell N p

end YangMillsMassGap

/-! ## 1. The gap of the box at one mesh -/

namespace MassGapBridge

open MeasureTheory Filter
open YangMills YangMills.Wilson
open YangMillsMassGap.PublicBridge

namespace TransferKernel

open YangMillsMassGap

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}

/-- **Pointwise spectral package from the seed data 𝐒.** -/
theorem transferKernel_of_seedData_often (hT : WilsonTrajectory B C) (S : OftenSeed C) {p : ℕ}
    (hp : p ∈ S.Pi) (hper : 2 * S.ell ≤ (C.period p).val) {N : ℕ} (hN : BoxOk C S.ell N p) :
    KernelPackage hT S.ell N p := by
  classical
  obtain ⟨b₀, hb2, ⟨h0, h1, h2, h3⟩, hmesh⟩ := hN
  set n := SeedPublic.side C N p with hn_def
  have hβ := (SeedPublic.beta_pos hT N p).le
  have hn : 2 * b₀ ≤ n := SeedPublic.two_mul_le_side C hper hmesh
  -- the eigenbasis of the actual operator
  obtain ⟨ι, b, μ, j0, hb, hμ0, hmax, hj0, hpos, htr⟩ := wilson_eigenbasis (g := g) n hβ
  have key : ∀ t, 2 ≤ t → HasSum (fun i => μ i ^ t) (R5.ZqG (toUGroup g) (C.beta N p) ![t, n, n, n]) :=
    fun t ht => (htr t ht).2
  obtain ⟨hrat, hsumm, k, -, hkn, -, hX⟩ := wilson_eigen_seed (g := g) hβ hb2 hn (show (0:ℝ) < 0.008 by norm_num) (le_refl (0.008:ℝ))
    h0 h1 h2 h3 μ j0 hμ0 hmax hpos key
  -- lattice units (as in `SeedPublic.lattice_gap`)
  have h78 : 0 < 78 * (0.008:ℝ) := by linarith [(show (0:ℝ) < 0.008 by norm_num)]
  have h78' : 78 * (0.008:ℝ) < 1 := by linarith [(le_refl (0.008:ℝ))]
  set m := -Real.log (78 * (0.008:ℝ)) with hm
  have hm0 : 0 ≤ m := by rw [hm, neg_nonneg]; exact (Real.log_neg h78 h78').le
  have hbpos : (0 : ℝ) < b₀ := by exact_mod_cast (show 0 < b₀ by omega)
  have hkey : C.mesh N / S.ell ≤ 1 / b₀ := by
    rw [div_le_div_iff₀ S.ell_pos hbpos]; linarith
  -- the only change: `δ ≤ 0.008` gives `gapTarget S.ell_* ≤ −log(78δ)/ℓ_*` (instead of `=`)
  have hgap : gapTarget S.ell ≤ m / S.ell := by
    rw [gapTarget]
    refine div_le_div_of_nonneg_right ?_ S.ell_pos.le
    rw [hm, neg_le_neg_iff]
    exact Real.log_le_log h78 (by linarith [(le_refl (0.008:ℝ))])
  set r := Real.exp (-(C.mesh N * gapTarget S.ell)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hratio : ∀ j, j ≠ j0 → μ j / μ j0 ≤ r := by
    intro j hj
    have hpow := hrat j hj
    have hle : μ j / μ j0 ≤ Real.exp (-m / b₀) := by
      by_contra hlt
      push Not at hlt
      have : Real.exp (-m / b₀) ^ b₀ < (μ j / μ j0) ^ b₀ :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by omega)
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hbpos.ne', hm, neg_neg,
        Real.exp_log h78] at this
      linarith
    refine hle.trans (Real.exp_le_exp.2 ?_)
    have hmesh0 : 0 ≤ C.mesh N := by
      unfold WilsonFamily.mesh; positivity
    have hg := mul_le_mul_of_nonneg_left hgap hmesh0
    have : C.mesh N * (m / S.ell) ≤ m / b₀ := by
      have := mul_le_mul_of_nonneg_left hkey hm0
      calc C.mesh N * (m / S.ell) = m * (C.mesh N / S.ell) := by ring
        _ ≤ m * (1 / b₀) := this
        _ = m / b₀ := by ring
    linarith [show -m / (b₀ : ℝ) = -(m / b₀) by ring]
  have hr1 : r < 1 := by
    -- the ratio bound `(μⱼ/μ_{j0})^{b₀} ≤ 78δ < 1` is what is used for simplicity;
    -- here `r < 1` follows from `a_N · gapTarget S.ell > 0`.
    rw [hr, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
    have hmesh_pos : 0 < C.mesh N := by
      unfold WilsonFamily.mesh
      have : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
      positivity
    have hgt : 0 < gapTarget S.ell := gapTarget_pos S.ell_pos
    exact mul_pos hmesh_pos hgt
  have hTs : (transferAt hT N p).IsSymmetric := R5.transferOp_isSymmetric _
  have hnT : ‖transferAt hT N p‖ = μ j0 := hj0.symm
  have hK : kernelAt hT N p = normalize (transferAt hT N p) (μ j0) := by
    rw [kernelAt, normalizedTransfer, ← hnT]; rfl
  -- traces
  have hZ : partition g C.haar (C.beta N p) (cube (cubeSide C N p)) =
      R5.ZqG (toUGroup g) (C.beta N p) ![n, n, n, n] := partition_cubeSide C N p _
  have hn2 : 2 ≤ n := by omega
  have hXbound : RPrime.X (R5.exRatio μ j0) n ≤
      (1 / 39) * Real.exp (-(gapTarget S.ell * (C.period p).val)) := by
    have h := hX n hkn
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    have hE := SeedPublic.mesh_mul_side C N p
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : (m / S.ell) * (C.period p).val ≤ m * n / b₀ := by
      rw [← hE]
      have := mul_le_mul_of_nonneg_left hkey (mul_nonneg hm0 hn0)
      calc m / S.ell * (C.mesh N * n) = m * n * (C.mesh N / S.ell) := by ring
        _ ≤ m * n * (1 / b₀) := this
        _ = m * n / b₀ := by ring
    have e : -(-Real.log (78 * (0.008:ℝ))) * (n : ℝ) / b₀ = -(m * n / b₀) := by rw [hm]; ring
    rw [e]
    have hP0 : (0 : ℝ) ≤ (C.period p).val := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hgap hP0
    linarith
  have hX0 : 0 ≤ RPrime.X (R5.exRatio μ j0) n := by
    unfold RPrime.X
    refine tsum_nonneg fun j => pow_nonneg ?_ _
    unfold R5.exRatio; split_ifs
    · exact le_rfl
    · exact div_nonneg (hμ0 j) hpos.le
  have hratsum : HasSum (fun i => (μ i / μ j0) ^ n) (1 + RPrime.X (R5.exRatio μ j0) n) :=
    hasSum_ratio_pow hpos (by omega) (hsumm n hn2)
  have hdiv : HasSum (fun i => (μ i / μ j0) ^ n)
      (R5.ZqG (toUGroup g) (C.beta N p) ![n, n, n, n] / μ j0 ^ n) := by
    have := (key n hn2).div_const (μ j0 ^ n)
    simpa only [div_pow] using this
  have hquot : partition g C.haar (C.beta N p) (cube (cubeSide C N p)) /
      ‖transferAt hT N p‖ ^ n = 1 + RPrime.X (R5.exRatio μ j0) n := by
    rw [hZ, hnT]
    exact hdiv.unique hratsum
  refine ⟨R5.transferOp_isPositive _, R5.transferOp_isCompactOperator _, by rw [hnT]; exact hpos,
    ι, b, μ, j0, hb, fun i => ⟨hμ0 i, hmax i⟩, hj0, b.orthonormal.1 j0, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hK]; exact normalize_top b hb hpos
  · intro v hv
    rw [hK] at hv
    exact normalize_fixed_eq b hTs hb hr1 hratio hv
  · intro v hv
    rw [hK]; exact normalize_orth b hTs hb hv
  · intro v hv
    rw [hK]; exact norm_normalize_le b hTs hb hμ0 hpos hr0 hratio hv
  · rw [hK]; exact opNorm_normalize_orth_le b hTs hb hμ0 hpos hr0 hratio
  · rw [hZ]; exact (htr n hn2).1
  · rw [hquot, hK]
    exact hasSum_trace_normalize_pow b hb (μ j0) n hratsum
  · rw [hquot]; linarith
  · rw [hquot]; linarith

end TransferKernel

end MassGapBridge

/-! ## 2. One mesh -/

namespace HB097

section SeedDataX

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab
  MassGapBridge.Replica MassGapBridge.TransferKernel YangMillsMassGap.R5 HB092 R4C YangMills.Wilson

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g} {m : ℕ}

open Classical in
set_option maxHeartbeats 4000000 in
theorem smear_phi_seedData_X_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C) {p : ℕ}
    (hpS : p ∈ Sd.Pi) (hper : 2 * Sd.ell ≤ (C.period p).val) (D : Wilson.WilsonData B C) (hreg : WilsonRegularity C)
    (st : C.Token → Finset (Axis → ℤ))
    (hst : ∀ (v : C.Token) (N p : ℕ) (x : Site (C.period p * C.denominator N)),
      PublicLocal g _ ((st v).image fun z =>
        (fun i => (z i : ZMod (C.period p * C.denominator N).val)) + x) (C.insertion N p v x))
    (labL labR : Fin (m + 1) → C.Token)
    (hlab : ∀ i, labL i = D.starToken (labR (Fin.rev i))) (k : ℕ)
    (hkL : ∀ i, ∀ z ∈ st (labL i), |z timeAxis| ≤ (k : ℤ))
    (hkR : ∀ j, ∀ z ∈ st (labR j), |z timeAxis| ≤ (k : ℤ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (F : Points (m + 1 + (m + 1)) → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) (f : Fin (m + 1 + (m + 1)) → TestFunction)
    (hFf : F = tensorTest f)
    (hf : ∀ i, f (Fin.castAdd (m + 1) i) = conjugateTest (f (Fin.natAdd (m + 1) (Fin.rev i))))
    {ε R : ℝ} (hε : 0 < ε) (hb : ∀ σ ∈ tsupport G, ∀ j, ε ≤ σ j ∧ σ j ≤ R) :
    ∀ᶠ N : ℕ in atTop, BoxOk C Sd.ell N p →
      ∀ (hβ : 0 ≤ C.beta N p) {M1 m₀ r₀ K0 S : ℕ} (hr₀ : 1 ≤ r₀)
      (hl : C.period p * C.denominator N = lw r₀ (M1 + ((m₀ + (M1 + 1)) + 1)))
      (hsym : 2 * K0 = 2 * M1 + m₀ + 3)
      (hK0 : R * ((C.denominator N : ℕ) : ℝ) + k ≤ K0)
      (hM1 : (K0 : ℝ) + k ≤ M1 + 1 + ε * ((C.denominator N : ℕ) : ℝ))
      (hm0 : ((M1 + m₀ + 2 + k : ℕ) : ℝ) ≤ K0 + ε * ((C.denominator N : ℕ) : ℝ))
      (hup : (K0 : ℝ) + R * ((C.denominator N : ℕ) : ℝ) + k ≤ ((2 * M1 + m₀ + 3 : ℕ) : ℝ))
      (hwrap : 2 * ((R + S) * ((C.denominator N : ℕ) : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ))
      (hS : S * C.denominator N < r₀),
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (SliceSpace g (C.period p * C.denominator N).val))
      (lam : ι → ℝ) (j0 : ι)
      (X : SliceSpace g (C.period p * C.denominator N).val →L[ℂ]
        SliceSpace g (C.period p * C.denominator N).val),
      (∀ i, normalizedTransfer g (C.period p * C.denominator N).val hβ (b i) = (lam i : ℂ) • b i) ∧
      lam j0 = 1 ∧ Spec lam ∧
      (∀ (KR : ℝ) (hKR : ∀ V, ‖sobs C N p labR (fun x => psiR G f 0 (fun i => C.place N p (x i)))
            (tvecP _ (r₀ + K0)) V‖ ≤ KR),
        X = Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p labR
            (fun x => psiR G f 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (m₀ + 1))) (m := M1)) (fun _ => hKR _)) ∧
      (∀ s : ℕ, s ≤ S → ∀ hs : (0 : ℝ) ≤ s,
        C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs) =
          (C.mesh N : ℂ) ^ (4 * (m + 1 + (m + 1))) *
            ((T1 b X lam (m₀ + 1 + s * C.denominator N) (r₀ + 1 - s * C.denominator N) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) : ℝ) : ℂ)) ∧
      (∀ s t : ℕ, 1 ≤ s → s ≤ t → t ≤ S →
          ∀ (hs : (0 : ℝ) ≤ s) (ht : (0 : ℝ) ≤ t) (h1 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ)),
            (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc hs)).re -
                (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc ht)).re ≤
              Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) *
                  (C.smear N p (Fin.append labL labR) (phiTestS G F hG hGc hGg hF hFc h1)).re +
                C.mesh N ^ (4 * (m + 1 + (m + 1))) *
                  ((∑' q, thPart b lam X j0 (m₀ + 1 + C.denominator N)
                      (r₀ + 1 - C.denominator N) q) /
                    Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)))) ∧
      0 ≤ Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1 ∧
      Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1 ≤
        (1 / 39) * Real.exp (-(gapTarget Sd.ell * ((C.period p : ℕ+) : ℕ))) ∧
      (1 ≤ S → ∀ l uA vA : ℕ, 2 * (r₀ + 1 - C.denominator N) = l + (uA + vA) →
        2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1) ≤ l → 2 ≤ uA →
        C.mesh N ^ (4 * (m + 1 + (m + 1))) *
            ((∑' q, thPart b lam X j0 (m₀ + 1 + C.denominator N) (r₀ + 1 - C.denominator N) q) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1))) ≤
          √((Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1)) - 1) *
            ((C.mesh N ^ (4 * (m + 1 + (m + 1)))) ^ 2 * (∑' i, lam i ^ uA *
              RCLike.re (inner ℂ ((ContinuousLinearMap.adjoint X *
                  normalizedTransfer g (C.period p * C.denominator N).val hβ ^
                    (m₀ + 1 + C.denominator N) * X) (b i))
                ((normalizedTransfer g (C.period p * C.denominator N).val hβ ^ vA)
                  ((ContinuousLinearMap.adjoint X *
                    normalizedTransfer g (C.period p * C.denominator N).val hβ ^
                      (m₀ + 1 + C.denominator N) * X) (b i))))) /
              Zs lam (2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1))))) := by
  have hOS := smear_phi_one_sided_X D hreg st hst labL labR hlab k hkL hkR G hG hGc hGg F hF hFc f
    hFf hf hε hb
  filter_upwards [hOS] with N hN hN0
  have hKP := TransferKernel.transferKernel_of_seedData_often hT Sd hpS hper hN0
  intro hβ M1 m₀ r₀ K0 S hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  obtain ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, hfam, hone⟩ :=
    hN p hβ hr₀ hl hsym hK0 hM1 hm0 hup hwrap hS
  have hLv : (C.period p * C.denominator N).val = r₀ + (M1 + ((m₀ + (M1 + 1)) + 1) + 2) :=
    congrArg PNat.val hl
  have hside : SeedPublic.side C N p = (C.period p * C.denominator N).val := rfl
  have hidx : 2 * (M1 + 1) + (m₀ + 1) + (r₀ + 1) = SeedPublic.side C N p := by
    rw [hside, hLv]; ring
  have hK' : ∀ i, kernelAt hT N p (b i) = (lam i : ℂ) • b i := hK
  have hgap := gap_of_package hT hKP b lam hK' h1
  have hZ := Zs_side_of_package hT hKP (by rw [← hidx]; omega) b lam hK'
  have hDpos : (0 : ℝ) < ((C.denominator N : ℕ) : ℝ) := by exact_mod_cast (C.denominator N).pos
  have hmesh : 0 < C.mesh N := by
    have h := HB093.mesh_mul_den (C := C) N
    rcases lt_or_ge 0 (C.mesh N) with hc | hc
    · exact hc
    · have : C.mesh N * ((C.denominator N).val : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc hDpos.le
      linarith
  have hsK : (normalizedTransfer g (C.period p * C.denominator N).val hβ).IsSymmetric :=
    normalize_isSymmetric (YangMillsMassGap.R5.transferOp_isSymmetric hβ) _
  refine ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, hfam, fun s t hs1 hst htS hs ht h1' => ?_, ?_, ?_, ?_⟩
  · have h := hone _ (Real.exp_pos _).le hgap s t hs1 hst htS hs ht h1'
    have e : (((s - 1 : ℕ)) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
    rw [HB093.pow_rate_nat, e] at h
    exact h
  · rw [hidx]; exact hZ.1
  · rw [hidx]; exact hZ.2
  · intro hS1 l uA vA hA2 hnl huA
    have hD : C.denominator N * 1 ≤ C.denominator N * S := Nat.mul_le_mul_left _ hS1
    have hv1 : 2 ≤ r₀ + 1 - C.denominator N := by
      have : S * C.denominator N = C.denominator N * S := Nat.mul_comm _ _
      omega
    exact thermal_ref_normalized b hlam hsK hK X h1 (u1 := m₀ + 1 + C.denominator N) hv1 hA2
      (by omega) hnl huA (pow_nonneg hmesh.le _)

end SeedDataX

/-! ## 3. The limits -/

section OftenLimit

open Complex MeasureTheory Filter Topology Set YangMills YangMills.Hierarchy YangMillsMassGap
  MassGapBridge.Tube MassGapBridge.Euclid MassGapBridge Real ScratchR4 ScratchR4E R4C R4H R4P R4V
  R4F R4G R4D R4Final R4Min R4Min.HB088 YangMills.Wilson HB08 HB092

/-- **`ordered_le_often`.** -/
theorem ordered_le_often {a : ℕ → ℕ → ℂ} {row : ℕ → ℂ} {L : ℂ} {B : ℝ}
    (h1 : ∀ᶠ k in atTop, Tendsto (a k) atTop (𝓝 (row k))) (h2 : Tendsto row atTop (𝓝 L))
    (hb : ∀ᶠ k in atTop, ∃ᶠ N in atTop, (a k N).re ≤ B) : L.re ≤ B := by
  have hrow : ∀ᶠ k in atTop, (row k).re ≤ B := by
    filter_upwards [h1, hb] with k hk hbk
    exact le_of_tendsto_of_frequently ((Complex.continuous_re.tendsto _).comp hk) hbk
  exact le_of_tendsto ((Complex.continuous_re.tendsto _).comp h2) hrow

/-- **One-sided absorption.** -/
theorem absorb_one_sided_often {a b : ℕ → ℕ → ℂ} {Th : ℕ → ℕ → ℝ} {row : ℕ → ℂ} {J1 : ℂ} {Δ s : ℝ}
    (hb1 : ∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (row k))) (hb2 : Tendsto row atTop (𝓝 J1))
    (hsplit : ∀ᶠ k in atTop, ∃ᶠ N in atTop,
      (a k N).re ≤ Real.exp (-(Δ * (s - 1))) * ‖b k N‖ + Th k N)
    (hth : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ᶠ N in atTop,
      (a k N).re ≤ (Real.exp Δ * (‖J1‖ + 1)) * Real.exp (-(Δ * s)) + ε := by
  intro ε hε
  have hbd := HB091.eventually_norm_le_of_doubleLimit hb1 hb2
  have hexp : Real.exp (-(Δ * (s - 1))) = Real.exp Δ * Real.exp (-(Δ * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  filter_upwards [hsplit, hth ε hε, hbd] with k h1 h2 h3
  refine (h1.and_eventually (h2.and h3)).mono ?_
  rintro N ⟨n1, n2, n3⟩
  have he : 0 ≤ Real.exp (-(Δ * (s - 1))) := (Real.exp_pos _).le
  calc (a k N).re ≤ Real.exp (-(Δ * (s - 1))) * ‖b k N‖ + Th k N := n1
    _ ≤ Real.exp (-(Δ * (s - 1))) * (‖J1‖ + 1) + ε :=
        add_le_add (mul_le_mul_of_nonneg_left n3 he) n2
    _ = (Real.exp Δ * (‖J1‖ + 1)) * Real.exp (-(Δ * s)) + ε := by rw [hexp]; ring

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

/-- **One-sided feed ⇒ `ContOSDecayMinNat`.** For every paired word, the real part of the
difference of the φ_s smears (integer `s ≤ t`) is bounded by `e^{−Δ(s−1)}‖b‖ + Th`, with `b`
convergent in the ordered double limit and `Th → 0`. No norm bound is required. -/
theorem oneSided_phi_imp_minNat_often (L : ContinuumLimit lattice values volumes T) {Δ : ℝ}
    (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1)
    (hvt : ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m),
        ∃ (b : ℕ → ℕ → ℂ) (row : ℕ → ℂ) (J : ℂ),
          (∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (row k))) ∧ Tendsto row atTop (𝓝 J) ∧
          ∀ (s t : ℕ), 1 ≤ s → s ≤ t → ∃ Th : ℕ → ℕ → ℝ,
            (∀ᶠ k in atTop, ∃ᶠ N in atTop,
              (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
                  (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
                    (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg s))).re -
                (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
                  (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
                    (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg t))).re ≤
                Real.exp (-(Δ * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    ContOSDecayMinNat L.reconstruction Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  refine ⟨h, hh, hhc, hhpos, h1, fun w m hl hw G hG hGc hGg => ?_⟩
  obtain ⟨b, row, J, hb1, hb2, hd⟩ := hvt w m hl hw G hG hGc hGg
  refine ⟨Real.exp Δ * (‖J‖ + 1), fun s t hs hst => ?_⟩
  obtain ⟨Th, hsplit, hth⟩ := hd s t hs hst
  obtain ⟨r1, h11, h12⟩ := exists_doubleLimit L.smeared (tokR L.reconstruction lattice w hl)
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw)
      (Nat.cast_nonneg s))
  obtain ⟨r2, h21, h22⟩ := exists_doubleLimit L.smeared (tokR L.reconstruction lattice w hl)
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl) (hasCompactSupport_Fj w hl hw)
      (Nat.cast_nonneg t))
  have hsplit' : ∀ᶠ k in atTop, ∃ᶠ N in atTop,
      (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
          (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg s)) -
        C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
          (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg t))).re ≤
        Real.exp (-(Δ * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N :=
    hsplit.mono fun k hk => hk.mono fun N hN => by rw [Complex.sub_re]; exact hN
  have hab := absorb_one_sided_often hb1 hb2 hsplit' hth
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlim := ordered_le_often (row := fun k => r1 k - r2 k)
    (by filter_upwards [h11, h21] with k hk1 hk2; exact hk1.sub hk2) (h12.sub h22) (hab ε hε)
  rw [Jh_eq_integral_phi L P w hl hw h hh hhc h1 G hG hGc hGg s,
    Jh_eq_integral_phi L P w hl hw h hh hhc h1 G hG hGc hGg t, ← Complex.sub_re]
  exact hlim

/-- **Bridge from the one-sided feed.** -/
theorem bridge_oneSided_often (L : ContinuumLimit lattice values volumes T) {Δ : ℝ} (hΔ : 0 < Δ)
    (h : ℝ → ℂ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhpos : tsupport h ⊆ Ioi 0) (h1 : ∫ c, h c = 1)
    (hvt : ∀ (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
      (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
      (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
      (hGg : tsupport G ⊆ Good m),
        ∃ (b : ℕ → ℕ → ℂ) (row : ℕ → ℂ) (J : ℂ),
          (∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (row k))) ∧ Tendsto row atTop (𝓝 J) ∧
          ∀ (s t : ℕ), 1 ≤ s → s ≤ t → ∃ Th : ℕ → ℕ → ℝ,
            (∀ᶠ k in atTop, ∃ᶠ N in atTop,
              (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
                  (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
                    (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg s))).re -
                (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
                  (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
                    (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg t))).re ≤
                Real.exp (-(Δ * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε) :
    HasEnergyGapAt T.theory Δ ∧ HasMassGapAt T.theory Δ := by
  obtain ⟨P⟩ := L.vacuumSectors
  exact bridge_min_nat L.reconstruction L.fieldSpace P hΔ
    (oneSided_phi_imp_minNat_often L h hh hhc hhpos h1 hvt)

end OftenLimit

end HB097

/-! ## 4. The gap -/

namespace HB114

open MeasureTheory Filter Topology YangMills YangMills.Wilson YangMills.Hierarchy MassGapBridge
  MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab MassGapBridge.Replica
  MassGapBridge.TransferKernel HB097 HB092 YangMillsMassGap MassGapBridge.Tube MassGapBridge.Euclid
  ScratchR4 ScratchR4E R4C R4H R4P R4V R4F R4G R4D R4Final R4Min R4Min.HB088 HB08 Set

section FeedSeedData

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

set_option maxHeartbeats 8000000 in
/-- **Errata item 3 (feed)**: `feed_HB114` with `SeedData` pointwise on the chosen volumes. -/
theorem feed_seedData_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val) (L : ContinuumLimit lattice values volumes T)
    (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∃ (b : ℕ → ℕ → ℂ) (row : ℕ → ℂ) (J : ℂ),
      (∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (row k))) ∧ Tendsto row atTop (𝓝 J) ∧
      ∀ (s t : ℕ), 1 ≤ s → s ≤ t → ∃ Th : ℕ → ℕ → ℝ,
        (∀ᶠ k in atTop, ∃ᶠ N in atTop,
          (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
              (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
                (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg s))).re -
            (C.smear N (volumes k) (tokR L.reconstruction lattice w hl)
              (phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
                (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg t))).re ≤
            Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) * ‖b k N‖ + Th k N) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ N in atTop, Th k N ≤ ε := by
  classical
  have hreg := lattice.regular
  obtain ⟨st, hst, -⟩ := exists_slab_finiteMoment_translate.{0} g lattice hreg
  set lL := labL L.reconstruction lattice w hl with hlL
  set lR := labR L.reconstruction w hl with hlR
  have hlab : ∀ i, lL i = lattice.starToken (lR (Fin.rev i)) := fun i => rfl
  obtain ⟨kL, hkL⟩ := exists_radius st lL
  obtain ⟨kR, hkR⟩ := exists_radius st lR
  set kst := max kL kR with hkst
  have hkL' : ∀ i, ∀ z ∈ st (lL i), |z timeAxis| ≤ (kst : ℤ) := fun i z hz =>
    (hkL i z hz).trans (by exact_mod_cast le_max_left _ _)
  have hkR' : ∀ j, ∀ z ∈ st (lR j), |z timeAxis| ≤ (kst : ℤ) := fun j z hz =>
    (hkR j z hz).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨ε, R, hε, hεR, hb⟩ := exists_eps_R G hGc hGg
  have hR0 : 0 < R := lt_of_lt_of_le hε hεR
  set c : ℕ := ⌈2 * R⌉₊ + 2 with hcdef
  have hc2 : 2 * R + 2 ≤ (c : ℝ) := by
    rw [hcdef]; push_cast; linarith [Nat.le_ceil (2 * R)]
  have hc : 1 + 2 * R < (c : ℝ) := by linarith
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Fj w hl (T := T)) := contDiff_Fj w hl
  have hFc : HasCompactSupport (Fj w hl (T := T)) := hasCompactSupport_Fj w hl hw
  set Ψ := Psi G hG hGc hGg (Fj w hl (T := T)) hF hFc hε hb c hc with hΨ
  set tok := tokR L.reconstruction lattice w hl with htokdef
  have htok : Fin.append lL lR = tok := rfl
  obtain ⟨row, h11, h12⟩ := exists_doubleLimit L.smeared tok
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1))
  obtain ⟨rowΨ, hΨ1, hΨ2⟩ := exists_doubleLimit L.smeared (Fin.append tok tok) Ψ
  have hΨb := HB091.eventually_norm_le_of_doubleLimit hΨ1 hΨ2
  have hvol := converges_volumes_tendsto L.smeared (tok ⟨0, by omega⟩)
  have hPt : Tendsto (fun k => (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.tendsto_atTop.comp hvol)
  have hDt : Tendsto (fun N => ((C.denominator N : ℕ+) : ℕ)) atTop atTop :=
    C.denominatorStrict.tendsto_atTop
  refine ⟨fun k N => C.smear N (volumes k) tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1)),
    row, _, h11, h12, fun s t hs hst' => ?_⟩
  refine ⟨fun k N => √((1 / 39 * Real.exp (-(gapTarget Sd.ell *
    (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) * ‖C.smear N (volumes k) (Fin.append tok tok) Ψ‖),
    ?_, ?_⟩
  · -- the one-sided inequality
    have hadjE := left_adjoint_eq_right lattice hreg st hst lL lR hlab G (fJ w hl) (fJ_left w hl)
      hε hb
    have hB : ∀ᶠ k in atTop, (2 * Sd.ell + 2 * R + 2 * t + 2 * c + 6 : ℝ) ≤
        (((C.period (volumes k) : ℕ+) : ℕ) : ℝ) := hPt.eventually (eventually_ge_atTop _)
    have hDr : Tendsto (fun N => ε * (((C.denominator N : ℕ+) : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hDt).const_mul_atTop hε
    have hDE : ∀ᶠ N in atTop, ((kst : ℝ) + 1 ≤ ε * (((C.denominator N : ℕ+) : ℕ) : ℝ)) ∧
        2 * kst + 8 ≤ ((C.denominator N : ℕ+) : ℕ) := by
      filter_upwards [hDr.eventually (eventually_ge_atTop ((kst : ℝ) + 1)),
        hDt.eventually (eventually_ge_atTop (2 * kst + 8))] with N h1 h2 using ⟨h1, h2⟩
    filter_upwards [hB] with k hBk
    set p := volumes k with hp
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hQ := smear_phi_seedData_X_often hT Sd (hvolS k).1 (hvolS k).2 lattice hreg st hst lL lR hlab kst
      hkL' hkR' G hG hGc hGg (Fj w hl (T := T)) hF hFc (fJ w hl) (Fj_eq_tensor w hl) (fJ_left w hl) hε hb
    refine ((Sd.seed (volumes k) (hvolS k).1).and_eventually (hQ.and (hadjE.and hDE))).mono ?_
    rintro N ⟨hN0, hN', hadjN, hDN⟩
    have hN := hN' hN0
    have hβ : 0 ≤ C.beta N p := (SeedPublic.beta_pos hT N p).le
    set P : ℕ := ((C.period p : ℕ+) : ℕ) with hPdef
    set Dn : ℕ := ((C.denominator N : ℕ+) : ℕ) with hDndef
    have hPD : ((C.period p * C.denominator N : ℕ+) : ℕ) = P * Dn := PNat.mul_coe _ _
    have hDn0 : (0 : ℝ) < Dn := by rw [hDndef]; exact_mod_cast (C.denominator N).pos
    set A : ℕ := ⌈R * (Dn : ℝ)⌉₊ with hAdef
    have hA1 : R * (Dn : ℝ) ≤ A := Nat.le_ceil _
    have hA2 : (A : ℝ) < R * Dn + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk1 : (kst : ℝ) + 1 ≤ ε * Dn := hDN.1
    have hk2 : ((2 * kst + 8 : ℕ) : ℝ) ≤ Dn := by exact_mod_cast hDN.2
    push_cast at hk2
    obtain ⟨n1, n2, n3, hwrapR, hwRR, hw'R, -⟩ := geom_arith (t := t) hR0 Sd.ell_pos hc2 hBk hDn0 hA1 hA2 hk1 hk2
    generalize hK0def : A + kst + 2 = K0 at n1 n2 n3
    generalize hM1def : A + kst = M1
    generalize hr₀def : P * Dn - (2 * K0 + 1) = r₀
    generalize hevdef : c * Dn - (2 * K0 + Dn + 1) = ev
    generalize hrdef : P * Dn - (2 * K0 + c * Dn + Dn + 1) = r
    have hlg : C.period p * C.denominator N = lw r₀ (M1 + ((1 + (M1 + 1)) + 1)) := by
      apply PNat.eq
      rw [hPD]
      show P * Dn = r₀ + ((M1 + ((1 + (M1 + 1)) + 1)) + 2)
      omega
    have hr₀ : 1 ≤ r₀ := by omega
    have hsym : 2 * K0 = 2 * M1 + 1 + 3 := by omega
    have hK0 : R * (Dn : ℝ) + kst ≤ K0 := by simp only [← hK0def, ← hM1def]; push_cast; linarith
    have hM1 : (K0 : ℝ) + kst ≤ M1 + 1 + ε * Dn := by simp only [← hK0def, ← hM1def]; push_cast; linarith
    have hm0 : ((M1 + 1 + 2 + kst : ℕ) : ℝ) ≤ K0 + ε * Dn := by
      simp only [← hK0def, ← hM1def]; push_cast; linarith
    have hup : (K0 : ℝ) + R * Dn + kst ≤ ((2 * M1 + 1 + 3 : ℕ) : ℝ) := by
      simp only [← hK0def, ← hM1def]; push_cast; linarith
    have hwrap : 2 * ((R + t) * (Dn : ℝ)) < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      rw [hPD]; push_cast; exact hwrapR
    have hS : t * Dn < r₀ := by omega
    obtain ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, -, hone, hZ0, hZ1, hth⟩ :=
      hN hβ (M1 := M1) (m₀ := 1) (r₀ := r₀) (K0 := K0) (S := t) hr₀ hlg hsym hK0 hM1 hm0 hup
        hwrap hS
    obtain ⟨KL, hKL⟩ := exists_bound_sobs C hreg N p lL
      (fun x => psiL G (fJ w hl) (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
    obtain ⟨KR, hKR⟩ := exists_bound_sobs C hreg N p lR
      (fun x => psiR G (fJ w hl) 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
    have hXe := hX KR hKR
    subst hXe
    obtain ⟨hsL, hsR⟩ := sites_LR st lL lR kst hkL' hkR' G (fJ w hl) hε hb N p hlg hK0 hM1 hm0 hup
    have hwR : 2 * (R * (Dn : ℝ)) < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      rw [hPD]; push_cast; exact hwRR
    have hadj := hadjN p hβ hr₀ hlg hsym hwR hsL hKL hKR
    have hl4 : C.period p * C.denominator N = lw r
        (((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + ((ev + (((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + 1)) + 1)) := by
      apply PNat.eq
      rw [hPD]
      show P * Dn = r + ((((M1 + ((1 + Dn) + 1)) + (M1 + 1)) +
        ((ev + (((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + 1)) + 1)) + 2)
      omega
    have hcDe : ((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + 1 + (ev + 1) = c * Dn := by omega
    have hr : 1 ≤ r := by omega
    have hw' : 2 * ((R + (c + 1 : ℕ)) * (Dn : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      rw [hPD]; push_cast at hw'R ⊢; exact hw'R
    have hH := Hhat_eq_smear lattice hreg st hst lL lR G hG hGc hGg (Fj w hl (T := T)) hF hFc (fJ w hl)
      (Fj_eq_tensor w hl) hε hb c hc N p hβ hlg hl4 hcDe hr hsL hsR hw' hKL hKR hadj b lam hK h1 hlam
    have hthm := hth (by omega) (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) (r + 1) (ev + 1)
      (by omega) le_rfl (by omega)
    rw [hH] at hthm
    have hs1 := hone s t hs hst' le_rfl (Nat.cast_nonneg s) (Nat.cast_nonneg t) (Nat.cast_nonneg 1)
    rw [htok] at hs1 hthm
    rw [← hΨ] at hthm
    have e1 := Complex.re_le_norm (C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1)))
    have e3 := mul_le_mul_of_nonneg_left e1
      (Real.exp_pos (-(gapTarget Sd.ell * ((s : ℝ) - 1)))).le
    have e2 : √((Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) - 1) *
        (C.smear N p (Fin.append tok tok) Ψ).re) ≤
        √((1 / 39 * Real.exp (-(gapTarget Sd.ell * (P : ℝ)))) *
          ‖C.smear N p (Fin.append tok tok) Ψ‖) := by
      apply Real.sqrt_le_sqrt
      calc (Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) - 1) * (C.smear N p (Fin.append tok tok) Ψ).re
          ≤ (Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) - 1) *
              ‖C.smear N p (Fin.append tok tok) Ψ‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hZ0
        _ ≤ _ := mul_le_mul_of_nonneg_right hZ1 (norm_nonneg _)
    have key : (C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc
          (Nat.cast_nonneg s))).re -
        (C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg t))).re ≤
        Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) *
          ‖C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1))‖ +
        √((1 / 39 * Real.exp (-(gapTarget Sd.ell * (P : ℝ)))) *
          ‖C.smear N p (Fin.append tok tok) Ψ‖) :=
      hs1.trans (add_le_add e3 (hthm.trans e2))
    exact key
  · -- the thermal remainder vanishes in the ordered limit
    intro ε' hε'
    have hexp0 : Tendsto (fun k => Real.exp (-(gapTarget Sd.ell *
        (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hPt.const_mul_atTop (gapTarget_pos Sd.ell_pos)))
    have hexp : Tendsto (fun k => 1 / 39 * Real.exp (-(gapTarget Sd.ell *
        (((C.period (volumes k) : ℕ+) : ℕ) : ℝ))) *
          (‖∫ x, Ψ x * T.correlation none (T.project ∘ Fin.append tok tok) x‖ + 1)) atTop (𝓝 0) := by
      have h := (hexp0.const_mul (1 / 39)).mul_const
        (‖∫ x, Ψ x * T.correlation none (T.project ∘ Fin.append tok tok) x‖ + 1)
      rw [mul_zero, zero_mul] at h
      exact h
    filter_upwards [hΨb, hexp (Iic_mem_nhds (by positivity : (0 : ℝ) < ε' ^ 2))] with k hk1 hk2
    filter_upwards [hk1] with N hN
    have ha : 0 ≤ 1 / 39 * Real.exp (-(gapTarget Sd.ell * (((C.period (volumes k) : ℕ+) : ℕ) : ℝ))) := by
      positivity
    calc √((1 / 39 * Real.exp (-(gapTarget Sd.ell * (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) *
          ‖C.smear N (volumes k) (Fin.append tok tok) Ψ‖)
        ≤ √(ε' ^ 2) := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hN ha).trans hk2)
      _ = ε' := Real.sqrt_sq hε'.le

/-- **Bridge from `SeedData`** along volumes in `Π` with `2ℓ_* ≤ P`. -/
theorem bridge_seedData_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val) (L : ContinuumLimit lattice values volumes T) :
    HasEnergyGapAt T.theory (gapTarget Sd.ell) ∧ HasMassGapAt T.theory (gapTarget Sd.ell) :=
  bridge_oneSided_often L (gapTarget_pos Sd.ell_pos) hBump contDiff_hBump hasCompactSupport_hBump tsupport_hBump
    integral_hBump fun w m hl hw G hG hGc hGg => feed_seedData_often hT Sd hvolS L w m hl hw G hG hGc hGg

end FeedSeedData

end HB114

/-! ## 5. One vacuum -/

namespace SPhase

open MeasureTheory Filter Topology YangMills YangMills.Wilson YangMills.Hierarchy MassGapBridge
  MassGapBridge.Public YangMillsMassGap.PublicBridge MassGapBridge.Slab MassGapBridge.Replica
  MassGapBridge.TransferKernel HB097 HB092 YangMillsMassGap MassGapBridge.Tube MassGapBridge.Euclid
  ScratchR4 ScratchR4E R4C R4H R4P R4V R4F R4G R4D R4Final R4Min R4Min.HB088 HB08 HB114 Set
open scoped InnerProductSpace

theorem ordered_vac_often {a e b t q : ℕ → ℕ → ℂ} {ra re rb rt rq : ℕ → ℂ} {A E B T Q : ℂ} {δ : ℕ → ℝ}
    {r : ℝ} (ha : ∀ᶠ k in atTop, Tendsto (a k) atTop (𝓝 (ra k))) (ha' : Tendsto ra atTop (𝓝 A))
    (he : ∀ᶠ k in atTop, Tendsto (e k) atTop (𝓝 (re k))) (he' : Tendsto re atTop (𝓝 E))
    (hb : ∀ᶠ k in atTop, Tendsto (b k) atTop (𝓝 (rb k))) (hb' : Tendsto rb atTop (𝓝 B))
    (ht : ∀ᶠ k in atTop, Tendsto (t k) atTop (𝓝 (rt k))) (ht' : Tendsto rt atTop (𝓝 T))
    (hq : ∀ᶠ k in atTop, Tendsto (q k) atTop (𝓝 (rq k))) (hq' : Tendsto rq atTop (𝓝 Q))
    (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, ∃ᶠ N in atTop, (a k N).re ≤
      (√(1 + δ k) * ‖e k N‖ + √(δ k * ‖b k N‖)) ^ 2 + r * ‖b k N‖ +
        √(√(δ k * ‖q k N‖)) * √‖t k N‖) :
    A.re ≤ ‖E‖ ^ 2 + r * ‖B‖ := by
  set Φ : ℝ × ℂ × ℂ × ℂ × ℂ → ℝ := fun x =>
    (√(1 + x.1) * ‖x.2.1‖ + √(x.1 * ‖x.2.2.1‖)) ^ 2 + r * ‖x.2.2.1‖ +
      √(√(x.1 * ‖x.2.2.2.2‖)) * √‖x.2.2.2.1‖ with hΦ
  have hc : Continuous Φ := by rw [hΦ]; fun_prop
  have h1 : ∀ᶠ k in atTop, (ra k).re ≤ Φ (δ k, re k, rb k, rt k, rq k) := by
    filter_upwards [ha, he, hb, ht, hq, h] with k k1 k2 k3 k4 k5 k6
    exact le_of_tendsto_of_tendsto_of_frequently ((Complex.continuous_re.tendsto _).comp k1)
      ((hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
        (k2.prodMk_nhds (k3.prodMk_nhds (k4.prodMk_nhds k5))))) k6
  have h2 := le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp ha')
    ((hc.tendsto _).comp (hδ.prodMk_nhds
      (he'.prodMk_nhds (hb'.prodMk_nhds (ht'.prodMk_nhds hq'))))) h1
  simpa [hΦ] using h2

variable {g : GaugeGroup} {B : Maxwell.Reference g} {C : WilsonFamily g}
  {lattice : WilsonData B C} {values : PeriodPointTable C} {volumes : ℕ → ℕ} {T : Hierarchy C}

set_option maxHeartbeats 8000000 in
/-- **Vacuum subtraction in the continuum, from `SeedData`.** -/
theorem heat_le_vac_sq_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T)
    (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) (tm : SeparatedTest (m + 1))
    (htm : ∀ x, tm x = tmFun G (F1 (T := T) w hl) x) (s : ℕ) (hs : 1 ≤ s) :
    (∫ x, phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
        (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg s) x *
      T.correlation none (T.project ∘ tokR L.reconstruction lattice w hl) x).re ≤
    ‖∫ x, tm x * T.correlation none (T.project ∘ labR L.reconstruction w hl) x‖ ^ 2 +
      Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) *
        ‖∫ x, phiTestS G (Fj w hl (T := T)) hG hGc hGg (contDiff_Fj w hl)
            (hasCompactSupport_Fj w hl hw) (Nat.cast_nonneg 1) x *
          T.correlation none (T.project ∘ tokR L.reconstruction lattice w hl) x‖ := by
  classical
  have hreg := lattice.regular
  obtain ⟨st, hst, -⟩ := exists_slab_finiteMoment_translate.{0} g lattice hreg
  set lL := labL L.reconstruction lattice w hl with hlL
  set lR := labR L.reconstruction w hl with hlR
  have hlab : ∀ i, lL i = lattice.starToken (lR (Fin.rev i)) := fun i => rfl
  obtain ⟨kL, hkL⟩ := exists_radius st lL
  obtain ⟨kR, hkR⟩ := exists_radius st lR
  set kst := max kL kR with hkst
  have hkL' : ∀ i, ∀ z ∈ st (lL i), |z timeAxis| ≤ (kst : ℤ) := fun i z hz =>
    (hkL i z hz).trans (by exact_mod_cast le_max_left _ _)
  have hkR' : ∀ j, ∀ z ∈ st (lR j), |z timeAxis| ≤ (kst : ℤ) := fun j z hz =>
    (hkR j z hz).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨ε, R, hε, hεR, hb⟩ := exists_eps_R G hGc hGg
  have hR0 : 0 < R := lt_of_lt_of_le hε hεR
  set c : ℕ := ⌈2 * R⌉₊ + 2 with hcdef
  have hc2 : 2 * R + 2 ≤ (c : ℝ) := by
    rw [hcdef]; push_cast; linarith [Nat.le_ceil (2 * R)]
  have hc : 1 + 2 * R < (c : ℝ) := by linarith
  have hF : ContDiff ℝ (⊤ : ℕ∞) (Fj w hl (T := T)) := contDiff_Fj w hl
  have hFc : HasCompactSupport (Fj w hl (T := T)) := hasCompactSupport_Fj w hl hw
  set Ψ := Psi G hG hGc hGg (Fj w hl (T := T)) hF hFc hε hb c hc with hΨ
  set tok := tokR L.reconstruction lattice w hl with htokdef
  have htok : Fin.append lL lR = tok := rfl
  obtain ⟨row, h11, h12⟩ := exists_doubleLimit L.smeared tok
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg 1))
  obtain ⟨rowΨ, hΨ1, hΨ2⟩ := exists_doubleLimit L.smeared (Fin.append tok tok) Ψ
  have hΨb := HB091.eventually_norm_le_of_doubleLimit hΨ1 hΨ2
  have hvol := converges_volumes_tendsto L.smeared (tok ⟨0, by omega⟩)
  have hPt : Tendsto (fun k => (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.tendsto_atTop.comp hvol)
  have hDt : Tendsto (fun N => ((C.denominator N : ℕ+) : ℕ)) atTop atTop :=
    C.denominatorStrict.tendsto_atTop
  obtain ⟨t, hts⟩ : ∃ t : ℕ, t + 1 = 2 * s := ⟨2 * s - 1, by omega⟩
  have hst' : s ≤ t := by omega
  obtain ⟨rs, hs1', hs2'⟩ := exists_doubleLimit L.smeared tok
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg s))
  obtain ⟨rt, ht1', ht2'⟩ := exists_doubleLimit L.smeared tok
    (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc (Nat.cast_nonneg t))
  obtain ⟨re, he1', he2'⟩ := exists_doubleLimit L.smeared lR tm
  have hδ : Tendsto (fun k => 1 / 39 * Real.exp (-(gapTarget Sd.ell *
      (((C.period (volumes k) : ℕ+) : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hPt.const_mul_atTop (gapTarget_pos Sd.ell_pos)))).const_mul (1 / 39 : ℝ)
    rw [mul_zero] at h
    exact h
  refine ordered_vac_often hs1' hs2' he1' he2' h11 h12 ht1' ht2' hΨ1 hΨ2 hδ ?_
  have hadjE := left_adjoint_eq_right lattice hreg st hst lL lR hlab G (fJ w hl) (fJ_left w hl)
    hε hb
  have hB : ∀ᶠ k in atTop, (2 * Sd.ell + 2 * R + 2 * t + 2 * c + 6 : ℝ) ≤
      (((C.period (volumes k) : ℕ+) : ℕ) : ℝ) := hPt.eventually (eventually_ge_atTop _)
  have hDr : Tendsto (fun N => ε * (((C.denominator N : ℕ+) : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hDt).const_mul_atTop hε
  have hDE : ∀ᶠ N in atTop, ((kst : ℝ) + 1 ≤ ε * (((C.denominator N : ℕ+) : ℕ) : ℝ)) ∧
      2 * kst + 8 ≤ ((C.denominator N : ℕ+) : ℕ) := by
    filter_upwards [hDr.eventually (eventually_ge_atTop ((kst : ℝ) + 1)),
      hDt.eventually (eventually_ge_atTop (2 * kst + 8))] with N h1 h2 using ⟨h1, h2⟩
  filter_upwards [hB] with k hBk
  set p := volumes k with hp
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hQ := smear_phi_seedData_X_often hT Sd (hvolS k).1 (hvolS k).2 lattice hreg st hst lL lR hlab kst
    hkL' hkR' G hG hGc hGg (Fj w hl (T := T)) hF hFc (fJ w hl) (Fj_eq_tensor w hl) (fJ_left w hl) hε hb
  refine ((Sd.seed (volumes k) (hvolS k).1).and_eventually (hQ.and (hadjE.and hDE))).mono ?_
  rintro N ⟨hN0, hN', hadjN, hDN⟩
  have hN := hN' hN0
  have hβ : 0 ≤ C.beta N p := (SeedPublic.beta_pos hT N p).le
  set P : ℕ := ((C.period p : ℕ+) : ℕ) with hPdef
  set Dn : ℕ := ((C.denominator N : ℕ+) : ℕ) with hDndef
  have hPD : ((C.period p * C.denominator N : ℕ+) : ℕ) = P * Dn := PNat.mul_coe _ _
  have hDn0 : (0 : ℝ) < Dn := by rw [hDndef]; exact_mod_cast (C.denominator N).pos
  set A : ℕ := ⌈R * (Dn : ℝ)⌉₊ with hAdef
  have hA1 : R * (Dn : ℝ) ≤ A := Nat.le_ceil _
  have hA2 : (A : ℝ) < R * Dn + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk1 : (kst : ℝ) + 1 ≤ ε * Dn := hDN.1
  have hk2 : ((2 * kst + 8 : ℕ) : ℝ) ≤ Dn := by exact_mod_cast hDN.2
  push_cast at hk2
  obtain ⟨n1, n2, n3, hwrapR, hwRR, hw'R, -⟩ := geom_arith (t := t) hR0 Sd.ell_pos hc2 hBk hDn0 hA1 hA2 hk1 hk2
  generalize hK0def : A + kst + 2 = K0 at n1 n2 n3
  generalize hM1def : A + kst = M1
  generalize hr₀def : P * Dn - (2 * K0 + 1) = r₀
  generalize hevdef : c * Dn - (2 * K0 + Dn + 1) = ev
  generalize hrdef : P * Dn - (2 * K0 + c * Dn + Dn + 1) = r
  have hlg : C.period p * C.denominator N = lw r₀ (M1 + ((1 + (M1 + 1)) + 1)) := by
    apply PNat.eq
    rw [hPD]
    show P * Dn = r₀ + ((M1 + ((1 + (M1 + 1)) + 1)) + 2)
    omega
  have hr₀ : 1 ≤ r₀ := by omega
  have hsym : 2 * K0 = 2 * M1 + 1 + 3 := by omega
  have hK0 : R * (Dn : ℝ) + kst ≤ K0 := by simp only [← hK0def, ← hM1def]; push_cast; linarith
  have hM1 : (K0 : ℝ) + kst ≤ M1 + 1 + ε * Dn := by simp only [← hK0def, ← hM1def]; push_cast; linarith
  have hm0 : ((M1 + 1 + 2 + kst : ℕ) : ℝ) ≤ K0 + ε * Dn := by
    simp only [← hK0def, ← hM1def]; push_cast; linarith
  have hup : (K0 : ℝ) + R * Dn + kst ≤ ((2 * M1 + 1 + 3 : ℕ) : ℝ) := by
    simp only [← hK0def, ← hM1def]; push_cast; linarith
  have hwrap : 2 * ((R + t) * (Dn : ℝ)) < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
    rw [hPD]; push_cast; exact hwrapR
  have hS : t * Dn < r₀ := by omega
  obtain ⟨ι, b, lam, j0, X, hK, h1, hlam, hX, hfam, -, hZ0, hZ1, hth⟩ :=
    hN hβ (M1 := M1) (m₀ := 1) (r₀ := r₀) (K0 := K0) (S := t) hr₀ hlg hsym hK0 hM1 hm0 hup
      hwrap hS
  obtain ⟨KL, hKL⟩ := exists_bound_sobs C hreg N p lL
    (fun x => psiL G (fJ w hl) (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
  obtain ⟨KR, hKR⟩ := exists_bound_sobs C hreg N p lR
    (fun x => psiR G (fJ w hl) 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0))
  have hXe := hX KR hKR
  subst hXe
  obtain ⟨hsL, hsR⟩ := sites_LR st lL lR kst hkL' hkR' G (fJ w hl) hε hb N p hlg hK0 hM1 hm0 hup
  have hwR : 2 * (R * (Dn : ℝ)) < (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
    rw [hPD]; push_cast; exact hwRR
  have hadj := hadjN p hβ hr₀ hlg hsym hwR hsL hKL hKR
  have hl4 : C.period p * C.denominator N = lw r
      (((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + ((ev + (((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + 1)) + 1)) := by
    apply PNat.eq
    rw [hPD]
    show P * Dn = r + ((((M1 + ((1 + Dn) + 1)) + (M1 + 1)) +
      ((ev + (((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + 1)) + 1)) + 2)
    omega
  have hcDe : ((M1 + ((1 + Dn) + 1)) + (M1 + 1)) + 1 + (ev + 1) = c * Dn := by omega
  have hr : 1 ≤ r := by omega
  have hw' : 2 * ((R + (c + 1 : ℕ)) * (Dn : ℝ)) <
      (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
    rw [hPD]; push_cast at hw'R ⊢; exact hw'R
  have hH := Hhat_eq_smear lattice hreg st hst lL lR G hG hGc hGg (Fj w hl (T := T)) hF hFc (fJ w hl)
    (Fj_eq_tensor w hl) hε hb c hc N p hβ hlg hl4 hcDe hr hsL hsR hw' hKL hKR hadj b lam hK h1 hlam
  have hthm := hth (by omega) (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) (r + 1) (ev + 1)
    (by omega) le_rfl (by omega)
  rw [hH] at hthm
  rw [htok] at hthm
  rw [← hΨ] at hthm
  -- the spectral gap of the package, in this eigenbasis
  have hKP := TransferKernel.transferKernel_of_seedData_often hT Sd (hvolS k).1 (hvolS k).2 hN0
  have hgap := gap_of_package hT hKP b lam (show ∀ i, kernelAt hT N p (b i) = (lam i : ℂ) • b i
    from hK) h1
  have hsK : (normalizedTransfer g (C.period p * C.denominator N).val hβ).IsSymmetric :=
    normalize_isSymmetric (YangMillsMassGap.R5.transferOp_isSymmetric hβ) _
  -- one insertion
  have hLv : (C.period p * C.denominator N).val = 2 * (M1 + 1) + (1 + 1) + (r₀ + 1) := by
    have h : (C.period p * C.denominator N).val = r₀ + ((M1 + ((1 + (M1 + 1)) + 1)) + 2) :=
      congrArg PNat.val hlg
    rw [h]; ring
  have hZt := hasSum_trace_pow b hlam hK (M := (C.period p * C.denominator N).val) (by omega)
  rw [show Zs lam (C.period p * C.denominator N).val = Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1))
    from congrArg (Zs lam) hLv] at hZt
  have htr := trace_one hreg st hst hr₀ N p hβ hlg lR
    (fun x => psiR G (fJ w hl) 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)) hsR hKR b hZt
  have hD1 : Dn ≤ t * Dn := Nat.le_mul_of_pos_left _ (by omega)
  have hDs : s * Dn ≤ t * Dn := Nat.mul_le_mul_right _ hst'
  have hDs1 : Dn ≤ s * Dn := Nat.le_mul_of_pos_left _ (by omega)
  have hDm : Dn + t * Dn = 2 * (s * Dn) := by
    have : (t + 1) * Dn = 2 * s * Dn := by rw [hts]
    linarith [this, add_mul t 1 Dn, mul_assoc 2 s Dn]
  have hexp : r₀ + 1 + (M1 + 1) + (1 + 1) = (r₀ + 1 - Dn) + (M1 + 1) + (1 + 1 + Dn) := by omega
  rw [hexp] at htr
  have hvac := vac_le_trace1 b hlam hsK hK h1 _ (l := 2 * (M1 + 1) + (1 + 1) + (r₀ + 1))
    (a := M1 + 1) (u1 := 1 + 1 + Dn) (v1 := r₀ + 1 - Dn) (by omega) (by omega) htr
  have hmain := T1_le_vac b hlam h1 (Real.exp_pos _).le hgap
    (Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p lR
            (fun x => psiR G (fJ w hl) 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (1 + 1))) (m := M1)) (fun _ => hKR _))
    (us := 1 + 1 + s * Dn) (vs := r₀ + 1 - s * Dn) (u1 := 1 + 1 + Dn) (v1 := r₀ + 1 - Dn)
    (ut := 1 + 1 + t * Dn) (vt := r₀ + 1 - t * Dn) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hrate : Real.exp (-(C.mesh N * gapTarget Sd.ell)) ^ (1 + 1 + s * Dn - (1 + 1 + Dn)) =
      Real.exp (-(gapTarget Sd.ell * ((s : ℝ) - 1))) := by
    have e : 1 + 1 + s * Dn - (1 + 1 + Dn) = (s - 1) * Dn := by
      rw [Nat.sub_mul, one_mul]; omega
    have e' : (((s - 1 : ℕ)) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
    rw [e, HB093.pow_rate_nat, e']
  rw [hrate] at hmain
  generalize hXg : Slab.HB104.hat ‖wilsonTransfer g (C.period p * C.denominator N).val hβ‖ hβ
          (measurable_obsAt g _ (measurable_sobs C hreg N p lR
            (fun x => psiR G (fJ w hl) 0 (fun i => C.place N p (x i))) (tvecP _ (r₀ + K0)))
            (r₀ + (M1 + 1 + (1 + 1))) (m := M1)) (fun _ => hKR _) = X at *
  have hmesh : 0 < C.mesh N := inv_pos.2 hDn0
  set μ : ℝ := C.mesh N ^ (4 * (m + 1)) with hμdef
  have hμ : 0 ≤ μ := pow_nonneg hmesh.le _
  have hμ2 : C.mesh N ^ (4 * (m + 1 + (m + 1))) = μ ^ 2 := by
    rw [hμdef, ← pow_mul]; congr 1; ring
  set Z : ℝ := Zs lam (2 * (M1 + 1) + (1 + 1) + (r₀ + 1)) with hZdef
  have hZpos : 0 < Z := by linarith
  have hT0 : ∀ u v, 0 ≤ T1 b X lam u v := fun u v => tsum_nonneg (gTerm_nonneg b X hlam u v)
  have hSm : ∀ j : ℕ, j ≤ t → C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc
      (Nat.cast_nonneg j)) = ((μ ^ 2 * (T1 b X lam (1 + 1 + j * Dn) (r₀ + 1 - j * Dn) / Z) : ℝ) : ℂ) := by
    intro j hj
    have h := hfam j hj (Nat.cast_nonneg j)
    rw [htok] at h
    rw [h, ← hμ2]
    push_cast
    rfl
  have hSn : ∀ j : ℕ, j ≤ t → ‖C.smear N p tok (phiTestS G (Fj w hl (T := T)) hG hGc hGg hF hFc
      (Nat.cast_nonneg j))‖ = μ ^ 2 * (T1 b X lam (1 + 1 + j * Dn) (r₀ + 1 - j * Dn) / Z) := by
    intro j hj
    rw [hSm j hj, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (hT0 _ _) hZpos.le)
  have hEe : ‖C.smear N p lR tm‖ = μ * (‖((Z : ℝ) : ℂ) * ∑ xR : Fin (m + 1) → Site (C.period p * C.denominator N), psiR G (fJ w hl) 0
      (fun i => C.place N p (xR i)) * C.finiteMoment N p lR (fun j => xR j + tvecP _ (r₀ + K0))‖ / Z) := by
    have hwrap1 : 2 * ((R + (1 : ℕ)) * ((C.denominator N : ℕ) : ℝ)) <
        (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) := by
      refine lt_of_le_of_lt ?_ hwrap
      have : ((1 : ℕ) : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
      have := mul_le_mul_of_nonneg_right (add_le_add_left this R) hDn0.le
      rw [← hDndef]; linarith
    rw [smear_one lattice hreg w hl tm G htm hε hb N p hβ hwrap1 lR (tvecP _ (r₀ + K0)), norm_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hZpos.le, mul_div_cancel_left₀ _ hZpos.ne',
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hmesh.le]
  have hfin := normalized_vac (μ := μ) (δ := 1 / 39 * Real.exp (-(gapTarget Sd.ell * (P : ℝ))))
    (R := ∑' q, thPart b lam X j0 (1 + 1 + Dn) (r₀ + 1 - Dn) q) hμ hZ0 hZ1 (norm_nonneg _)
    (norm_nonneg _) (hT0 _ _) (tsum_nonneg (thPart_nonneg b hlam X j0 _ _)) hmain
    hvac
  have e1 := hSn 1 (by omega)
  rw [one_mul] at e1
  rw [hSm s hst', Complex.ofReal_re, e1, hSn t le_rfl, hEe]
  refine hfin.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _)))
  rw [hμ2] at hthm
  refine hthm.trans (Real.sqrt_le_sqrt ?_)
  calc (Z - 1) * (C.smear N p (Fin.append tok tok) Ψ).re
      ≤ (Z - 1) * ‖C.smear N p (Fin.append tok tok) Ψ‖ :=
        mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hZ0
    _ ≤ _ := mul_le_mul_of_nonneg_right hZ1 (norm_nonneg _)

/-- **Seed ⇒ the one-sided smears do not depend on the phase.** -/
theorem smear_ae_const_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T)
    (w : List (T.labels.carrier × TestFunction)) (m : ℕ) (hl : w.length = m + 1)
    (hw : ∀ p ∈ w, HasCompactSupport (p.2 : Spacetime → ℂ))
    (G : (Fin (m + 1) → ℝ) → ℂ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
    (hGg : tsupport G ⊆ Good m) :
    ∀ᵐ i ∂T.phaseMeasure,
      ∫ x, tmFun G (F1 w hl) x * T.correlation (some i) (tg1 L.reconstruction w hl) x =
        ∫ x, tmFun G (F1 w hl) x * T.correlation none (tg1 L.reconstruction w hl) x := by
  obtain ⟨P⟩ := L.vacuumSectors
  have hF1c := hasCompactSupport_F1 (T := T) w hl hw
  have key := ov_ae_const L.reconstruction w hl P L.fieldSpace G hBump contDiff_hBump
    hasCompactSupport_hBump tsupport_hBump integral_hBump hG hGc hGg (hasCompactSupport_Fj w hl hw)
    hF1c (gapTarget_pos Sd.ell_pos) (A := _) (fun s hs => by
      have h := heat_le_vac_sq_often hT Sd hvolS L w m hl hw G hG hGc hGg
        (tmTest G (F1 w hl) hG hGc hGg (contDiff_F1 w hl) hF1c) (fun x => rfl) s hs
      rw [project_labR, ← Jh_eq_integral_phi L P w hl hw hBump contDiff_hBump
        hasCompactSupport_hBump integral_hBump G hG hGc hGg s] at h
      exact h)
  filter_upwards [key] with i hi
  rw [← ov_eq L.reconstruction w hl P G hG hGc hGg hF1c i, hi]
  rfl

/-- **Ordered configurations with times `> 1`: the phase correlation is the unselected one.** -/
theorem corr_eq_ordered_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {m : ℕ} (a : Fin (m + 1) → T.Tag)
    (x0 : Points (m + 1)) (hx : StrictMono fun k => time (x0 k)) (h1 : 1 < time (x0 0)) :
    ∀ i, T.correlation (some i) a x0 = T.correlation none a x0 := by
  have hR := L.reconstruction
  obtain ⟨P⟩ := L.vacuumSectors
  haveI := hR.normalized
  haveI := hR.fullSupport
  set v : Fin (m + 1) → T.labels.carrier := fun j => T.toLabel (a j).1 (a j).2 with hv
  have hsep := separated_of_strictMono hx
  -- radii
  have hgood : sg x0 ∈ Good m := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · have := hx hij
      simp only at this
      simp only [sg]; linarith
    · simp only [sg]; linarith
  obtain ⟨δ1, hδ1, hball⟩ := Metric.isOpen_iff.1 (isOpen_Good m) _ hgood
  set d : ℕ → ℝ := fun n => δ1 / 2 / (n + 1) with hd
  have hdpos : ∀ n, 0 < d n := fun n => by positivity
  have hdle : ∀ n, d n ≤ δ1 / 2 := fun n => by
    refine div_le_self (by positivity) ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hGg : ∀ n, tsupport (GT x0 (hdpos n)) ⊆ Good m := fun n =>
    (GT_ts x0 (hdpos n)).trans ((Metric.closedBall_subset_ball
      (lt_of_le_of_lt (hdle n) (by linarith))).trans hball)
  -- the tags of the word
  have htg : ∀ n, ∀ k, T.toLabel (tg1 hR (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n)) k).1
      (tg1 hR (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n)) k).2 = v k := fun n k => by
    unfold tg1
    rw [toLabel_tagOf, labU_wT]
  set tg : Fin (m + 1) → T.Tag := fun j => tagOf hR (v j) with htgdef
  have htgn : ∀ n, tg1 hR (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n)) = tg := fun n => by
    funext j; simp only [tg1, labU_wT, htgdef]
  have hall : ∀ᵐ i ∂T.phaseMeasure, ∀ n : ℕ,
      ∫ x, ((tT x0 (hdpos n) x : ℝ) : ℂ) * T.correlation (some i) tg x =
        ∫ x, ((tT x0 (hdpos n) x : ℝ) : ℂ) * T.correlation none tg x := by
    refine ae_all_iff.2 fun n => ?_
    have h := smear_ae_const_often hT Sd hvolS L (wT v x0 (hdpos n)) m (length_wT v x0 (hdpos n))
      (wT_cs v x0 (hdpos n)) (GT x0 (hdpos n)) (GT_cd x0 _) (GT_cs x0 _) (hGg n)
    filter_upwards [h] with i hi
    simp only [tmFun_wT] at hi
    rw [htgn n] at hi
    exact hi
  set U : Set (Points (m + 1)) := SetLike.coe (WilsonFamily.separated (m + 1)) with hUdef
  have hU : IsOpen U := (WilsonFamily.separated (m + 1)).isOpen
  have hco : ∀ s, ContinuousOn (T.correlation s tg) U := fun s => (hR.smooth s tg).continuousOn
  have hTe : ∀ n, (fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ)) =
      tmFun (GT x0 (hdpos n)) (F1 (T := T) (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n))) :=
    fun n => funext fun x => (tmFun_wT v x0 _ x).symm
  have hF1c := fun n => hasCompactSupport_F1 (T := T) (wT v x0 (hdpos n)) (length_wT v x0 (hdpos n))
    (wT_cs v x0 (hdpos n))
  have hTc : ∀ n, Continuous fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ) := fun n => by
    rw [hTe]; exact (contDiff_tmFun _ _ (GT_cd x0 _) (contDiff_F1 _ _) (hF1c n)).continuous
  have hTs : ∀ n, HasCompactSupport fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ) := fun n => by
    rw [hTe]; exact hasCompactSupport_tmFun _ _ (GT_cs x0 _) (hF1c n)
  have hTt : ∀ n, tsupport (fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ)) ⊆ U := fun n => by
    rw [hTe]; exact tsupport_tmFun_subset _ _ (GT_cs x0 _) (hF1c n) (hGg n)
  have hTi : ∀ n s, Integrable fun x => ((tT x0 (hdpos n) x : ℝ) : ℂ) * T.correlation s tg x :=
    fun n s => (continuous_mul_of_tsupport hU (hTc n) (hco s) (hTt n)).integrable_of_hasCompactSupport
      (hTs n).mul_right
  have hae : ∀ᵐ i ∂T.phaseMeasure, T.correlation (some i) tg x0 = T.correlation none tg x0 := by
    filter_upwards [hall] with i hi
    have h := eq_zero_of_tests (μ := (volume : Measure (Points (m + 1)))) hU
      (D := fun x => T.correlation (some i) tg x - T.correlation none tg x)
      ((hco _).sub (hco _)) hsep (t := fun n => tT x0 (hdpos n))
      (fun n => by
        have := Complex.continuous_re.comp (hTc n)
        simpa [Function.comp_def] using this)
      (fun n => tT_nonneg x0 _) (fun n => tT_pos x0 _)
      (fun V hV => by
        obtain ⟨δ0, hδ0, hsub⟩ := tT_support (T := T) v x0 V hV
        obtain ⟨n, hn⟩ := exists_nat_gt (δ1 / 2 / δ0)
        refine ⟨n, hsub _ (hdpos n) ?_⟩
        rw [hd]
        simp only
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hδ0] at hn
        nlinarith)
      (fun n => by
        simp only [mul_sub]
        exact (hTi n _).sub (hTi n _))
      (fun n => by
        simp only [mul_sub]
        rw [integral_sub (hTi n _) (hTi n _), hi n, sub_self])
    exact sub_eq_zero.1 h
  have hcont := hR.characterContinuity tg x0 hsep
  have hev := (hcont.ae_eq_iff_eq T.phaseMeasure
    (continuous_const (y := T.correlation none tg x0))).1 hae
  intro i
  have hlab : ∀ k, T.toLabel (a k).1 (a k).2 = T.toLabel (tg k).1 (tg k).2 := fun k =>
    (toLabel_tagOf hR (v k)).symm
  rw [corr_some_congr P i a tg hlab x0 hx, corr_none_congr hR P a tg hlab x0 hx]
  exact congrFun hev i

theorem corr_eq_strictMono_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {m : ℕ} (a : Fin (m + 1) → T.Tag)
    (x : Points (m + 1)) (hx : StrictMono fun k => time (x k)) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x := by
  obtain ⟨P⟩ := L.vacuumSectors
  set c : ℝ := 2 - time (x 0) with hc
  have hB : StrictMono (timesOf x) := hx
  have e0 : eucPt (timesOf x) x = x := by
    have := eucPt_timesOf_sub x 0
    have e : x - tv (0 : Fin (m + 1) → ℝ) = x := by ext j k; simp [tv]
    rwa [e] at this
  have hBc : StrictMono fun j => c + timesOf x j := fun i j h => by simpa using hB h
  have h := corr_eq_ordered_often hT Sd hvolS L a (eucPt (fun j => c + timesOf x j) x)
    (by
      have e : (fun k => time ((eucPt (fun j => c + timesOf x j) x) k)) = fun j => c + timesOf x j :=
        funext fun k => time_eucPt _ _ k
      rw [e]; exact hBc)
    (by
      have e : time ((eucPt (fun j => c + timesOf x j) x) 0) = c + timesOf x 0 := time_eucPt _ _ 0
      rw [e]; simp only [hc, timesOf]; linarith) i
  rw [translate_all (P.source i) L.reconstruction L.fieldSpace a hB c x,
    corrNone_translate L.reconstruction L.fieldSpace P a hB c x, e0] at h
  exact h

theorem corr_eq_injective_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {m : ℕ} (a : Fin (m + 1) → T.Tag)
    (x : Points (m + 1)) (hx : Function.Injective (timesOf x)) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x := by
  have hsep : x ∈ WilsonFamily.separated (m + 1) := fun p q hpq => hx (congrArg time hpq)
  set σ := Tuple.sort (timesOf x)
  have hmono : StrictMono (timesOf x ∘ σ) :=
    (Tuple.monotone_sort (timesOf x)).strictMono_of_injective (hx.comp σ.injective)
  rw [← L.reconstruction.permutation (some i) a x hsep σ, ← L.reconstruction.permutation none a x hsep σ]
  exact corr_eq_strictMono_often hT Sd hvolS L (a ∘ σ) (WithLp.toLp 2 (x.ofLp ∘ σ)) hmono i

/-- **Seed ⇒ every phase correlation is the unselected correlation** (at least one insertion). -/
theorem corr_eq_succ_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {m : ℕ} (a : Fin (m + 1) → T.Tag)
    (x : Points (m + 1)) (hx : x ∈ WilsonFamily.separated (m + 1)) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x := by
  have hR := L.reconstruction
  set y : ℝ → Points (m + 1) := fun ε => x + tv fun j => ε * ((j : ℕ) : ℝ) with hy
  have hyc : Continuous y := by
    refine continuous_const.add ((continuous_tv _).comp (continuous_pi fun j => ?_))
    fun_prop
  have hy0 : y 0 = x := by ext j k; simp [hy, tv]
  have hty : ∀ ε j, timesOf (y ε) j = timesOf x j + ε * ((j : ℕ) : ℝ) := fun ε j => by
    simp [hy, timesOf, tv, time]
  have hlim : Tendsto y (𝓝[≠] 0) (𝓝 x) := by
    have := (hyc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [hy0] at this
  have hinj : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Function.Injective (timesOf (y ε)) := by
    have hpair : ∀ p q : Fin (m + 1), p ≠ q → ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        timesOf (y ε) p ≠ timesOf (y ε) q := by
      intro p q hpq
      have hne : ((p : ℕ) : ℝ) - ((q : ℕ) : ℝ) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast fun h => hpq (Fin.ext h)
      by_cases he : timesOf x p = timesOf x q
      · filter_upwards [self_mem_nhdsWithin] with ε hε h
        rw [hty, hty, he] at h
        have : ε * (((p : ℕ) : ℝ) - ((q : ℕ) : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact hε h0
        · exact hne h0
      · have hc : Continuous fun ε => timesOf (y ε) p - timesOf (y ε) q := by
          simp only [hty]; fun_prop
        have h0 : timesOf (y 0) p - timesOf (y 0) q ≠ 0 := by rw [hy0]; exact sub_ne_zero.2 he
        have := (hc.continuousAt.eventually_ne h0).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
        filter_upwards [this] with ε hε using sub_ne_zero.1 hε
    have : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ p q : Fin (m + 1), p ≠ q →
        timesOf (y ε) p ≠ timesOf (y ε) q :=
      eventually_all.2 fun p => eventually_all.2 fun q => by
        by_cases hpq : p = q
        · exact Eventually.of_forall fun _ h => absurd hpq h
        · exact (hpair p q hpq).mono fun _ h _ => h
    filter_upwards [this] with ε hε p q h
    by_contra hpq
    exact hε p q hpq h
  have hca : ∀ s, Tendsto (fun ε => T.correlation s a (y ε)) (𝓝[≠] 0) (𝓝 (T.correlation s a x)) :=
    fun s => (((hR.smooth s a).continuousOn.continuousAt
      ((WilsonFamily.separated (m + 1)).isOpen.mem_nhds hx)).tendsto).comp hlim
  exact tendsto_nhds_unique_of_eventuallyEq (hca (some i)) (hca none)
    (hinj.mono fun ε hε => corr_eq_injective_often hT Sd hvolS L a (y ε) hε i)

theorem corr_eq_zero_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) (a : Fin 0 → T.Tag)
    (x : Points 0) (i : T.Character) : T.correlation (some i) a x = T.correlation none a x := by
  have hs : (0 : Points 1) ∈ WilsonFamily.separated 1 := fun p q _ => Subsingleton.elim p q
  have h1 := L.trace.unitInsertion (some i) 0 hs a
  have h2 := L.trace.unitInsertion none 0 hs a
  have h3 := corr_eq_succ_often hT Sd hvolS L (Fin.cons ⟨4, T.unitAtFour⟩ a) 0 hs i
  have e : x = WithLp.toLp 2 (fun j : Fin 0 => (0 : Points 1) j.succ) := by
    ext j; exact j.elim0
  rw [e, ← h1, ← h2]
  exact h3

/-- **Seed ⇒ phase correlations coincide with the unselected ones.** -/
theorem corr_eq_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) {n : ℕ} (a : Fin n → T.Tag)
    (x : Points n) (hx : x ∈ WilsonFamily.separated n) (i : T.Character) :
    T.correlation (some i) a x = T.correlation none a x := by
  cases n with
  | zero => exact corr_eq_zero_often hT Sd hvolS L a x i
  | succ m => exact corr_eq_succ_often hT Sd hvolS L a x hx i

/-- **Seed ⇒ a single phase.** -/
theorem subsingleton_of_seedData_often (hT : WilsonTrajectory B C) (Sd : OftenSeed C)
    (hvolS : ∀ k, volumes k ∈ Sd.Pi ∧ 2 * Sd.ell ≤ (C.period (volumes k)).val)
    (L : ContinuumLimit lattice values volumes T) : Subsingleton T.Character :=
  ⟨fun i j => L.phaseCorrelations.separates (funext fun w =>
    (corr_eq_often hT Sd hvolS L _ _ (SinglePhase.word_separated w) i).trans
      (corr_eq_often hT Sd hvolS L _ _ (SinglePhase.word_separated w) j).symm)⟩

end SPhase

/-! ## 6. The curve -/

namespace YMGap.Join
open OpenAI YangMills YangMills.Wilson YangMillsMassGap MeasureTheory Set Filter
open scoped Topology

variable {g : GaugeGroup} {run : Construction g} {B : Maxwell.Reference g}

/-- The box test at one box of `L⁴` sites: `2 log Z(L × (2L)³) - log Z((2L)⁴) ≤ 0.058`. -/
def Box (g : GaugeGroup) (β : ℝ) (L : ℕ) : Prop := E8.seed0 (SeedPublic.Fw g β) L ≤ 0.058

/-- The four positions of the short side give the same test. -/
theorem seedAt_of_box {β : ℝ} (hβ : 0 < β) {L : ℕ} (h : Box g β L) : SeedPublic.SeedAt g β L 0.058 :=
  ⟨h, (SylWilson.seed1_eq _ hβ.le L).trans_le h, (SylWilson.seed2_eq _ hβ.le L).trans_le h,
    (SylWilson.seed3_eq _ hβ.le L).trans_le h⟩

/-- **One box controls the curve, at infinitely many meshes.** For infinitely many periods and, for each of them, infinitely many meshes,
suppose one box of at least 256 sites and physical length at most `ell` passes the test. Then along some sequence of periods the continuum
theory has one vacuum, the energy density decays on the lattice uniformly in the cutoffs, and the mass is positive and finite. -/
theorem curve_of_often (hR : run.Realizes B) {ell : ℝ} (hell : 0 < ell)
    (h : ∃ᶠ p in atTop, ∃ᶠ N in atTop, ∃ L : ℕ, 256 ≤ L ∧ run.family.mesh N * L ≤ ell ∧ Box g (run.family.beta N p) L) :
    ∃ (p : ℕ → ℕ) (hp : StrictMono p) (v : run.family.Token) (gap M : ℝ),
      Subsingleton (run.refine p hp).hierarchy.Character ∧
      (run.refine p hp).hierarchy.project v = energy (run.refine p hp).hierarchy ∧
      Lat.LatticeDecay run.family v (p ∘ (run.refine p hp).indices) ∧ 0 < gap ∧ gap < M ∧
      (run.refine p hp).hierarchy.theory.energyMomentum.projection {q | 0 < time q ∧ time q < gap} = 0 ∧
      (run.refine p hp).hierarchy.theory.energyMomentum.projection {q | 0 < time q ∧ time q < M} ≠ 0 := by
  let S : OftenSeed run.family :=
    { ell := 560 * ell
      Pi := {p | ∃ᶠ N in atTop, ∃ L : ℕ, 256 ≤ L ∧ run.family.mesh N * L ≤ ell ∧ Box g (run.family.beta N p) L}
      ell_pos := by positivity
      infinite := Nat.frequently_atTop_iff_infinite.1 h
      seed := by
        intro p hp
        refine Frequently.mono hp ?_
        rintro N ⟨L, hL, hm, hb⟩
        have hβ := SeedPublic.beta_pos hR.1 N p
        refine ⟨560 * L, by omega, E7SYL.pregain (SylWilson.sylPurity g _ hβ) hL le_rfl (seedAt_of_box hβ hb), ?_⟩
        push_cast; nlinarith }
  have hinf : {p | p ∈ S.Pi ∧ 2 * S.ell ≤ (run.family.period p).val}.Infinite := by
    have hfin : {p : ℕ | ¬ 2 * S.ell ≤ (run.family.period p).val}.Finite := by
      refine (Set.finite_lt_nat ⌈2 * S.ell⌉₊).subset fun p hp => ?_
      simp only [Set.mem_setOf_eq, not_le] at hp ⊢
      have h1 : p ≤ (run.family.period p).val := run.family.periodStrict.id_le p
      have h2 : ((run.family.period p).val : ℝ) < ⌈2 * S.ell⌉₊ := hp.trans_le (Nat.le_ceil _)
      exact_mod_cast (Nat.cast_le.2 h1).trans_lt h2
    refine (S.infinite.diff hfin).mono fun p hp => ⟨hp.1, ?_⟩
    simpa using hp.2
  obtain ⟨p, hp, hpS⟩ : ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ k, p k ∈ S.Pi ∧ 2 * S.ell ≤ (run.family.period (p k)).val :=
    ⟨Nat.nth _, Nat.nth_strictMono hinf, fun k => Nat.nth_mem_of_infinite hinf k⟩
  obtain ⟨lattice, values, hF, hall⟩ := hR.2
  have L := hall p hp
  set T := (run.refine p hp).hierarchy
  have hgap := (HB114.bridge_seedData_often hR.1 S (fun k => hpS _) L).1
  have hsub : Subsingleton T.Character := SPhase.subsingleton_of_seedData_often hR.1 S (fun k => hpS _) L
  obtain ⟨W⟩ := L.ward
  obtain ⟨P⟩ := L.vacuumSectors
  obtain ⟨v, hv⟩ := Lat.energy_token T L.reconstruction
  have hg : ∃ gap : ℝ, 0 < gap ∧ T.theory.energyMomentum.projection {q | 0 < time q ∧ time q < gap} = 0 :=
    ⟨_, hgap.1, hgap.2⟩
  obtain ⟨gap, M, h0, h1, h2, h3⟩ := mass_of_energy_decay T L.reconstruction L.trace W P
    ((mass_gap_iff_energy_decay T L.reconstruction L.trace W P).1 hg)
  exact ⟨p, hp, v, gap, M, hsub, hv, Lat.lattice_decay_of_gap T L.reconstruction L.trace W P hF
    (hp.comp (run.refine p hp).increasing) L.pointwise hv hg, h0, h1, h2, h3⟩

end YMGap.Join
end

#print axioms YMGap.Join.curve_of_often

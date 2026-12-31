import YMGap.Definitions
import YMGap.Labels
import YMGap.Support
import YMGap.Dense
import YMGap.Kernel
import YMGap.Laplace
import YMGap.Transfer

open OpenAI YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff
noncomputable section

namespace YMGap.Cont

def Lab : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms → T.fields.Faithful →
    (∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) →
    ∀ l : L.carrier, ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → L.carrier),
      ∀ a : Spacetime, T.poincare.onLabels (T.poincare.pureTranslation a) l =
        ∑ j, MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j

def Four : Prop :=
  ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ),
    (∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖B f‖ ≤ A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) →
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ f : Fin n → YangMills.TestFunction,
        ∫ a, h a * B (fun i => if k ≤ i then compSubConstCLM ℂ a (f i) else f i) = 0) →
    ∃ G : (Fin n → ℂ) → (Fin n → Space) → ℂ,
      (∀ X, DifferentiableOn ℂ (fun z => G z X) (Hierarchy.orderedTube n)) ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) ∧
      (∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
        (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
          ‖G z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
      ∀ height : Fin n → ℝ, StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
        Tendsto (fun r => ∫ x : Points n, G (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (B tests))

def Supp : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms →
    (∀ l : L.carrier, ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → L.carrier),
      ∀ a : Spacetime, T.poincare.onLabels (T.poincare.pureTranslation a) l =
        ∑ j, MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j) →
    ∀ (n : ℕ) (l : Fin n → L.carrier), ∃ B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ,
    (∀ f, B f = T.fields.vacuumExpectation l f) ∧
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ f : Fin n → YangMills.TestFunction,
        ∫ a, h a * B (fun i => if k ≤ i then compSubConstCLM ℂ a (f i) else f i) = 0)

def Den : Prop :=
  ∀ n : ℕ, Dense (Submodule.span ℂ {F : 𝓢(Points n, ℂ) | ∃ f : Fin n → YangMills.TestFunction,
      ∀ x, F x = Hierarchy.tensorTest f x} : Set 𝓢(Points n, ℂ))

def Ker : Prop :=
  ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ),
    (∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖B f‖ ≤ A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) →
    ∃ Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ,
    ∀ f : Fin n → YangMills.TestFunction, ∃ F : 𝓢(Points n, ℂ),
      (∀ x, F x = Hierarchy.tensorTest f x) ∧ Λ F = B f

def Lapl : Prop :=
  ∀ (n : ℕ) (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ),
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ F : 𝓢(Points n, ℂ),
        ∫ a, h a * Λ (compSubConstCLM ℂ (WithLp.toLp 2 fun i => if k ≤ i then a else 0) F) = 0) →
    ∃ G : (Fin n → ℂ) → (Fin n → Space) → ℂ,
      (∀ X, DifferentiableOn ℂ (fun z => G z X) (Hierarchy.orderedTube n)) ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) ∧
      (∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
        (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
          ‖G z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
      ∀ height : Fin n → ℝ, StrictMono height → ∀ F : 𝓢(Points n, ℂ),
        Tendsto (fun r => ∫ x : Points n, G (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * F x) (𝓝[>] 0) (𝓝 (Λ F))

def Trans : Prop :=
  ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ) (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ),
    Dense (Submodule.span ℂ {F : 𝓢(Points n, ℂ) | ∃ f : Fin n → YangMills.TestFunction,
      ∀ x, F x = Hierarchy.tensorTest f x} : Set 𝓢(Points n, ℂ)) →
    (∀ f : Fin n → YangMills.TestFunction, ∃ F : 𝓢(Points n, ℂ),
      (∀ x, F x = Hierarchy.tensorTest f x) ∧ Λ F = B f) →
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ f : Fin n → YangMills.TestFunction,
        ∫ a, h a * B (fun i => if k ≤ i then compSubConstCLM ℂ a (f i) else f i) = 0) →
    ∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ F : 𝓢(Points n, ℂ),
        ∫ a, h a * Λ (compSubConstCLM ℂ (WithLp.toLp 2 fun i => if k ≤ i then a else 0) F) = 0

theorem lab : Lab := by
  intro H L T hT hf hV l
  exact YMGap.Labels.labels hT hf hV l

open YMGap.Support in
theorem supp : Supp := by
  intro H L T hT hP n l
  exact ⟨form T hT l, fun _ => rfl, fun k h U hU hUc h0 f => vev_support T hT hP l k h hU hUc h0 f⟩

theorem den : Den :=
  fun n => YMGap.Dense.products_dense n

theorem kern : Ker := by
  intro n B hB
  obtain ⟨Λ, h⟩ := YMGap.Kernel.kernel n B hB
  exact ⟨Λ, fun f => ⟨YMGap.Kernel.tensorS f, fun _ => rfl, h f⟩⟩

theorem lapl : Lapl := by
  intro n Λ hΛ
  exact YMGap.Laplace.laplace_smooth n Λ hΛ

open YMGap.Transfer in
theorem trans : Trans := by
  intro n B Λ hD hΛ hs k h U hU hUc h0 F
  refine transfer Λ k h hD (fun F hF => ?_) F
  obtain ⟨f, hf⟩ := hF
  rw [← hs k h U hU hUc h0 f]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  obtain ⟨F', hF', hF1⟩ := hΛ fun i => if k ≤ i then SchwartzMap.compSubConstCLM ℂ a (f i) else f i
  rw [← hF1]
  congr 2
  ext x
  rw [hF', ← tensor_shift, SchwartzMap.compSubConstCLM_apply]
  exact hf _

theorem four : Den → Ker → Lapl → Trans → Four := by
  intro h1 h2 h3 h4 n B hB hs
  obtain ⟨Λ, hΛ⟩ := h2 n B hB
  obtain ⟨G, ha, hsm, hg, hb⟩ := h3 n Λ (h4 n B Λ (h1 n) hΛ hs)
  refine ⟨G, ha, hsm, hg, fun height hh tests => ?_⟩
  obtain ⟨F, hF, hF1⟩ := hΛ tests
  rw [← hF1]
  refine (hb height hh F).congr fun r => ?_
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hF])

end YMGap.Cont

end

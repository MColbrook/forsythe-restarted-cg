module

public import RestartedCG.CanonicalFaceReturnCubeZeroStatement
public import RestartedCG.CanonicalZeroExtension
public import RestartedCG.FiniteAffineWeightChart
public import RestartedCG.CanonicalCoreReturnSquareZero
public import RestartedCG.CanonicalAffineZeroWeightRow

@[expose] public section


open Polynomial ProofProject
open scoped BigOperators

namespace RestartedCG

theorem canonicalFaceReturnCubeZero.{u} : CanonicalFaceReturnCubeZero.{u} := by
  intro ι _ _ S s lam p x mu ws w T H P u G hd₀ hd₁ hH₀ hH₁eq hInside hOutside
  let E := extendWeightsByZero S
  let Tc := generalMonicSquaredWeightMap s mu
  let Hc := canonicalMonicEnergy s mu
  let Pc := canonicalMonicPolynomial s mu
  let W := reconstructUnitWeights (p : ι)
  let D := weightCoordinatesWithout (p : ι)
  let Wc := reconstructUnitWeights p
  let Dc := weightCoordinatesWithout p
  let V := {i : ι // i ≠ (p : ι)} → ℝ
  let Vc := {i : ↥S // i ≠ p} → ℝ
  let Gc : Vc → Vc := Dc ∘ Tc ∘ Tc ∘ Wc
  let idx (i : {i : ι // i ≠ (p : ι)}) (hi : (i : ι) ∈ S) : {j : ↥S // j ≠ p} :=
    ⟨⟨i, hi⟩, fun he ↦ i.property (congrArg Subtype.val he)⟩
  let ridx (i : {i : ↥S // i ≠ p}) : {j : ι // j ≠ (p : ι)} :=
    ⟨i.val.val, fun he ↦ i.property (Subtype.ext he)⟩
  let L : Vc →L[ℝ] V :=
    ContinuousLinearMap.pi fun i ↦
      if hi : (i : ι) ∈ S then ContinuousLinearMap.proj (idx i hi) else 0
  let pull (v : V) (i : {i : ↥S // i ≠ p}) := v (ridx i)
  have hL_in (v : Vc) (i : {i : ι // i ≠ (p : ι)}) (hi : (i : ι) ∈ S) :
      L v i = v (idx i hi) := by
    change ((if h : (i : ι) ∈ S then ContinuousLinearMap.proj (idx i h) else 0) : Vc →L[ℝ] ℝ) v = v (idx i hi)
    rw [dif_pos hi] <;> rfl
  have hL_out (v : Vc) (i : {i : ι // i ≠ (p : ι)}) (hi : (i : ι) ∉ S) :
      L v i = 0 := by
    change ((if h : (i : ι) ∈ S then ContinuousLinearMap.proj (idx i h) else 0) : Vc →L[ℝ] ℝ) v = 0
    rw [dif_neg hi] <;> rfl
  have hDE (a : ↥S → ℝ) : D (E a) = L (Dc a) := by
    funext i
    by_cases hi : (i : ι) ∈ S
    · rw [hL_in _ _ hi]
      change (if h : (i : ι) ∈ S then a ⟨i, h⟩ else 0) = a (idx i hi)
      rw [dif_pos hi]
    · rw [hL_out _ _ hi]
      change (if h : (i : ι) ∈ S then a ⟨i, h⟩ else 0) = 0
      rw [dif_neg hi]
  obtain ⟨_, _, hWD, hW, hD, _⟩ := finiteAffineWeightChart (p : ι)
  obtain ⟨hSumC, hDcWc, _, hWc, hDc, _⟩ := finiteAffineWeightChart p
  have hWE (v : Vc) : W (L v) = E (Wc v) := by
    have hsum := (canonicalZeroExtension S s lam (Wc v)).1 (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at hsum
    have hPr : D (E (Wc v)) = L v := (hDE _).trans (congrArg L (hDcWc v))
    rw [← hPr]
    exact hWD _ (hsum.trans (hSumC v))
  have hu : u = L x := by
    change D (E (Wc x)) = L x
    exact (hDE _).trans (congrArg L (hDcWc x))
  have hWu : W u = w := by rw [hu, hWE]
  have hGram (a : ↥S → ℝ) : finiteMomentGram s lam (E a) = finiteMomentGram s mu a :=
    (canonicalZeroExtension S s lam a).2.1
  have hPoly (a : ↥S → ℝ) : P (E a) = Pc a :=
    (canonicalZeroExtension S s lam a).2.2.2.1
  have hEnergy (a : ↥S → ℝ) : H (E a) = Hc a :=
    (canonicalZeroExtension S s lam a).2.2.2.2.2.1
  have hTlift (a : ↥S → ℝ) : T (E a) = E (Tc a) := by
    funext i
    by_cases hi : i ∈ S
    · change E a i * (P (E a)).eval (lam i) ^ 2 / H (E a) = E (Tc a) i
      simp only [hPoly, hEnergy, E, extendWeightsByZero, dif_pos hi]
      rfl
    · change E a i * (P (E a)).eval (lam i) ^ 2 / H (E a) = E (Tc a) i
      simp [E, extendWeightsByZero, hi]
  have hdC₀ : (finiteMomentGram s mu ws).det ≠ 0 := by rwa [show w = E ws from rfl, hGram] at hd₀
  have hdC₁ : (finiteMomentGram s mu (Tc ws)).det ≠ 0 := by
    rwa [show w = E ws from rfl, hTlift, hGram] at hd₁
  have hHC₀ : Hc ws ≠ 0 := by rwa [show w = E ws from rfl, hEnergy] at hH₀
  have hHCe : Hc (Tc ws) = Hc ws := by rwa [show w = E ws from rfl, hTlift, hEnergy, hEnergy] at hH₁eq
  have hHC₁ : Hc (Tc ws) ≠ 0 := hHCe ▸ hHC₀
  have hCProd (i : ↥S) : (Pc ws).eval (mu i) * (Pc (Tc ws)).eval (mu i) = Hc (Tc ws) := by
    have h := hInside i i.property
    rwa [show w = E ws from rfl, hTlift, hPoly, hPoly, hEnergy] at h
  obtain ⟨hGcFix, hGcSquare⟩ :=
    canonicalCoreReturnSquareZero s mu p x hdC₀ hdC₁ hHC₀ hHCe hCProd
  have hConj : G ∘ L = L ∘ Gc := by
    funext a
    change D (T (T (W (L a)))) = L (Dc (Tc (Tc (Wc a))))
    rw [hWE, hTlift, hTlift, hDE]
  have hGFix : G u = u := by
    rw [hu]
    change (G ∘ L) x = L x
    rw [hConj]
    change L (Gc x) = L x
    exact congrArg L hGcFix
  have hH₁ : H (T w) ≠ 0 := hH₁eq ▸ hH₀
  have hTa : AnalyticAt ℝ T w := analyticAt_generalMonicSquaredWeightMap s lam hd₀ hH₀
  have hT₂ : AnalyticAt ℝ (T ∘ T) w :=
    (analyticAt_generalMonicSquaredWeightMap s lam hd₁ hH₁).comp hTa
  have hGa : AnalyticAt ℝ G u := by
    have hT₂' : AnalyticAt ℝ (T ∘ T) (W u) := hWu.symm ▸ hT₂
    have hInner : AnalyticAt ℝ ((T ∘ T) ∘ W) u := hT₂'.comp (hW u)
    have hOuter : AnalyticAt ℝ D (((T ∘ T) ∘ W) u) := hD _
    have h := hOuter.comp hInner
    exact h
  have hTca : AnalyticAt ℝ Tc ws := analyticAt_generalMonicSquaredWeightMap s mu hdC₀ hHC₀
  have hTc₂ : AnalyticAt ℝ (Tc ∘ Tc) ws :=
    (analyticAt_generalMonicSquaredWeightMap s mu hdC₁ hHC₁).comp hTca
  have hGca : AnalyticAt ℝ Gc x := by
    have hInner : AnalyticAt ℝ ((Tc ∘ Tc) ∘ Wc) x := hTc₂.comp (hWc x)
    have hOuter : AnalyticAt ℝ Dc (((Tc ∘ Tc) ∘ Wc) x) := hDc _
    have h := hOuter.comp hInner
    exact h
  let A := fderiv ℝ G u
  let Ac := fderiv ℝ Gc x
  let N := A - 1
  let Nc := Ac - 1
  have hA : HasFDerivAt G A (L x) := hu ▸ hGa.differentiableAt.hasFDerivAt
  have hAc : HasFDerivAt Gc Ac x := hGca.differentiableAt.hasFDerivAt
  have hDer := hA.comp x L.hasFDerivAt
  rw [hConj] at hDer
  have hDerEq := hDer.fderiv.symm.trans (L.hasFDerivAt.comp x hAc).fderiv
  have hComm (z : Vc) : N (L z) = L (Nc z) := by
    have hj := DFunLike.congr_fun hDerEq z
    change A (L z) = L (Ac z) at hj
    simp only [N, Nc, sub_apply, one_apply_eq_self, map_sub, hj]
  have hOut (z : V) (i : {i : ι // i ≠ (p : ι)}) (hi : (i : ι) ∉ S) : (N z) i = 0 := by
    have hui : u i = 0 := by
      change E ws i = 0
      exact dif_neg hi
    have hq := hOutside i hi
    rw [← hWu] at hq hd₀ hd₁ hH₀ hH₁
    have hRow := canonicalAffineZeroWeightRow s lam (p : ι) u i hd₀ hd₁ hH₀ hH₁ hui hq z
    change (A z) i - z i = 0
    exact sub_eq_zero.mpr hRow
  have hRange (z : V) : L (pull (N z)) = N z := by
    funext i
    by_cases hi : (i : ι) ∈ S
    · rw [hL_in _ _ hi]
    · rw [hL_out _ _ hi, hOut _ _ hi]
  have hNc (z : Vc) : Nc (Nc z) = 0 := by
    rw [pow_two] at hGcSquare
    exact DFunLike.congr_fun hGcSquare z
  refine ⟨hGFix, ?_⟩
  change N ^ 3 = 0
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
  ext z i
  change N (N (N z)) i = 0
  rw [← hRange z, hComm, hComm, hNc, map_zero, Pi.zero_apply]

end RestartedCG

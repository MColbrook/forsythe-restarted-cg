module

public import RestartedCG.QuarticExampleWeightConjugacyStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

theorem prescribedWeightConjugacyFirstJet : PrescribedWeightConjugacyFirstJet := by
  intro X Y _ _ _ _ C S F Gsc Gwt z D
  dsimp only
  intro hS0 hS hC hF hConj
  let Φ := (ContinuousLinearMap.fst ℝ ℝ Y).smulRight (Gwt (C 0 z)) +
    ContinuousLinearMap.snd ℝ ℝ Y
  have hPlus : HasDerivAt (fun t : ℝ ↦ t / (1 + t)) 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_add 1) (by norm_num)
    have hFun : (id : ℝ → ℝ) / (fun t ↦ 1 + id t) = (fun t ↦ t / (1 + t)) := rfl
    rw [hFun] at h
    norm_num at h
    exact h
  have htC₀ : HasDerivAt (fun t : ℝ ↦ (t, z)) ((1 : ℝ), (0 : X)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z)
  have htC : HasDerivAt (fun t : ℝ ↦ C t z) (D (1, 0)) 0 := by
    simpa only [Function.comp_def] using hC.comp_hasDerivAt 0 htC₀
  have hInner : HasDerivAt (fun t : ℝ ↦ (t, C t z)) ((1 : ℝ), D (1, 0)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk htC
  have hLeft : HasDerivAt (fun t : ℝ ↦ F t (C t z)) (Gwt (C 0 z) + D (1, 0)) 0 := by
    change HasFDerivAt (fun p : ℝ × Y ↦ F p.1 p.2) Φ (0, C 0 z) at hF
    have h := hF.comp_hasDerivAt 0 hInner
    simpa [Φ, Function.comp_def] using h
  have hInnerR := hPlus.prodMk hS
  have hCR : HasFDerivAt (fun p : ℝ × X ↦ C p.1 p.2) D ((0 : ℝ) / (1 + 0), S 0 z) := by
    simpa only [zero_div, hS0] using hC
  have hRight : HasDerivAt (fun t : ℝ ↦ C (t / (1 + t)) (S t z)) (D (1, Gsc z)) 0 := by
    simpa only [Function.comp_def] using hCR.comp_hasDerivAt 0 hInnerR
  have hder := hLeft.unique (hRight.congr_of_eventuallyEq hConj)
  have hp : ((1 : ℝ), Gsc z) = ((1 : ℝ), (0 : X)) + (0, Gsc z) := by simp
  rw [hp, map_add] at hder
  refine ⟨add_right_cancel (hder.trans (add_comm _ _)), ?_⟩
  let A := ContinuousLinearMap.inr ℝ ℝ X
  have hAffine : HasFDerivAt (fun x : X ↦ ((0, x) : ℝ × X)) A z := A.hasFDerivAt
  exact hC.comp z hAffine

theorem prescribedWeightJacobianConjugacy : PrescribedWeightJacobianConjugacy := by
  intro X Y _ _ _ _ C D Gsc Gwt aSc aWt z Jsc Jwt D' hZero hC hD hSc hWt hConj ha
  have hL := hWt.comp z hC
  have hR := (hD.clm_apply hSc).congr_of_eventuallyEq hConj
  have hEquiv := hL.unique hR
  have hVisible := (aWt.hasFDerivAt.comp z hC).unique (aSc.hasFDerivAt.congr_of_eventuallyEq ha)
  refine ⟨?_, hVisible⟩
  simpa only [hZero, map_zero, add_zero] using hEquiv

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightConjugacyFirstJet
#print axioms ForsytheCG.prescribedWeightJacobianConjugacy

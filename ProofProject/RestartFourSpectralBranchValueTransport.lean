module

public import ProofProject.RestartFourSpectralBranchTangentAlphaSlopeCells
public import ProofProject.RestartFourSpectralBranchTangentSlopeCells
public import ProofProject.RestartFourEndpointSpectralBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-!
# Tight spectral-cell values on the critical branch

The specified parameter interval has width `2 * 10⁻¹²`.  This module transports
the already certified left-endpoint values using the certified first slopes.
-/

namespace ProofProject

noncomputable section

open Set

private theorem restartFourSpectralCell_increment_bounds
    {f slope : ℝ → ℝ} {lower upper : ℝ}
    (hd : ∀ q ∈ restartFourQInterval, HasDerivAt f (slope q) q)
    (hs : ∀ q ∈ restartFourQInterval, slope q ∈ Icc lower upper)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    lower * (q - restartFourQLowerEndpoint) ≤
        f q - f restartFourQLowerEndpoint ∧
      f q - f restartFourQLowerEndpoint ≤
        upper * (q - restartFourQLowerEndpoint) := by
  have hconvex : Convex ℝ restartFourQInterval := by
    change Convex ℝ (Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ))
    exact convex_Icc _ _
  have hcont : ContinuousOn f restartFourQInterval := by
    intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ f (interior restartFourQInterval) := by
    intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hqLower : restartFourQLowerEndpoint ≤ q := by
    simpa [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] using hq.1
  constructor
  · exact hconvex.mul_sub_le_image_sub_of_le_deriv
      hcont hdiffOn
      (fun x hx => by
        rw [(hd x (interior_subset hx)).deriv]
        exact (hs x (interior_subset hx)).1)
      restartFourQLowerEndpoint restartFourQLowerEndpoint_mem q hq hqLower
  · exact hconvex.image_sub_le_mul_sub_of_deriv_le
      hcont hdiffOn
      (fun x hx => by
        rw [(hd x (interior_subset hx)).deriv]
        exact (hs x (interior_subset hx)).2)
      restartFourQLowerEndpoint restartFourQLowerEndpoint_mem q hq hqLower

/-- Tight values of all fifteen scalar spectral cells throughout the specified
critical interval.  The order matches `RestartFourSpectralCellJets`. -/
theorem restartFourCriticalSpectralCellValueBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    let c := restartFourCriticalSpectralCellJets hb q
    c.n0.value ∈ Icc (-664.657204892 : ℝ) (-664.657204890 : ℝ) ∧
    c.n1.value ∈ Icc (0.0770325095800 : ℝ) (0.0770325095802 : ℝ) ∧
    c.dn0.value ∈ Icc (559.935754790 : ℝ) (559.935754794 : ℝ) ∧
    c.dn1.value ∈ Icc (0.198205956691 : ℝ) (0.198205956694 : ℝ) ∧
    c.t00.value ∈ Icc (-202764.0688261 : ℝ) (-202764.0688259 : ℝ) ∧
    c.t01.value ∈ Icc (30.2522304873 : ℝ) (30.2522304876 : ℝ) ∧
    c.t10.value ∈ Icc (245367.2076810 : ℝ) (245367.2076814 : ℝ) ∧
    c.t11.value ∈ Icc (-21.6853346163 : ℝ) (-21.6853346162 : ℝ) ∧
    c.ta00.value ∈ Icc (-54080.6130222 : ℝ) (-54080.6130220 : ℝ) ∧
    c.ta01.value ∈ Icc (-21.2006518022 : ℝ) (-21.2006518021 : ℝ) ∧
    c.ta10.value ∈ Icc (311467.6982057 : ℝ) (311467.6982063 : ℝ) ∧
    c.ta11.value ∈ Icc (2.0498980570 : ℝ) (2.0498980571 : ℝ) ∧
    c.kappa.value ∈ Icc (-125.3530577469 : ℝ) (-125.3530577466 : ℝ) ∧
    c.ell0.value ∈ Icc (46.9003267691 : ℝ) (46.9003267693 : ℝ) ∧
    c.ell1.value ∈ Icc (-65.3487873806 : ℝ) (-65.3487873804 : ℝ) := by
  let C := fun t ↦ restartFourCriticalSpectralCellJets hb t
  let V := fun t ↦ restartFourSpectralReducedCellValues t
    (restartFourCriticalAlpha hb t)
    (restartFourMinusRootBranch t 2)
    (restartFourMinusRootBranch t 5)
    (restartFourExternalScalar t 0)
    (restartFourExternalScalar t 1)
  have hwidth : 0 ≤ q - restartFourQLowerEndpoint ∧
      q - restartFourQLowerEndpoint ≤ (2 / 1000000000000 : ℝ) := by
    norm_num [restartFourQInterval, restartFourQLowerEndpoint,
      restartFourQUpperEndpoint] at hq ⊢
    constructor <;> linarith
  have hprimitive (t : ℝ) (ht : t ∈ restartFourQInterval) :=
    restartFourCriticalSpectralPrimitiveSlopeBounds hb ht
  have htangent (t : ℝ) (ht : t ∈ restartFourQInterval) :=
    restartFourCriticalSpectralTangentSlopeBounds hb ht
  have htangentAlpha (t : ℝ) (ht : t ∈ restartFourQInterval) :=
    restartFourCriticalSpectralTangentAlphaSlopeBounds hb ht
  have hreal (t : ℝ) (ht : t ∈ restartFourQInterval) :=
    restartFourCriticalSpectralCellJets_realizesAt hb ht

  have hn0inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).n0.value) (slope := fun t ↦ (C t).n0.slope)
    (fun t ht ↦ (hreal t ht).n0.1) (fun t ht ↦ (hprimitive t ht).1) hq
  have hn1inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).n1.value) (slope := fun t ↦ (C t).n1.slope)
    (fun t ht ↦ (hreal t ht).n1.1) (fun t ht ↦ (hprimitive t ht).2.1) hq
  have hdn0inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).dn0.value) (slope := fun t ↦ (C t).dn0.slope)
    (fun t ht ↦ (hreal t ht).dn0.1) (fun t ht ↦ (hprimitive t ht).2.2.1) hq
  have hdn1inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).dn1.value) (slope := fun t ↦ (C t).dn1.slope)
    (fun t ht ↦ (hreal t ht).dn1.1) (fun t ht ↦ (hprimitive t ht).2.2.2.1) hq
  have ht00inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).t00.value) (slope := fun t ↦ (C t).t00.slope)
    (fun t ht ↦ (hreal t ht).t00.1) (fun t ht ↦ (htangent t ht).1) hq
  have ht01inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).t01.value) (slope := fun t ↦ (C t).t01.slope)
    (fun t ht ↦ (hreal t ht).t01.1) (fun t ht ↦ (htangent t ht).2.1) hq
  have ht10inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).t10.value) (slope := fun t ↦ (C t).t10.slope)
    (fun t ht ↦ (hreal t ht).t10.1) (fun t ht ↦ (htangent t ht).2.2.1) hq
  have ht11inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).t11.value) (slope := fun t ↦ (C t).t11.slope)
    (fun t ht ↦ (hreal t ht).t11.1) (fun t ht ↦ (htangent t ht).2.2.2) hq
  have hta00inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).ta00.value) (slope := fun t ↦ (C t).ta00.slope)
    (fun t ht ↦ (hreal t ht).ta00.1) (fun t ht ↦ (htangentAlpha t ht).1) hq
  have hta01inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).ta01.value) (slope := fun t ↦ (C t).ta01.slope)
    (fun t ht ↦ (hreal t ht).ta01.1) (fun t ht ↦ (htangentAlpha t ht).2.1) hq
  have hta10inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).ta10.value) (slope := fun t ↦ (C t).ta10.slope)
    (fun t ht ↦ (hreal t ht).ta10.1) (fun t ht ↦ (htangentAlpha t ht).2.2.1) hq
  have hta11inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).ta11.value) (slope := fun t ↦ (C t).ta11.slope)
    (fun t ht ↦ (hreal t ht).ta11.1) (fun t ht ↦ (htangentAlpha t ht).2.2.2) hq
  have hkinc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).kappa.value) (slope := fun t ↦ (C t).kappa.slope)
    (fun t ht ↦ (hreal t ht).kappa.1)
    (fun t ht ↦ (hprimitive t ht).2.2.2.2.1) hq
  have he0inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).ell0.value) (slope := fun t ↦ (C t).ell0.slope)
    (fun t ht ↦ (hreal t ht).ell0.1)
    (fun t ht ↦ (hprimitive t ht).2.2.2.2.2.1) hq
  have he1inc := restartFourSpectralCell_increment_bounds
    (f := fun t ↦ (V t).ell1.value) (slope := fun t ↦ (C t).ell1.slope)
    (fun t ht ↦ (hreal t ht).ell1.1)
    (fun t ht ↦ (hprimitive t ht).2.2.2.2.2.2) hq

  have hn0left : (V restartFourQLowerEndpoint).n0.value ∈
      Icc (-664.6572048908460 : ℝ) (-664.6572048908457 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_normal0_certified hb
  have hn1left : (V restartFourQLowerEndpoint).n1.value ∈
      Icc (0.0770325095801181 : ℝ) (0.0770325095801184 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_normal1_certified hb
  have hdn0left : (V restartFourQLowerEndpoint).dn0.value ∈
      Icc (559.9357547912670 : ℝ) (559.9357547912680 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_normalAlpha0_certified hb
  have hdn1left : (V restartFourQLowerEndpoint).dn1.value ∈
      Icc (0.1982059566926241 : ℝ) (0.1982059566926245 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_normalAlpha1_certified hb
  have ht00left : (V restartFourQLowerEndpoint).t00.value ∈
      Icc (-202764.0688260586834773 : ℝ) (-202764.0688260585574919 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_tangent00_certified hb
  have ht01left : (V restartFourQLowerEndpoint).t01.value ∈
      Icc (30.252230487522805 : ℝ) (30.252230487522824 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_tangent01_certified hb
  have ht10left : (V restartFourQLowerEndpoint).t10.value ∈
      Icc (245367.2076813542 : ℝ) (245367.2076813546 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_tangent10_certified hb
  have ht11left : (V restartFourQLowerEndpoint).t11.value ∈
      Icc (-21.6853346162471 : ℝ) (-21.6853346162467 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_tangent11_certified hb
  have hta00left : (V restartFourQLowerEndpoint).ta00.value ∈
      Icc (-54080.613022166 : ℝ) (-54080.613022163 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_tangentAlpha00_certified hb
  have hta01left : (V restartFourQLowerEndpoint).ta01.value ∈
      Icc (-21.200651802194 : ℝ) (-21.200651802192 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_tangentAlpha01_certified hb
  have hta10left : (V restartFourQLowerEndpoint).ta10.value ∈
      Icc (311467.69820622 : ℝ) (311467.69820624 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_tangentAlpha10_certified hb
  have hta11left : (V restartFourQLowerEndpoint).ta11.value ∈
      Icc (2.04989805702 : ℝ) (2.04989805704 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_tangentAlpha11_certified hb
  have hkleft : (V restartFourQLowerEndpoint).kappa.value ∈
      Icc (-125.353057746707 : ℝ) (-125.353057746706 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_kappa_certified hb
  have he0left : (V restartFourQLowerEndpoint).ell0.value ∈
      Icc (46.900326769195 : ℝ) (46.900326769196 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_ell0_certified hb
  have he1left : (V restartFourQLowerEndpoint).ell1.value ∈
      Icc (-65.348787380502 : ℝ) (-65.348787380501 : ℝ) := by
    simpa [V, restartFourSpectralReducedCellValues] using
      restartFourLeft_ell1_certified hb

  have hn0 : (V q).n0.value ∈
      Icc (-664.657204892 : ℝ) (-664.657204890 : ℝ) := by
    norm_num at hn0inc hn0left ⊢
    constructor <;>
      linarith only [hn0inc.1, hn0inc.2, hn0left.1, hn0left.2,
        hwidth.1, hwidth.2]
  have hn1 : (V q).n1.value ∈
      Icc (0.0770325095800 : ℝ) (0.0770325095802 : ℝ) := by
    norm_num at hn1inc hn1left ⊢
    constructor <;>
      linarith only [hn1inc.1, hn1inc.2, hn1left.1, hn1left.2,
        hwidth.1, hwidth.2]
  have hdn0 : (V q).dn0.value ∈
      Icc (559.935754790 : ℝ) (559.935754794 : ℝ) := by
    norm_num at hdn0inc hdn0left ⊢
    constructor <;>
      linarith only [hdn0inc.1, hdn0inc.2, hdn0left.1, hdn0left.2,
        hwidth.1, hwidth.2]
  have hdn1 : (V q).dn1.value ∈
      Icc (0.198205956691 : ℝ) (0.198205956694 : ℝ) := by
    norm_num at hdn1inc hdn1left ⊢
    constructor <;>
      linarith only [hdn1inc.1, hdn1inc.2, hdn1left.1, hdn1left.2,
        hwidth.1, hwidth.2]
  have ht00 : (V q).t00.value ∈
      Icc (-202764.0688261 : ℝ) (-202764.0688259 : ℝ) := by
    norm_num at ht00inc ht00left ⊢
    constructor <;>
      linarith only [ht00inc.1, ht00inc.2, ht00left.1, ht00left.2,
        hwidth.1, hwidth.2]
  have ht01 : (V q).t01.value ∈
      Icc (30.2522304873 : ℝ) (30.2522304876 : ℝ) := by
    norm_num at ht01inc ht01left ⊢
    constructor <;>
      linarith only [ht01inc.1, ht01inc.2, ht01left.1, ht01left.2,
        hwidth.1, hwidth.2]
  have ht10 : (V q).t10.value ∈
      Icc (245367.2076810 : ℝ) (245367.2076814 : ℝ) := by
    norm_num at ht10inc ht10left ⊢
    constructor <;>
      linarith only [ht10inc.1, ht10inc.2, ht10left.1, ht10left.2,
        hwidth.1, hwidth.2]
  have ht11 : (V q).t11.value ∈
      Icc (-21.6853346163 : ℝ) (-21.6853346162 : ℝ) := by
    norm_num at ht11inc ht11left ⊢
    constructor <;>
      linarith only [ht11inc.1, ht11inc.2, ht11left.1, ht11left.2,
        hwidth.1, hwidth.2]
  have hta00 : (V q).ta00.value ∈
      Icc (-54080.6130222 : ℝ) (-54080.6130220 : ℝ) := by
    norm_num at hta00inc hta00left ⊢
    constructor <;>
      linarith only [hta00inc.1, hta00inc.2, hta00left.1, hta00left.2,
        hwidth.1, hwidth.2]
  have hta01 : (V q).ta01.value ∈
      Icc (-21.2006518022 : ℝ) (-21.2006518021 : ℝ) := by
    norm_num at hta01inc hta01left ⊢
    constructor <;>
      linarith only [hta01inc.1, hta01inc.2, hta01left.1, hta01left.2,
        hwidth.1, hwidth.2]
  have hta10 : (V q).ta10.value ∈
      Icc (311467.6982057 : ℝ) (311467.6982063 : ℝ) := by
    norm_num at hta10inc hta10left ⊢
    constructor <;>
      linarith only [hta10inc.1, hta10inc.2, hta10left.1, hta10left.2,
        hwidth.1, hwidth.2]
  have hta11 : (V q).ta11.value ∈
      Icc (2.0498980570 : ℝ) (2.0498980571 : ℝ) := by
    norm_num at hta11inc hta11left ⊢
    constructor <;>
      linarith only [hta11inc.1, hta11inc.2, hta11left.1, hta11left.2,
        hwidth.1, hwidth.2]
  have hk : (V q).kappa.value ∈
      Icc (-125.3530577469 : ℝ) (-125.3530577466 : ℝ) := by
    norm_num at hkinc hkleft ⊢
    constructor <;>
      linarith only [hkinc.1, hkinc.2, hkleft.1, hkleft.2,
        hwidth.1, hwidth.2]
  have he0 : (V q).ell0.value ∈
      Icc (46.9003267691 : ℝ) (46.9003267693 : ℝ) := by
    norm_num at he0inc he0left ⊢
    constructor <;>
      linarith only [he0inc.1, he0inc.2, he0left.1, he0left.2,
        hwidth.1, hwidth.2]
  have he1 : (V q).ell1.value ∈
      Icc (-65.3487873806 : ℝ) (-65.3487873804 : ℝ) := by
    norm_num at he1inc he1left ⊢
    constructor <;>
      linarith only [he1inc.1, he1inc.2, he1left.1, he1left.2,
        hwidth.1, hwidth.2]
  have hc := hreal q hq
  dsimp only
  rw [← hc.n0.2, ← hc.n1.2, ← hc.dn0.2, ← hc.dn1.2,
    ← hc.t00.2, ← hc.t01.2, ← hc.t10.2, ← hc.t11.2,
    ← hc.ta00.2, ← hc.ta01.2, ← hc.ta10.2, ← hc.ta11.2,
    ← hc.kappa.2, ← hc.ell0.2, ← hc.ell1.2]
  exact ⟨hn0, hn1, hdn0, hdn1, ht00, ht01, ht10, ht11,
    hta00, hta01, hta10, hta11, hk, he0, he1⟩

end

end ProofProject

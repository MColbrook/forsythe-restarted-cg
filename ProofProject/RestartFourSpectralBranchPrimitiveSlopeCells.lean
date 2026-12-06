module

public import ProofProject.RestartFourCriticalAlphaTightRateCertificate
public import ProofProject.RestartFourSpectralDerivativeAssembly

@[expose] public section


/-!
# Primitive total-q spectral-cell slopes on the critical branch

Only the six non-tangent primitive slopes needed by the final spectral jet
assembly are certified here. Each evaluator is the slope of the
scalar jet with the implicit-alpha slope supplied as an input.
-/

namespace ProofProject

noncomputable section

open Set
open RestartFourScalarJet

def restartFourNormalBranchSlopeArithmetic
    (q a alphaSlope x : ℝ) : ℝ :=
  (restartFourDirectNormalPlusJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourNormalAlphaBranchSlopeArithmetic
    (q a alphaSlope x : ℝ) : ℝ :=
  (restartFourDirectNormalPlusAlphaDerivJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourKappaBranchSlopeArithmetic
    (q a alphaSlope h0 h1 : ℝ) : ℝ :=
  (restartFourKappaReducedJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩).slope

def restartFourEllBranchSlopeArithmetic
    (q a alphaSlope h0 h1 x : ℝ) : ℝ :=
  (restartFourEllReducedJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

macro "restart_four_primitive_branch_slope_certificate" : tactic =>
  `(tactic| simp only [
      restartFourNormalBranchSlopeArithmetic,
      restartFourNormalAlphaBranchSlopeArithmetic,
      restartFourKappaBranchSlopeArithmetic,
      restartFourEllBranchSlopeArithmetic,
      restartFourKappaReducedJet, restartFourEllReducedJet,
      restartFourDirectNormalPlusJet,
      restartFourDirectNormalPlusAlphaDerivJet,
      restartFourDeltaQuotientJet, restartFourDeltaPlusJet,
      restartFourPArithmeticDerivJet,
      restartFourQArithmeticDerivJet,
      restartFourPArithmeticJet, restartFourQArithmeticJet,
      restartFourPlusRootQDerivArithmetic,
      restartFourMinusRootQDerivArithmetic,
      restartFourMinusParameterDerivativeArithmetic,
      restartFourPlusParameterDerivativeArithmetic,
      restartFourRDerivativeArithmetic, restartFourRArithmetic,
      restartFourCriticalAlphaTransportLower,
      restartFourCriticalAlphaTransportUpper,
      RestartFourScalarJet.const, RestartFourScalarJet.add,
      RestartFourScalarJet.neg, RestartFourScalarJet.sub,
      RestartFourScalarJet.mul, RestartFourScalarJet.div,
      restartFourC] <;>
    (set_option leancert.trust "kernel" in checked_multivariate_mem))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourNormalBranchSlope0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNormalBranchSlopeArithmetic q a alphaSlope x0 ∈
      Icc (-235.965 : ℝ) (-235.953 : ℝ) := by
  restart_four_primitive_branch_slope_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourNormalBranchSlope1_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNormalBranchSlopeArithmetic q a alphaSlope x1 ∈
      Icc (-0.047719 : ℝ) (-0.047716 : ℝ) := by
  restart_four_primitive_branch_slope_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourNormalAlphaBranchSlope0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourNormalAlphaBranchSlopeArithmetic q a alphaSlope x0 ∈
      Icc (1218.614 : ℝ) (1218.646 : ℝ) := by
  restart_four_primitive_branch_slope_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourNormalAlphaBranchSlope1_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourNormalAlphaBranchSlopeArithmetic q a alphaSlope x1 ∈
      Icc (-0.389461 : ℝ) (-0.389450 : ℝ) := by
  restart_four_primitive_branch_slope_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourKappaBranchSlope_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    restartFourKappaBranchSlopeArithmetic q a alphaSlope h0 h1 ∈
      Icc (-64.860 : ℝ) (-64.854 : ℝ) := by
  restart_four_primitive_branch_slope_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourEllBranchSlope0_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x0 ∈ Icc (-5005911073587099 / 2147483648000000 : ℝ)
      (-2502955536793543 / 1073741824000000 : ℝ),
    restartFourEllBranchSlopeArithmetic q a alphaSlope h0 h1 x0 ∈
      Icc (33.984 : ℝ) (33.987 : ℝ) := by
  restart_four_primitive_branch_slope_certificate

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
private theorem restartFourEllBranchSlope1_raw :
    ∀ q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ),
    ∀ a ∈ Icc restartFourCriticalAlphaTransportLower
      restartFourCriticalAlphaTransportUpper,
    ∀ alphaSlope ∈ Icc (-0.421734786 : ℝ) (-0.421730188 : ℝ),
    ∀ h0 ∈ Icc (-1989573272101353 / 1073741824000000 : ℝ)
      (-3979146544195697 / 2147483648000000 : ℝ),
    ∀ h1 ∈ Icc (1618150555071521 / 1073741824000000 : ℝ)
      (404537638767881 / 268435456000000 : ℝ),
    ∀ x1 ∈ Icc (4705817969910359 / 2147483648000000 : ℝ)
      (117645449247759 / 53687091200000 : ℝ),
    restartFourEllBranchSlopeArithmetic q a alphaSlope h0 h1 x1 ∈
      Icc (-19.479 : ℝ) (-19.475 : ℝ) := by
  restart_four_primitive_branch_slope_certificate

theorem restartFourCriticalSpectralPrimitiveSlopeBounds
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    let c := restartFourCriticalSpectralCellJets hb q
    c.n0.slope ∈ Icc (-235.965 : ℝ) (-235.953 : ℝ) ∧
    c.n1.slope ∈ Icc (-0.047719 : ℝ) (-0.047716 : ℝ) ∧
    c.dn0.slope ∈ Icc (1218.614 : ℝ) (1218.646 : ℝ) ∧
    c.dn1.slope ∈ Icc (-0.389461 : ℝ) (-0.389450 : ℝ) ∧
    c.kappa.slope ∈ Icc (-64.860 : ℝ) (-64.854 : ℝ) ∧
    c.ell0.slope ∈ Icc (33.984 : ℝ) (33.987 : ℝ) ∧
    c.ell1.slope ∈ Icc (-19.479 : ℝ) (-19.475 : ℝ) := by
  let a := restartFourCriticalAlpha hb q
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x0 := restartFourExternalScalar q 0
  let x1 := restartFourExternalScalar q 1
  let alphaSlope := deriv (restartFourCriticalAlpha hb) q
  have hq' : q ∈ Icc (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  have ha := restartFourCriticalAlpha_mem_transported hb hq
  have hs := restartFourCriticalAlpha_deriv_tightBounds hb hq
  have hh0 := restartFourCritical_removedZero_mem hq
  have hh1 := restartFourCritical_removedOne_mem hq
  have hx0 := restartFourCritical_externalZero_mem hq
  have hx1 := restartFourCritical_externalOne_mem hq
  have hn0 := restartFourNormalBranchSlope0_raw q hq' a ha alphaSlope hs x0 hx0
  have hn1 := restartFourNormalBranchSlope1_raw q hq' a ha alphaSlope hs x1 hx1
  have hdn0 := restartFourNormalAlphaBranchSlope0_raw q hq' a ha alphaSlope hs x0 hx0
  have hdn1 := restartFourNormalAlphaBranchSlope1_raw q hq' a ha alphaSlope hs x1 hx1
  have hk := restartFourKappaBranchSlope_raw q hq' a ha alphaSlope hs h0 hh0 h1 hh1
  have he0 := restartFourEllBranchSlope0_raw q hq' a ha alphaSlope hs
    h0 hh0 h1 hh1 x0 hx0
  have he1 := restartFourEllBranchSlope1_raw q hq' a ha alphaSlope hs
    h0 hh0 h1 hh1 x1 hx1
  simpa [restartFourCriticalSpectralCellJets,
    restartFourNormalBranchSlopeArithmetic,
    restartFourNormalAlphaBranchSlopeArithmetic,
    restartFourKappaBranchSlopeArithmetic,
    restartFourEllBranchSlopeArithmetic,
    a, h0, h1, x0, x1, alphaSlope] using
    And.intro hn0 (And.intro hn1 (And.intro hdn0
      (And.intro hdn1 (And.intro hk (And.intro he0 he1)))))

end

end ProofProject

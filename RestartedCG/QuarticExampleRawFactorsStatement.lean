module

public import ProofProject.Definitions
public import RestartedCG.SupplementDyadicStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open Polynomial ProofProject

/-- The two actual normalized residual factors on the selected nodes in S.4.
The hypothesis allows either of the two level sets and the whole interval
containing the selected nodes. The argument of each polynomial is centred. -/
def PrescribedFixedPhaseFactors : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ x ∈ Set.Icc (-5 : ℝ) 5,
    (restartFourFminus q).eval x = 0 ∨ (restartFourFplus q).eval x = 0 →
    restartFourP.eval (-5) ≠ 0 ∧ (restartFourQ q).eval (-5) ≠ 0 ∧
    supplementDyadic (-16) < |restartFourP.eval x| ∧
    supplementDyadic (-16) < |(restartFourQ q).eval x| ∧
    supplementDyadic (-30) < |restartFourP.eval x / restartFourP.eval (-5)| ∧
    supplementDyadic (-30) < |(restartFourQ q).eval x / (restartFourQ q).eval (-5)|

/-- The strict normalization bound for either fixed phase, once the applicable
core weights are supplied. The two exterior weights on this family are zero. -/
def PrescribedFixedPhaseNormalization : Prop :=
  ∀ q ∈ restartFourQInterval, ∀ (ξ w : Fin 6 → ℝ),
    (∀ i, ξ i ∈ Set.Icc (-5 : ℝ) 5 ∧ (restartFourFminus q).eval (ξ i) = 0) →
    (∀ i, supplementDyadic (-20) < w i) →
    supplementDyadic (-79) <
      ∑ i, w i * (restartFourP.eval (ξ i) / restartFourP.eval (-5)) ^ 2 ∧
    supplementDyadic (-79) <
      ∑ i, w i * ((restartFourQ q).eval (ξ i) / (restartFourQ q).eval (-5)) ^ 2

end ForsytheCG
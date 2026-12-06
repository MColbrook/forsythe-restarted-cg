module

public import RestartedCG.QuarticExampleAffineResidueStatement
public import RestartedCG.QuarticExampleTwoRestartJetStatement

@[expose] public section


namespace ForsytheCG

open Polynomial

noncomputable def prescribedCoreNodes (q : ℝ) (i : Fin 6) : ℝ :=
  prescribedParametricNode (rawCoreIndex i) q

noncomputable def prescribedCoreResidues (x : ℝ × (Fin 8 → ℝ)) (i : Fin 6) : ℝ :=
  x.2 (rawCoreIndex i) * prescribedJointResidualFactor (rawCoreIndex i) x

noncomputable def prescribedCoreResidueSlope (x : ℝ × (Fin 8 → ℝ)) : ℝ :=
  prescribedResidueSlope (prescribedCoreNodes x.1) (prescribedCoreResidues x)

noncomputable def prescribedCoreRecoveryRoot (x : ℝ × (Fin 8 → ℝ)) : ℝ :=
  Neg.neg (prescribedResidueIntercept (prescribedCoreNodes x.1) (prescribedCoreResidues x)) /
    prescribedCoreResidueSlope x

noncomputable def prescribedCoreReturnRatioScale (x : ℝ × (Fin 8 → ℝ)) : ℝ :=
  let y := prescribedJointRawStep x
  (prescribedJointRawNormalization x * prescribedCoreResidueSlope y /
    prescribedCoreResidueSlope x) ^ 2 /
    (prescribedJointRawNormalization x * prescribedJointRawNormalization y)

/-- The exact two-step weight ratio for the pure core, in terms of the
two affine recovery factors furnished by the four moment conditions. -/
def PrescribedCoreReturnAffineRatio : Prop :=
  ∀ x : ℝ × (Fin 8 → ℝ),
    let y := prescribedJointRawStep x
    Function.Injective (prescribedCoreNodes x.1) →
    x.2 6 = 0 → x.2 7 = 0 →
    (prescribedJointGram x).det ≠ 0 → (prescribedJointGram y).det ≠ 0 →
    prescribedJointRawNormalization x ≠ 0 → prescribedJointRawNormalization y ≠ 0 →
    prescribedCoreResidueSlope x ≠ 0 → prescribedCoreResidueSlope y ≠ 0 →
    (∀ i, prescribedCoreNodes x.1 i - prescribedCoreRecoveryRoot x ≠ 0) →
    ∀ i : Fin 6, (prescribedJointRawReturn x).2 (rawCoreIndex i) =
      x.2 (rawCoreIndex i) * prescribedCoreReturnRatioScale x *
        ((prescribedCoreNodes x.1 i - prescribedCoreRecoveryRoot y) /
          (prescribedCoreNodes x.1 i - prescribedCoreRecoveryRoot x)) ^ 2

end ForsytheCG
module

public import RestartedCG.QuarticExamplePositivityStatement
public import RestartedCG.QuarticExampleChartSlopeStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

noncomputable def prescribedChartSlopeValue (d : RestartFourAlgebraicData) (q : ℝ) : ℝ :=
  let ξ := restartFourCoreRoot d q 0
  Neg.neg ((restartFourQ q).eval ξ) / (restartFourDelta d q).derivative.eval ξ

noncomputable def prescribedRawChart (d : RestartFourAlgebraicData) (q : ℝ)
    (w : Fin 8 → ℝ) : Fin 7 → ℝ :=
  let a := (w 0 - restartFourWeightP d q 0 0) / prescribedChartSlopeValue d q
  ![a, w 1 - restartFourWeightP d q a 1, w 2 - restartFourWeightP d q a 2,
    w 3 - restartFourWeightP d q a 3, w 4 - restartFourWeightP d q a 4, w 6, w 7]

noncomputable def prescribedRawChartInv (d : RestartFourAlgebraicData) (q : ℝ)
    (z : Fin 7 → ℝ) : Fin 8 → ℝ :=
  prescribedRawWeights d q (z 0) ![z 1, z 2, z 3, z 4] ![z 5, z 6]

/-- The affine coordinate formulas in (S.4.2) are mutually inverse on the mass-one hyperplane and
have the stated slope. -/
def PrescribedRawAffineChart : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar ω : ℝ),
    let d := restartFourDataOf α c v qStar ω
    ∀ q ∈ restartFourQInterval,
    1 / 16 < prescribedChartSlopeValue d q ∧
    (∀ z, ∑ i, prescribedRawChartInv d q z i = 1) ∧
    (∀ z, prescribedRawChart d q (prescribedRawChartInv d q z) = z) ∧
    (∀ w, (∑ i, w i) = 1 → prescribedRawChartInv d q (prescribedRawChart d q w) = w)

end ForsytheCG
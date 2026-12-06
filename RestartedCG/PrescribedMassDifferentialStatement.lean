module

public import RestartedCG.PrescribedEuclideanComplexificationIdentitiesStatement
public import RestartedCG.QuarticExampleWeightedEigenbranchStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

noncomputable def prescribedMassCoordinateProjector (j : Fin 7) :
    (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) j).smulRight (Pi.single j 1)

/-- The same mass differential in real maximum-norm coordinates. -/
noncomputable def prescribedMassDifferential (c : Fin 2 → ℝ) :
    (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
  1+(c 0-1) • prescribedMassCoordinateProjector 5+(c 1-1) • prescribedMassCoordinateProjector 6

/-- The additive-mass differential of the chart. -/
noncomputable def prescribedAdditiveWeightDifferential (L : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ))
    (c : Fin 2 → ℝ) : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
  L*prescribedMassDifferential (fun j ↦ (c j)⁻¹)

def PrescribedMassDifferential : Prop :=
  let E := Fin 7 → ℝ
  let C := PrescribedComplexState
  let Q := prescribedEuclideanComplexification
  (∀ (c : Fin 2 → ℝ) (x : E) (j : Fin 7),
    prescribedMassDifferential c x j = if j=5 then c 0*x j else if j=6 then c 1*x j else x j) ∧
  (∀ (c : Fin 2 → ℝ) (x : C), Q (prescribedMassDifferential c) x = prescribedLogMassScale c x) ∧
  (∀ (c : Fin 2 → ℝ), c 0 ≠ 0 → c 1 ≠ 0 →
    prescribedMassDifferential (fun j ↦ (c j)⁻¹) * prescribedMassDifferential c = 1) ∧
  (∀ (c : ℝ → Fin 2 → ℝ) (q : ℝ),
    AnalyticAt ℝ c q → c q 0 ≠ 0 → c q 1 ≠ 0 →
    AnalyticAt ℝ (fun p ↦ prescribedMassDifferential (fun j ↦ (c p j)⁻¹)) q)

end ForsytheCG

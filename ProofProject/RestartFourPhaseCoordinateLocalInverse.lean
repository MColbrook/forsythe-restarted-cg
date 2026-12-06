module

public import ProofProject.RestartFourPhaseCoordinateJacobian

@[expose] public section


/-!
# The local inverse of the restart-four phase coordinates

The coefficient-to-factor coordinate map has already been shown to have an
invertible derivative at every certified fixed-sheet point. This module
packages the inverse supplied by the inverse-function theorem, together with
the exact local inverse identities and its differential at the base point.
-/

namespace ProofProject

noncomputable section

/-- The intrinsic fixed-sheet coordinate vector `(a,U,C,H₀,H₁)`. -/
def restartFourPhaseIntrinsicBase
    (d : RestartFourAlgebraicData) (q a : ℝ) :
    RestartFourPhaseCoefficientState :=
  (a, ![0, restartFourC, (restartFourH d q).coeff 0,
    (restartFourH d q).coeff 1])

/-- The local inverse from intrinsic factor coordinates to the incoming
recovery root and four lower monic coefficients. -/
noncomputable def restartFourPhaseCoordinateInverse
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    RestartFourPhaseCoefficientState → RestartFourPhaseCoefficientState :=
  (restartFourPhaseCoordinateHomeomorph
    hq hfactor hcore hdetQ).symm

/-- Exact left-inverse identity on the source of the coefficient chart. -/
theorem restartFourPhaseCoordinateInverse_left_inv
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    {c : RestartFourPhaseCoefficientState}
    (hc : c ∈ (restartFourPhaseCoordinateHomeomorph
      hq hfactor hcore hdetQ).source) :
    restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ
        (restartFourPhaseCoordinateMap d q c) = c := by
  exact (restartFourPhaseCoordinateHomeomorph
    hq hfactor hcore hdetQ).left_inv hc

/-- Exact right-inverse identity on the target of the intrinsic chart. -/
theorem restartFourPhaseCoordinateInverse_right_inv
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    {y : RestartFourPhaseCoefficientState}
    (hy : y ∈ (restartFourPhaseCoordinateHomeomorph
      hq hfactor hcore hdetQ).target) :
    restartFourPhaseCoordinateMap d q
        (restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ y) = y := by
  exact (restartFourPhaseCoordinateHomeomorph
    hq hfactor hcore hdetQ).right_inv hy

/-- The displayed intrinsic fixed-sheet point lies in the inverse chart's
domain. -/
theorem restartFourPhaseIntrinsicBase_mem_coordinateHomeomorph_target
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    restartFourPhaseIntrinsicBase d q a ∈
      (restartFourPhaseCoordinateHomeomorph
        hq hfactor hcore hdetQ).target := by
  have hc := restartFourPhaseCoefficientBase_mem_coordinateHomeomorph_source
    hq hfactor hcore hdetQ
  have hm := (restartFourPhaseCoordinateHomeomorph
    hq hfactor hcore hdetQ).map_source hc
  change restartFourPhaseCoordinateMap d q
      (restartFourPhaseCoefficientBase a) ∈
    (restartFourPhaseCoordinateHomeomorph
      hq hfactor hcore hdetQ).target at hm
  rw [restartFourPhaseCoordinateMap_base hfactor hcore hdetQ] at hm
  simpa [restartFourPhaseIntrinsicBase] using hm

/-- The local inverse sends the intrinsic fixed-sheet point to the coefficient state of `P`. -/
@[simp]
theorem restartFourPhaseCoordinateInverse_apply_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ
        (restartFourPhaseIntrinsicBase d q a) =
      restartFourPhaseCoefficientBase a := by
  have hc := restartFourPhaseCoefficientBase_mem_coordinateHomeomorph_source
    hq hfactor hcore hdetQ
  have hleft := restartFourPhaseCoordinateInverse_left_inv
    hq hfactor hcore hdetQ hc
  rw [restartFourPhaseCoordinateMap_base hfactor hcore hdetQ] at hleft
  simpa [restartFourPhaseIntrinsicBase] using hleft

/-- The inverse intrinsic chart is smooth to every finite order at its base
point. -/
theorem contDiffAt_restartFourPhaseCoordinateInverse_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ)
      (restartFourPhaseIntrinsicBase d q a) := by
  let e := restartFourPhaseCoordinateHomeomorph
    hq hfactor hcore hdetQ
  have hy : restartFourPhaseIntrinsicBase d q a ∈ e.target :=
    restartFourPhaseIntrinsicBase_mem_coordinateHomeomorph_target
      hq hfactor hcore hdetQ
  have hinv : e.symm (restartFourPhaseIntrinsicBase d q a) =
      restartFourPhaseCoefficientBase a := by
    exact restartFourPhaseCoordinateInverse_apply_base
      hq hfactor hcore hdetQ
  have hfwd : HasFDerivAt e
      (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ :
        RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState)
      (e.symm (restartFourPhaseIntrinsicBase d q a)) := by
    rw [hinv]
    change HasFDerivAt (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ :
        RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState)
      (restartFourPhaseCoefficientBase a)
    exact hasFDerivAt_restartFourPhaseCoordinateMap_equiv_base
      hq hfactor hcore hdetQ
  have hsmooth : ContDiffAt ℝ ⊤ e
      (e.symm (restartFourPhaseIntrinsicBase d q a)) := by
    rw [hinv]
    change ContDiffAt ℝ ⊤ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)
    exact (restartFourPhaseCoordinateMap_analyticAt_base
      hfactor hcore hdetQ).contDiffAt
  change ContDiffAt ℝ ⊤ e.symm (restartFourPhaseIntrinsicBase d q a)
  exact e.contDiffAt_symm hy hfwd hsmooth

/-- The local inverse is analytic at the intrinsic fixed-sheet point. -/
theorem analyticAt_restartFourPhaseCoordinateInverse_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    AnalyticAt ℝ
      (restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ)
      (restartFourPhaseIntrinsicBase d q a) := by
  let e := restartFourPhaseCoordinateHomeomorph
    hq hfactor hcore hdetQ
  have hc : restartFourPhaseCoefficientBase a ∈ e.source :=
    restartFourPhaseCoefficientBase_mem_coordinateHomeomorph_source
      hq hfactor hcore hdetQ
  have hanalytic : AnalyticAt ℝ e
      (restartFourPhaseCoefficientBase a) := by
    change AnalyticAt ℝ (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoefficientBase a)
    exact restartFourPhaseCoordinateMap_analyticAt_base
      hfactor hcore hdetQ
  have hfderiv : fderiv ℝ e (restartFourPhaseCoefficientBase a) =
      (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ :
        RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState) := by
    change fderiv ℝ (restartFourPhaseCoordinateMap d q)
        (restartFourPhaseCoefficientBase a) = _
    exact (restartFourPhaseCoordinateLinearEquiv_toContinuousLinearMap
      hq hfactor hcore hdetQ).symm
  have hinv := e.analyticAt_symm' hc hanalytic hfderiv
  have hebase : e (restartFourPhaseCoefficientBase a) =
      restartFourPhaseIntrinsicBase d q a := by
    change restartFourPhaseCoordinateMap d q
      (restartFourPhaseCoefficientBase a) = _
    rw [restartFourPhaseCoordinateMap_base hfactor hcore hdetQ]
    rfl
  rw [hebase] at hinv
  change AnalyticAt ℝ e.symm (restartFourPhaseIntrinsicBase d q a)
  exact hinv

/-- The derivative of the inverse chart is the inverse of the coefficient-to-factor differential. -/
theorem hasFDerivAt_restartFourPhaseCoordinateInverse_base
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0) :
    HasFDerivAt
      (restartFourPhaseCoordinateInverse hq hfactor hcore hdetQ)
      ((restartFourPhaseCoordinateLinearEquiv
        hq hfactor hcore hdetQ).symm :
          RestartFourPhaseCoefficientState →L[ℝ]
            RestartFourPhaseCoefficientState)
      (restartFourPhaseIntrinsicBase d q a) := by
  let e := restartFourPhaseCoordinateHomeomorph
    hq hfactor hcore hdetQ
  have hy : restartFourPhaseIntrinsicBase d q a ∈ e.target :=
    restartFourPhaseIntrinsicBase_mem_coordinateHomeomorph_target
      hq hfactor hcore hdetQ
  have hinv : e.symm (restartFourPhaseIntrinsicBase d q a) =
      restartFourPhaseCoefficientBase a := by
    exact restartFourPhaseCoordinateInverse_apply_base
      hq hfactor hcore hdetQ
  have hfwd : HasFDerivAt e
      (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ :
        RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState)
      (e.symm (restartFourPhaseIntrinsicBase d q a)) := by
    rw [hinv]
    change HasFDerivAt (restartFourPhaseCoordinateMap d q)
      (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ :
        RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState)
      (restartFourPhaseCoefficientBase a)
    exact hasFDerivAt_restartFourPhaseCoordinateMap_equiv_base
      hq hfactor hcore hdetQ
  change HasFDerivAt e.symm
    ((restartFourPhaseCoordinateLinearEquiv
      hq hfactor hcore hdetQ).symm :
        RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState)
    (restartFourPhaseIntrinsicBase d q a)
  exact e.hasFDerivAt_symm hy hfwd

end

end ProofProject

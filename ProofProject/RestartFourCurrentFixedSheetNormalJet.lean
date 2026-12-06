module

public import ProofProject.RestartFourCurrentIntrinsicPureNormalJet
public import ProofProject.RestartFourCurrentQuadraticCoefficients

@[expose] public section


/-!
# The current pure-normal jet along the nearby fixed sheet

The coefficient and scalar calculations in two-restart expansion are local at every
nearby fixed-sheet point, not merely at the certified critical fiber. This
file performs the one topological step needed to use those calculations in
weighted Taylor division: all regularity, source, and root-separation
conditions are selected simultaneously on one neighborhood of
`(qStar, alpha qStar)`.
-/

namespace ProofProject

noncomputable section

open Filter

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourParameterState" => (ℝ × RestartFourState)

/-- The fixed-sheet coefficient point associated with `(q,a)`. -/
def restartFourCurrentFixedSheetCoefficientPoint
    (qa : ℝ × ℝ) : RestartFourParameterCoefficientState :=
  (qa.1, restartFourPhaseCoefficientBase qa.2)

theorem restartFourCurrentFixedSheetCoefficientPoint_continuous :
    Continuous restartFourCurrentFixedSheetCoefficientPoint := by
  unfold restartFourCurrentFixedSheetCoefficientPoint
  unfold restartFourPhaseCoefficientBase
  fun_prop

/-- Every sufficiently near fixed-sheet coefficient point has a whole
regular neighborhood, not just regularity at the point itself. -/
theorem restartFourPhaseOpenTripleData_eventually_fixedSheetGerm
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ᶠ qc in nhds (restartFourCurrentFixedSheetCoefficientPoint qa),
        RestartFourPhaseOpenTripleData d qc := by
  have hmap : Tendsto restartFourCurrentFixedSheetCoefficientPoint
      (nhds (d.qStar, d.alpha d.qStar))
      (nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
    change ContinuousAt restartFourCurrentFixedSheetCoefficientPoint
      (d.qStar, d.alpha d.qStar)
    exact restartFourCurrentFixedSheetCoefficientPoint_continuous.continuousAt
  exact hmap.eventually
    (restartFourPhaseOpenTripleData_eventually hd).eventually_nhds

/-- The moving recovery root remains separated from all six core nodes on
one common nearby fixed-sheet neighborhood. -/
theorem restartFourCoreRoot_ne_fixedSheet_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ i : Fin 6, restartFourCoreRoot d qa.1 i ≠ qa.2 := by
  rw [Filter.eventually_all]
  intro i
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  have hroot : ContinuousAt
      (fun qa : ℝ × ℝ ↦ restartFourCoreRoot d qa.1 i) p := by
    have hq : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1) p :=
      analyticAt_fst
    have ht := (restartFourCoreRoot_analyticAt_of_certificate hd i).comp
      (f := fun qa : ℝ × ℝ ↦ qa.1) hq
    exact ht.continuousAt
  have hdiff : ContinuousAt
      (fun qa : ℝ × ℝ ↦ restartFourCoreRoot d qa.1 i - qa.2) p :=
    hroot.sub continuousAt_snd
  have hbase : restartFourCoreRoot d d.qStar i - d.alpha d.qStar ≠ 0 :=
    sub_ne_zero.mpr
      (restartFourCoreRoot_ne_alpha_of_certificate
        hd hd.2.2.2.2.2.2.1 i)
  filter_upwards [hdiff.eventually_ne hbase] with qa hqa
  exact sub_ne_zero.mp hqa

/-- Nearby fixed-sheet coefficient points remain in the selected joint
coordinate source. -/
theorem restartFourCurrentFixedSheetCoefficientPoint_eventually_mem_source
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      restartFourCurrentFixedSheetCoefficientPoint qa ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).source := by
  have hmap : Tendsto restartFourCurrentFixedSheetCoefficientPoint
      (nhds (d.qStar, d.alpha d.qStar))
      (nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
    change ContinuousAt restartFourCurrentFixedSheetCoefficientPoint
      (d.qStar, d.alpha d.qStar)
    exact restartFourCurrentFixedSheetCoefficientPoint_continuous.continuousAt
  exact hmap.eventually
    ((restartFourPhaseCoordinateJointHomeomorph hd).open_source.mem_nhds
      (restartFourPhaseCoordinateJointBase_mem_source hd))

/-- The zero-external current return is analytic on a whole neighborhood of
the certified parameter-state point. -/
theorem restartFourCurrentZeroExternalReturnRestriction_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let p : RestartFourParameterState :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  let joint : RestartFourParameterState → RestartFourState := fun qz ↦
    restartFourCurrentCertifiedIntrinsicScalarReturn d hd qz.1 qz.2
  have hjoint : AnalyticAt ℝ joint p := by
    simpa only [joint, p] using
      restartFourCurrentCertifiedIntrinsicScalarReturn_joint_analyticAt hd
  have hprojection : AnalyticAt ℝ
      restartFourCurrentZeroExternalProjection p := by
    apply analyticAt_fst.prod
    apply AnalyticAt.pi
    intro i
    have hsnd : AnalyticAt ℝ
        (fun qz : RestartFourParameterState ↦ qz.2) p := analyticAt_snd
    have hcoord (j : Fin 7) : AnalyticAt ℝ
        (fun qz : RestartFourParameterState ↦ qz.2 j) p := by
      let proj : RestartFourState →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) j
      change AnalyticAt ℝ (proj ∘ fun qz : RestartFourParameterState ↦ qz.2) p
      exact (proj.analyticAt _).comp hsnd
    fin_cases i
    · simpa [restartFourCurrentZeroExternalProjection] using hcoord 0
    · simpa [restartFourCurrentZeroExternalProjection] using hcoord 1
    · simpa [restartFourCurrentZeroExternalProjection] using hcoord 2
    · simpa [restartFourCurrentZeroExternalProjection] using hcoord 3
    · simpa [restartFourCurrentZeroExternalProjection] using hcoord 4
    · simpa [restartFourCurrentZeroExternalProjection] using
        (analyticAt_const : AnalyticAt ℝ
          (fun _ : RestartFourParameterState ↦ (0 : ℝ)) p)
    · simpa [restartFourCurrentZeroExternalProjection] using
        (analyticAt_const : AnalyticAt ℝ
          (fun _ : RestartFourParameterState ↦ (0 : ℝ)) p)
  have hcomp := hjoint.comp_of_eq hprojection (by
    simpa only [p] using restartFourCurrentZeroExternalProjection_base d)
  change AnalyticAt ℝ
    (joint ∘ restartFourCurrentZeroExternalProjection) p
  exact hcomp

/-- At any fixed-sheet point where the two restriction germs have the
expected first jet, the zero-external return is the identity in every
fixed-sheet tangent direction.  This local form is used below after moving
the base point along the nearby fixed sheet. -/
theorem restartFourCurrentZeroExternalReturnRestriction_fderiv_fixedSheet_of_jet
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ}
    (hreturnDiff : DifferentiableAt ℝ
      (restartFourCurrentZeroExternalReturnRestriction hd)
      (q, restartFourAffineFixedSheetState
        (restartFourCriticalB d q) a))
    (hfixedDiff : DifferentiableAt ℝ
      (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd)
      (q, restartFourAffineFixedSheetState
        (restartFourCriticalB d q) a))
    (hfixedJet :
      fderiv ℝ
          (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd)
          (q, restartFourAffineFixedSheetState
            (restartFourCriticalB d q) a) =
        fderiv ℝ restartFourCurrentFixedSheetStateProjection
          (q, restartFourAffineFixedSheetState
            (restartFourCriticalB d q) a))
    (db₀ db₁ db₂ : ℝ) :
    (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
      (q, restartFourAffineFixedSheetState
        (restartFourCriticalB d q) a))
        (0, ![0, 0, db₀, db₁, db₂, 0, 0]) =
      ![0, 0, db₀, db₁, db₂, 0, 0] := by
  let base : RestartFourParameterState :=
    (q, restartFourAffineFixedSheetState (restartFourCriticalB d q) a)
  let direction : RestartFourParameterState :=
    (0, ![0, 0, db₀, db₁, db₂, 0, 0])
  let returned : RestartFourState := ![0, 0, db₀, db₁, db₂, 0, 0]
  let line : ℝ → RestartFourParameterState := fun s ↦ base + s • direction
  have hline : HasDerivAt line direction 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const direction).const_add base
  have hlineZero : line 0 = base := by simp [line]
  have hzeroProjection (s : ℝ) :
      restartFourCurrentZeroExternalProjection (line s) = line s := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentZeroExternalProjection, line, base, direction,
          restartFourAffineFixedSheetState]
  have hfixedProjection (s : ℝ) :
      restartFourCurrentFixedSheetProjection (line s) = line s := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;>
        simp [restartFourCurrentFixedSheetProjection, line, base, direction,
          restartFourAffineFixedSheetState]
  have hrestrictions :
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd (line s)) =
        fun s ↦
          restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd
            (line s) := by
    funext s
    unfold restartFourCurrentZeroExternalReturnRestriction
    unfold restartFourCurrentCertifiedIntrinsicFixedSheetRestriction
    rw [hzeroProjection, hfixedProjection]
  have hfixedDiff' : DifferentiableAt ℝ
      (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd) base := by
    simpa only [base] using hfixedDiff
  have hfixedChain : HasDerivAt
      (fun s ↦
        restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd (line s))
      returned 0 := by
    have hchain := hfixedDiff'.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
    rw [show fderiv ℝ
          (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd) base =
        fderiv ℝ restartFourCurrentFixedSheetStateProjection base by
          simpa only [base] using hfixedJet,
      restartFourCurrentFixedSheetStateProjection_fderiv] at hchain
    apply hchain.congr_deriv
    funext i
    fin_cases i <;>
      simp [restartFourCurrentFixedSheetStateProjectionCLM_apply,
        restartFourCurrentFixedSheetStateProjection,
        restartFourCurrentFixedSheetProjection, direction, returned]
  have hzeroReturned : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd (line s))
      returned 0 := by
    rw [hrestrictions]
    exact hfixedChain
  have hzeroChain : HasDerivAt
      (fun s ↦ restartFourCurrentZeroExternalReturnRestriction hd (line s))
      ((fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd) base)
        direction) 0 :=
    hreturnDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline hlineZero.symm
  have hunique := hzeroChain.unique hzeroReturned
  simpa only [base, direction, returned] using hunique

/-- The three fixed-sheet tangent columns hold simultaneously along one
nearby moving fixed-sheet neighbourhood. -/
theorem restartFourCurrentFixedSheet_tangent_fderiv_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar), ∀ db₀ db₁ db₂ : ℝ,
      (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
        (restartFourCurrentQuadraticCoefficientBase d qa))
          (0, ![0, 0, db₀, db₁, db₂, 0, 0]) =
        ![0, 0, db₀, db₁, db₂, 0, 0] := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  let base := restartFourCurrentQuadraticCoefficientBase d
  have hbase : Tendsto base (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    simpa only [p] using
      (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have eanalytic : ∀ᶠ qz in nhds
      (d.qStar, restartFourLeadingEquilibrium d d.qStar),
      AnalyticAt ℝ (restartFourCurrentZeroExternalReturnRestriction hd) qz :=
    (restartFourCurrentZeroExternalReturnRestriction_analyticAt hd).eventually_analyticAt
  have ediff : ∀ᶠ qa in nhds p,
      DifferentiableAt ℝ
        (restartFourCurrentZeroExternalReturnRestriction hd) (base qa) :=
    (hbase.eventually eanalytic).mono fun _ h ↦ h.differentiableAt
  have efixedJet : ∀ᶠ qz in nhds
      (d.qStar, restartFourLeadingEquilibrium d d.qStar),
      fderiv ℝ
          (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd) qz =
        fderiv ℝ restartFourCurrentFixedSheetStateProjection qz :=
    (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_eventuallyEq
      hd).fderiv
  have hfixedAnalytic : AnalyticAt ℝ
      (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
    have hprojection : AnalyticAt ℝ
        restartFourCurrentFixedSheetStateProjection
        (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
      change AnalyticAt ℝ
        (restartFourCurrentFixedSheetStateProjectionCLM :
          RestartFourParameterState → RestartFourState) _
      exact restartFourCurrentFixedSheetStateProjectionCLM.analyticAt _
    exact hprojection.congr
      (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction_eventuallyEq
        hd).symm
  have efixedDiff : ∀ᶠ qa in nhds p,
      DifferentiableAt ℝ
        (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd)
        (base qa) :=
    (hbase.eventually hfixedAnalytic.eventually_analyticAt).mono
      fun _ h ↦ h.differentiableAt
  have efixed : ∀ᶠ qa in nhds p,
      fderiv ℝ
          (restartFourCurrentCertifiedIntrinsicFixedSheetRestriction d hd)
          (base qa) =
        fderiv ℝ restartFourCurrentFixedSheetStateProjection (base qa) :=
    hbase.eventually efixedJet
  filter_upwards [ediff, efixedDiff, efixed] with qa hdiff hfixedDiff hjet
  intro db₀ db₁ db₂
  simpa only [base, restartFourCurrentQuadraticCoefficientBase] using
    restartFourCurrentZeroExternalReturnRestriction_fderiv_fixedSheet_of_jet
      hd hdiff hfixedDiff hjet db₀ db₁ db₂

/-- The current-chart pure-normal column holds simultaneously at
every point of one neighborhood in the `(q,a)` fixed sheet. -/
theorem restartFourCurrentFixedSheet_pureNormal_fderiv_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar), ∀ u : ℝ,
      (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
        (restartFourCurrentQuadraticCoefficientBase d qa))
          (0, ![0, u, 0, 0, 0, 0, 0]) =
        ![restartFourKappa d qa.1 qa.2 * u,
          u, 0, 0, 0, 0, 0] := by
  let p : ℝ × ℝ := (d.qStar, d.alpha d.qStar)
  have ehq : ∀ᶠ qa in nhds p, qa.1 ∈ restartFourQInterval := by
    have hfst : Tendsto (fun qa : ℝ × ℝ ↦ qa.1)
        (nhds p) (nhds d.qStar) := continuousAt_fst
    exact hfst.eventually (restartFour_eventually_parameter_mem hd)
  have eroot : ∀ᶠ qa in nhds p,
      ∀ i : Fin 6, restartFourCoreRoot d qa.1 i ≠ qa.2 := by
    simpa only [p] using restartFourCoreRoot_ne_fixedSheet_eventually hd
  have eregular : ∀ᶠ qa in nhds p,
      ∀ᶠ qc in nhds (qa.1, restartFourPhaseCoefficientBase qa.2),
        RestartFourPhaseOpenTripleData d qc := by
    simpa only [p, restartFourCurrentFixedSheetCoefficientPoint] using
      restartFourPhaseOpenTripleData_eventually_fixedSheetGerm hd
  have esource : ∀ᶠ qa in nhds p,
      (qa.1, restartFourPhaseCoefficientBase qa.2) ∈
        (restartFourPhaseCoordinateJointHomeomorph hd).source := by
    simpa only [p, restartFourCurrentFixedSheetCoefficientPoint] using
      restartFourCurrentFixedSheetCoefficientPoint_eventually_mem_source hd
  have hbase : Tendsto (restartFourCurrentQuadraticCoefficientBase d)
      (nhds p)
      (nhds (d.qStar, restartFourLeadingEquilibrium d d.qStar)) := by
    change ContinuousAt (restartFourCurrentQuadraticCoefficientBase d) p
    simpa only [p] using
      (restartFourCurrentQuadraticCoefficientBase_analyticAt hd).continuousAt
  have eanalytic : ∀ᶠ qz in nhds
      (d.qStar, restartFourLeadingEquilibrium d d.qStar),
      AnalyticAt ℝ (restartFourCurrentZeroExternalReturnRestriction hd) qz :=
    (restartFourCurrentZeroExternalReturnRestriction_analyticAt hd).eventually_analyticAt
  have ediff : ∀ᶠ qa in nhds p,
      DifferentiableAt ℝ
        (restartFourCurrentZeroExternalReturnRestriction hd)
        (restartFourCurrentQuadraticCoefficientBase d qa) :=
    (hbase.eventually eanalytic).mono fun _ h ↦ h.differentiableAt
  filter_upwards [ehq, eroot, eregular, esource, ediff] with
      qa hq hroot hregular hsource hdiff
  intro u
  exact
    restartFourCurrentZeroExternalReturnRestriction_fderiv_pureNormal_of_regularGerm
      hd hq hroot hregular hsource hdiff u

/-- Combined first jet in all four weight-one core directions.  This is the
linear part required by the anisotropic Taylor expansion; no claim is made
that the mixed quadratic core terms vanish. -/
theorem restartFourCurrentFixedSheet_fullCore_fderiv_eventually
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    ∀ᶠ qa in nhds (d.qStar, d.alpha d.qStar),
      ∀ u db₀ db₁ db₂ : ℝ,
      (fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
        (restartFourCurrentQuadraticCoefficientBase d qa))
          (0, ![0, u, db₀, db₁, db₂, 0, 0]) =
        ![restartFourKappa d qa.1 qa.2 * u,
          u, db₀, db₁, db₂, 0, 0] := by
  filter_upwards [restartFourCurrentFixedSheet_pureNormal_fderiv_eventually hd,
    restartFourCurrentFixedSheet_tangent_fderiv_eventually hd] with
      qa hnormal htangent
  intro u db₀ db₁ db₂
  let L := fderiv ℝ (restartFourCurrentZeroExternalReturnRestriction hd)
    (restartFourCurrentQuadraticCoefficientBase d qa)
  let normal : RestartFourParameterState :=
    (0, ![0, u, 0, 0, 0, 0, 0])
  let tangent : RestartFourParameterState :=
    (0, ![0, 0, db₀, db₁, db₂, 0, 0])
  have hdecomp :
      (0, ![0, u, db₀, db₁, db₂, 0, 0]) = normal + tangent := by
    apply Prod.ext
    · simp [normal, tangent]
    · funext i
      fin_cases i <;> simp [normal, tangent]
  have hn : L normal =
      ![restartFourKappa d qa.1 qa.2 * u, u, 0, 0, 0, 0, 0] := by
    simpa only [L, normal] using hnormal u
  have ht : L tangent = ![0, 0, db₀, db₁, db₂, 0, 0] := by
    simpa only [L, tangent] using htangent db₀ db₁ db₂
  rw [hdecomp, map_add, hn, ht]
  funext i
  fin_cases i <;> simp

end

end ProofProject

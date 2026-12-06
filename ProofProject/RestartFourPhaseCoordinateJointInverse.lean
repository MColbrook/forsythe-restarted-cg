module

public import ProofProject.RestartFourPhaseCoordinateJointAnalyticity
public import ProofProject.RestartFourPhaseCoordinateJacobian

@[expose] public section


/-!
# One current-parameter intrinsic phase chart

The source chart varies with the spectral parameter. We therefore invert the
single joint map `(q,c) ↦ (q,Φ_q(c))` at the certified point. Its derivative
is block triangular: the first component is the identity, and its state block
is the coefficient-to-factor equivalence.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

abbrev RestartFourParameterCoefficientState :=
  ℝ × RestartFourPhaseCoefficientState

private theorem restartFourCertificate_coordinate_data
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    d.qStar ∈ restartFourQInterval ∧
      restartFourFminus d.qStar =
        restartFourH d d.qStar * restartFourDelta d d.qStar ∧
      Function.Injective (restartFourCoreRoot d d.qStar) ∧
      (finiteMomentGram 4 (restartFourCoreRoot d d.qStar)
        (restartFourWeightQ d d.qStar (d.alpha d.qStar))).det ≠ 0 := by
  have hq : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hdata := hd.2.2.2.2.2.1 d.qStar hq
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  refine ⟨hq, hdata.2.2.1, ?_, ?_⟩
  · exact (hdata.1.1.comp hcoreIndex).injective
  · exact restartFourWeightQ_momentGram_det_ne_zero_of_certificate hd hq

set_option maxHeartbeats 1200000 in
/-- The derivative of the bundled current-parameter phase map is injective
at the certified point. -/
theorem restartFourPhaseCoordinateJointMap_fderiv_injective_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    Function.Injective
      (fderiv ℝ (restartFourPhaseCoordinateJointMap d)
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
  let q₀ := d.qStar
  let a₀ := d.alpha q₀
  let c₀ := restartFourPhaseCoefficientBase a₀
  let p : RestartFourParameterCoefficientState := (q₀, c₀)
  let L := fderiv ℝ (restartFourPhaseCoordinateJointMap d) p
  obtain ⟨hq, hfactor, hcore, hdetQ⟩ :=
    restartFourCertificate_coordinate_data hd
  have hjointAnalytic : AnalyticAt ℝ
      (restartFourPhaseCoordinateJointMap d) p := by
    simpa [p, q₀, a₀, c₀] using
      restartFourPhaseCoordinateJointMap_analyticAt hd
  have hjoint : HasFDerivAt (restartFourPhaseCoordinateJointMap d) L p :=
    hjointAnalytic.differentiableAt.hasFDerivAt
  have hfirst :
      (ContinuousLinearMap.fst ℝ ℝ RestartFourPhaseCoefficientState).comp L =
        ContinuousLinearMap.fst ℝ ℝ RestartFourPhaseCoefficientState := by
    have hleft := hjoint.fst
    have hright : HasFDerivAt
        (fun z : RestartFourParameterCoefficientState ↦ z.1)
        (ContinuousLinearMap.fst ℝ ℝ RestartFourPhaseCoefficientState) p :=
      hasFDerivAt_fst
    change HasFDerivAt
      (fun z : RestartFourParameterCoefficientState ↦ z.1)
      ((ContinuousLinearMap.fst ℝ ℝ
        RestartFourPhaseCoefficientState).comp L) p at hleft
    exact hleft.unique hright
  have hinsert : HasFDerivAt
      (fun c : RestartFourPhaseCoefficientState ↦ (q₀, c))
      (ContinuousLinearMap.inr ℝ ℝ RestartFourPhaseCoefficientState) c₀ :=
    (hasFDerivAt_const (x := c₀) (c := q₀)).prodMk
      (hasFDerivAt_id c₀)
  have hsliceJoint : HasFDerivAt
      (fun c : RestartFourPhaseCoefficientState ↦
        restartFourPhaseCoordinateJointMap d (q₀, c))
      (L.comp (ContinuousLinearMap.inr ℝ ℝ
        RestartFourPhaseCoefficientState)) c₀ := by
    have hp : (q₀, c₀) = p := rfl
    exact (hp ▸ hjoint).comp c₀ hinsert
  have hslice := hsliceJoint.snd
  have hcoordinate : HasFDerivAt
      (restartFourPhaseCoordinateMap d q₀)
      (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ :
        RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState) c₀ := by
    simpa [q₀, a₀, c₀] using
      hasFDerivAt_restartFourPhaseCoordinateMap_equiv_base
        hq hfactor hcore hdetQ
  have hstate :
      (ContinuousLinearMap.snd ℝ ℝ RestartFourPhaseCoefficientState).comp
          (L.comp (ContinuousLinearMap.inr ℝ ℝ
            RestartFourPhaseCoefficientState)) =
        (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ :
          RestartFourPhaseCoefficientState →L[ℝ]
            RestartFourPhaseCoefficientState) := by
    change HasFDerivAt (restartFourPhaseCoordinateMap d q₀)
      ((ContinuousLinearMap.snd ℝ ℝ
        RestartFourPhaseCoefficientState).comp
          (L.comp (ContinuousLinearMap.inr ℝ ℝ
            RestartFourPhaseCoefficientState))) c₀ at hslice
    exact hslice.unique hcoordinate
  intro v w hvw
  let z := v - w
  have hzL : L z = 0 := by
    dsimp only [z]
    rw [map_sub, hvw, sub_self]
  have hzfirst : z.1 = 0 := by
    have happ := congrArg
      (fun T : RestartFourParameterCoefficientState →L[ℝ] ℝ ↦ T z)
      hfirst
    simpa [ContinuousLinearMap.comp_apply, hzL] using happ.symm
  have hzinr :
      (ContinuousLinearMap.inr ℝ ℝ RestartFourPhaseCoefficientState) z.2 = z := by
    apply Prod.ext
    · simpa using hzfirst.symm
    · rfl
  have hzstate :
      (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ)
        z.2 = 0 := by
    have happ := congrArg
      (fun T : RestartFourPhaseCoefficientState →L[ℝ]
          RestartFourPhaseCoefficientState ↦ T z.2) hstate
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hzinr, hzL] at happ
    exact happ.symm
  have hzsecond : z.2 = 0 :=
    (restartFourPhaseCoordinateLinearEquiv hq hfactor hcore hdetQ).injective
      (by simpa using hzstate)
  have hz : z = 0 := by
    apply Prod.ext
    · simpa using hzfirst
    · simpa using hzsecond
  exact sub_eq_zero.mp hz

/-- The derivative of the joint map, promoted to a continuous linear
equivalence by finite dimensionality. -/
noncomputable def restartFourPhaseCoordinateJointLinearEquiv
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    RestartFourParameterCoefficientState ≃L[ℝ]
      RestartFourParameterCoefficientState := by
  let L := fderiv ℝ (restartFourPhaseCoordinateJointMap d)
    (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar))
  have hinj : Function.Injective L :=
    restartFourPhaseCoordinateJointMap_fderiv_injective_base hd
  have hsurj : Function.Surjective L :=
    L.toLinearMap.surjective_of_injective hinj
  exact ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)

theorem restartFourPhaseCoordinateJointLinearEquiv_toContinuousLinearMap
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    (restartFourPhaseCoordinateJointLinearEquiv hd :
        RestartFourParameterCoefficientState →L[ℝ]
          RestartFourParameterCoefficientState) =
      fderiv ℝ (restartFourPhaseCoordinateJointMap d)
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  rfl

theorem hasFDerivAt_restartFourPhaseCoordinateJointMap_equiv_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    HasFDerivAt (restartFourPhaseCoordinateJointMap d)
      (restartFourPhaseCoordinateJointLinearEquiv hd :
        RestartFourParameterCoefficientState →L[ℝ]
          RestartFourParameterCoefficientState)
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  rw [restartFourPhaseCoordinateJointLinearEquiv_toContinuousLinearMap hd]
  exact (restartFourPhaseCoordinateJointMap_analyticAt hd).differentiableAt.hasFDerivAt

/-- A single inverse-function chart which uses the current value of `q`. -/
noncomputable def restartFourPhaseCoordinateJointHomeomorph
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    OpenPartialHomeomorph RestartFourParameterCoefficientState
      RestartFourParameterCoefficientState := by
  let hdiff : ContDiffAt ℝ ⊤ (restartFourPhaseCoordinateJointMap d)
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) :=
    (restartFourPhaseCoordinateJointMap_analyticAt hd).contDiffAt
  let hderiv :=
    hasFDerivAt_restartFourPhaseCoordinateJointMap_equiv_base hd
  exact hdiff.toOpenPartialHomeomorph
    (restartFourPhaseCoordinateJointMap d) hderiv (by simp)

theorem restartFourPhaseCoordinateJointBase_mem_source
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source := by
  let hdiff : ContDiffAt ℝ ⊤ (restartFourPhaseCoordinateJointMap d)
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) :=
    (restartFourPhaseCoordinateJointMap_analyticAt hd).contDiffAt
  let hderiv :=
    hasFDerivAt_restartFourPhaseCoordinateJointMap_equiv_base hd
  exact hdiff.mem_toOpenPartialHomeomorph_source hderiv (by simp)

theorem restartFourPhaseCoordinateJointHomeomorph_coe
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    (restartFourPhaseCoordinateJointHomeomorph hd :
      RestartFourParameterCoefficientState →
        RestartFourParameterCoefficientState) =
      restartFourPhaseCoordinateJointMap d := by
  let hdiff : ContDiffAt ℝ ⊤ (restartFourPhaseCoordinateJointMap d)
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) :=
    (restartFourPhaseCoordinateJointMap_analyticAt hd).contDiffAt
  let hderiv :=
    hasFDerivAt_restartFourPhaseCoordinateJointMap_equiv_base hd
  exact hdiff.toOpenPartialHomeomorph_coe hderiv (by simp)

/-- The image of the certified coefficient state belongs to the target of
the joint chart. -/
theorem restartFourPhaseCoordinateJointMap_base_mem_target
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    restartFourPhaseCoordinateJointMap d
        (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).target := by
  have hsource := restartFourPhaseCoordinateJointBase_mem_source hd
  have hmap :=
    (restartFourPhaseCoordinateJointHomeomorph hd).map_source hsource
  rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at hmap
  exact hmap

/-- The selected joint inverse sends the image of the certified point back
to that point. -/
theorem restartFourPhaseCoordinateJointHomeomorph_symm_apply_map_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    (restartFourPhaseCoordinateJointHomeomorph hd).symm
        (restartFourPhaseCoordinateJointMap d
          (d.qStar,
            restartFourPhaseCoefficientBase (d.alpha d.qStar))) =
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
  have hleft := (restartFourPhaseCoordinateJointHomeomorph hd).left_inv
    (restartFourPhaseCoordinateJointBase_mem_source hd)
  rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at hleft
  exact hleft

/-- The selected joint inverse is analytic at the image of the certified
point. -/
theorem restartFourPhaseCoordinateJointHomeomorph_symm_analyticAt_base
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d) :
    AnalyticAt ℝ (restartFourPhaseCoordinateJointHomeomorph hd).symm
      (restartFourPhaseCoordinateJointMap d
        (d.qStar,
          restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
  let e := restartFourPhaseCoordinateJointHomeomorph hd
  let p : RestartFourParameterCoefficientState :=
    (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar))
  have hp : p ∈ e.source := by
    simpa only [e, p] using
      restartFourPhaseCoordinateJointBase_mem_source hd
  have hanalytic : AnalyticAt ℝ e p := by
    change AnalyticAt ℝ (restartFourPhaseCoordinateJointMap d) p
    simpa only [p] using restartFourPhaseCoordinateJointMap_analyticAt hd
  have hfderiv : fderiv ℝ e p =
      (restartFourPhaseCoordinateJointLinearEquiv hd :
        RestartFourParameterCoefficientState →L[ℝ]
          RestartFourParameterCoefficientState) := by
    change fderiv ℝ (restartFourPhaseCoordinateJointMap d) p = _
    simpa only [p] using
      (restartFourPhaseCoordinateJointLinearEquiv_toContinuousLinearMap
        hd).symm
  have hinv := e.analyticAt_symm' hp hanalytic hfderiv
  have heq : e p = restartFourPhaseCoordinateJointMap d p := by
    rw [restartFourPhaseCoordinateJointHomeomorph_coe hd]
  rw [heq] at hinv
  simpa only [e, p] using hinv

end

end ProofProject

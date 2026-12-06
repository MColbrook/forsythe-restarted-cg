module

public import ProofProject.TwoRestartConcretePhysicalReturnAnalyticity
public import ProofProject.TwoRestartRegularAllRestartAssembly
public import ProofProject.SpectralRestartFourActualConfiguration
public import ProofProject.RestartFourPhaseFixedSheetRegularGerm
public import ProofProject.RestartFourCurrentExactChartRegularTube
public import ProofProject.RestartFourCurrentLocalizedHopfTube
public import ProofProject.TwoRestartQuadraticJetGermTransport
public import ProofProject.RestartFourCurrentActualQuadraticJetRealization

@[expose] public section


/-!
# The exact-return-realized restart-four base

This module isolates the final source-side base-case obligation.  The
certified restart-four data already supply the actual quadratic Hopf carrier
and all three regular phase conditions.  It remains to identify the quadratic
jet of the generic current physical return with the restart-four current
return from which that carrier's `beta` and `qTwo` were extracted.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

/-- The actual restart-four quadratic carrier retains the complete regular
phase locus certified by the algebraic data. -/
def restartFourCurrentActualTwoRestartRegularHopfConfiguration
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    TwoRestartRegularHopfConfiguration 4 := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  refine
    { source := source
      phase_coprime := ?_
      P_eval_zero_ne := ?_
      Q_eval_zero_ne := ?_ }
  · change IsCoprime restartFourP (restartFourQ d.qStar)
    exact restartFourCertifiedPhase_coprime d hd
  · change restartFourP.eval 0 ≠ 0
    exact (restartFourCertifiedPhase_eval_zero_ne d hd).1
  · change (restartFourQ d.qStar).eval 0 ≠ 0
    exact (restartFourCertifiedPhase_eval_zero_ne d hd).2

/-! ## Identification of the generic and restart-four polynomial charts -/

/-- The arbitrary-restart coefficient weight specializes definitionally to
the original restart-four coefficient weight. -/
theorem restartFourCurrentActual_phaseCoefficientChartToWeight_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState 4) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartPhaseCoefficientChartToWeight source q c =
      restartFourPhaseCoefficientChartToWeight d q c := by
  funext i
  rfl

/-- The canonical squared-phase partner used in both chart constructions is
the same polynomial at restart four. -/
theorem restartFourCurrentActual_phaseCoefficientPartner_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState 4) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartPhaseCoefficientPartner source q c =
      restartFourPhaseCoefficientPartner d q c := by
  rfl

/-- On the regular partner locus, the old explicit four-coordinate map is
exactly the degree-uniform quotient/remainder coordinate map. -/
theorem restartFourCurrentActual_phaseCoordinateMap_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    {q : ℝ} {c : TwoRestartPhaseCoefficientState 4}
    (hq : q ∈ restartFourQInterval)
    (hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q c.1
          (generalMonicPolynomial 4 c.2))).det ≠ 0) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartPhaseCoordinateMap source q c =
      restartFourPhaseCoordinateMap d q c := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  have hremGeneric :=
    twoRestartPhasePartner_remainder_natDegree_le_one
      (source := source) (q := q) (a := c.1)
      (A := generalMonicPolynomial 4 c.2) hq hAeval hdet
  have hrem :
      (restartFourPhaseFactorRemainder d q c.1
        (generalMonicPolynomial 4 c.2)
        (restartFourPhaseCoefficientPartner d q c)).natDegree ≤ 1 := by
    exact hremGeneric
  have hexp := restartFourPhaseExplicitCoordinates_eq_factorCoordinates
    (generalMonicPolynomial_isMonicOfDegree (by norm_num) c.2)
    (twoRestartPhasePartnerPolynomial_isMonicOfDegree
      source q c.1 (generalMonicPolynomial 4 c.2)) hrem
  have hpartner : twoRestartPhaseCoefficientPartner source q c =
      restartFourPhaseCoefficientPartner d q c :=
    restartFourCurrentActual_phaseCoefficientPartner_eq
      d hd halphaInterior q c
  change twoRestartPhasePartnerPolynomial source q c.1
      (generalMonicPolynomial 4 c.2) =
    restartFourPhaseCoefficientPartner d q c at hpartner
  rw [hpartner] at hexp
  dsimp only [twoRestartPhaseCoordinateMap,
    restartFourPhaseCoordinateMap]
  apply Prod.ext
  · rfl
  · change twoRestartPhaseFactorCoordinates source.restart_ge_two
        (scalarHopfDelta source.germ.coreRoot q) c.1
        (generalMonicPolynomial 4 c.2)
        (twoRestartPhaseCoefficientPartner source q c) =
      restartFourPhaseExplicitCoordinates d q c.1
        (generalMonicPolynomial 4 c.2)
        (restartFourPhaseCoefficientPartner d q c)
    simp only [twoRestartPhaseCoefficientPartner,
      twoRestartPhaseIncomingPolynomial]
    rw [hpartner]
    rw [hexp]
    funext j
    fin_cases j <;> rfl

/-- The two bundled coefficient-to-factor maps have the same germ at the
certified `P` sheet.  This is the essential uniqueness input for comparing
the independently chosen inverse-function charts. -/
theorem restartFourCurrentActual_phaseCoordinateJointMap_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartPhaseCoordinateJointMap source =ᶠ[nhds
        (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar))]
      restartFourPhaseCoordinateJointMap d := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  have hregular := restartFourPhaseOpenNonzeroData_eventually_baseP hd
  have hparameter := restartFour_eventually_parameter_mem_coefficient_baseP hd
  filter_upwards [hregular, hparameter] with qc hreg hq
  apply Prod.ext
  · rfl
  · exact restartFourCurrentActual_phaseCoordinateMap_eq
      d hd halphaInterior hq
        (by simpa [restartFourPhaseIncomingEval] using hreg.incomingEval)
        (by simpa [restartFourPhasePartnerRawDet] using hreg.partnerRawDet)

/-- Although the generic and restart-four inverse-function theorems make
independent local choices, their inverse germs agree: both invert the same
regular coefficient-to-factor germ. -/
theorem restartFourCurrentActual_phaseCoordinateJointHomeomorph_symm_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    let hcoprime := restartFourCertifiedPhase_coprime d hd
    (twoRestartPhaseCoordinateJointHomeomorph source hcoprime).symm
        =ᶠ[nhds (restartFourPhaseCoordinateJointMap d
          (d.qStar,
            restartFourPhaseCoefficientBase (d.alpha d.qStar)))]
      (restartFourPhaseCoordinateJointHomeomorph hd).symm := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  let p : RestartFourParameterCoefficientState :=
    (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar))
  let y : RestartFourParameterCoefficientState :=
    restartFourPhaseCoordinateJointMap d p
  let hcoprime : IsCoprime (source.P source.parameter)
      (source.Q source.parameter) := restartFourCertifiedPhase_coprime d hd
  let eNew := twoRestartPhaseCoordinateJointHomeomorph
    source hcoprime
  let eOld := restartFourPhaseCoordinateJointHomeomorph hd
  have hpNewBase :
      (source.parameter,
        twoRestartPhaseCoefficientBase source source.parameter
          (source.germ.recovery source.parameter)) = p := by
    rfl
  have hmaps := restartFourCurrentActual_phaseCoordinateJointMap_eventuallyEq
    d hd halphaInterior
  have hmapAt : twoRestartPhaseCoordinateJointMap source p = y := by
    exact hmaps.eq_of_nhds
  have hpOld : p ∈ eOld.source := by
    simpa only [eOld, p] using
      restartFourPhaseCoordinateJointBase_mem_source hd
  have hpNew : p ∈ eNew.source := by
    have h := twoRestartPhaseCoordinateJointBase_mem_source
      source hcoprime
    change (source.parameter,
      twoRestartPhaseCoefficientBase source source.parameter
        (source.germ.recovery source.parameter)) ∈
          (twoRestartPhaseCoordinateJointHomeomorph
            source hcoprime).source at h
    rw [hpNewBase] at h
    simpa only [eNew] using h
  have hyOld : y ∈ eOld.target := by
    have h := eOld.map_source hpOld
    rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at h
    simpa only [y] using h
  have hyNew : y ∈ eNew.target := by
    have h := eNew.map_source hpNew
    rw [twoRestartPhaseCoordinateJointHomeomorph_coe] at h
    rw [hmapAt] at h
    exact h
  have hnewContinuous : ContinuousAt eNew.symm y := by
    have h :=
      (twoRestartPhaseCoordinateJointHomeomorph_symm_analyticAt_base
        source hcoprime).continuousAt
    change ContinuousAt
      (twoRestartPhaseCoordinateJointHomeomorph
        source hcoprime).symm
      (twoRestartPhaseCoordinateJointMap source
        (source.parameter,
          twoRestartPhaseCoefficientBase source source.parameter
            (source.germ.recovery source.parameter))) at h
    rw [hpNewBase, hmapAt] at h
    simpa only [eNew] using h
  have hsymmNewAt : eNew.symm y = p := by
    have h := eNew.left_inv hpNew
    rw [twoRestartPhaseCoordinateJointHomeomorph_coe] at h
    rw [hmapAt] at h
    exact h
  have hnewTendsto : Tendsto eNew.symm (nhds y) (nhds p) := by
    rw [← hsymmNewAt]
    exact hnewContinuous
  have hnewIntoOld : ∀ᶠ z in nhds y, eNew.symm z ∈ eOld.source := by
    exact hnewTendsto.eventually
      (eOld.open_source.mem_nhds hpOld)
  have hnewMapEq : ∀ᶠ z in nhds y,
      twoRestartPhaseCoordinateJointMap source (eNew.symm z) =
        restartFourPhaseCoordinateJointMap d (eNew.symm z) := by
    exact hnewTendsto.eventually hmaps
  have hnewTarget : eNew.target ∈ nhds y :=
    eNew.open_target.mem_nhds hyNew
  have holdTarget : eOld.target ∈ nhds y :=
    eOld.open_target.mem_nhds hyOld
  filter_upwards [hnewIntoOld, hnewMapEq, hnewTarget, holdTarget] with
      z hxNew hmap hzNew hzOld
  have hrightNew := eNew.right_inv hzNew
  have hrightOld := eOld.right_inv hzOld
  rw [twoRestartPhaseCoordinateJointHomeomorph_coe] at hrightNew
  rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at hrightOld
  have hxOld : eOld.symm z ∈ eOld.source := by
    exact eOld.symm.map_source hzOld
  apply eOld.injOn hxNew hxOld
  change restartFourPhaseCoordinateJointMap d (eNew.symm z) =
    restartFourPhaseCoordinateJointMap d (eOld.symm z)
  exact hmap.symm.trans (hrightNew.trans hrightOld.symm)

/-- The coefficient inverses used by the two current-parameter encoders
therefore agree as germs at the intrinsic fixed sheet. -/
theorem restartFourCurrentActual_currentPhaseCoordinateInverse_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    let hcoprime := restartFourCertifiedPhase_coprime d hd
    (fun qy : ℝ × TwoRestartPhaseFactorState 4 ↦
      twoRestartCurrentPhaseCoordinateInverse source hcoprime
        qy.1 qy.2) =ᶠ[nhds (restartFourPhaseCoordinateJointMap d
          (d.qStar,
            restartFourPhaseCoefficientBase (d.alpha d.qStar)))]
      (fun qy ↦ restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2) := by
  have h :=
    restartFourCurrentActual_phaseCoordinateJointHomeomorph_symm_eventuallyEq
      d hd halphaInterior
  filter_upwards [h] with qy hqy
  exact congrArg Prod.snd hqy

/-- The normalized core encoders consequently agree near the fixed-sheet
factor base. -/
theorem restartFourCurrentActual_intrinsicCoreChartToWeight_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    let hcoprime := restartFourCertifiedPhase_coprime d hd
    (fun qy : ℝ × TwoRestartPhaseFactorState 4 ↦
      twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime
        qy.1 qy.2) =ᶠ[nhds (restartFourPhaseCoordinateJointMap d
          (d.qStar,
            restartFourPhaseCoefficientBase (d.alpha d.qStar)))]
      (fun qy ↦ restartFourCurrentIntrinsicCoreChartToWeight
        hd qy.1 qy.2) := by
  have hinverse :=
    restartFourCurrentActual_currentPhaseCoordinateInverse_eventuallyEq
      d hd halphaInterior
  filter_upwards [hinverse] with qy hqy
  unfold twoRestartCurrentIntrinsicCoreChartToWeight
    restartFourCurrentIntrinsicCoreChartToWeight
  rw [hqy]
  exact restartFourCurrentActual_phaseCoefficientChartToWeight_eq
    d hd halphaInterior qy.1
      (restartFourCurrentPhaseCoordinateInverse hd qy.1 qy.2)

/-- The scalar-to-factor translations use identical coordinate conventions
at restart four. -/
theorem restartFourCurrentActual_scalarToRawPhase_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (q : ℝ) (z : Fin 7 → ℝ) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartCurrentScalarToRawPhase source q z =
      restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d q z) := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  have hcritical : source.germ.criticalB q = restartFourCriticalB d q := by
    funext j
    rfl
  have hH : scalarHopfH source.removedRoot q = restartFourH d q := by
    rfl
  have hnormalZ :
      twoRestartNormalVector source.restart_ge_two z =
        ![z 1, z 2, z 3, z 4] := by
    unfold twoRestartNormalVector
    funext j
    fin_cases j <;> rfl
  have hnormalEq :
      twoRestartNormalVector source.restart_ge_two
          (source.germ.equilibrium source.restart_ge_two q) =
        ![0, restartFourCriticalB d q 0,
          restartFourCriticalB d q 1, restartFourCriticalB d q 2] := by
    rw [ScalarHopfLeadingGerm.equilibrium,
      twoRestartNormalVector_stateJoin, hcritical]
    funext j
    fin_cases j <;> rfl
  dsimp only [twoRestartCurrentScalarToRawPhase]
  rw [hnormalZ, hnormalEq]
  apply Prod.ext
  · rfl
  · funext j
    fin_cases j <;>
      simp [twoRestartPhaseIntrinsicBase,
        restartFourIntrinsicPhaseState,
        restartFourCurrentIntrinsicScalarToRawState,
        restartFourCurrentActualSpectralConfiguration]

/-- On the regular normalized moment locus, the two explicit coefficient
decoders agree.  They need not agree on arbitrary ambient six-vectors: the
restart-four decoder uses global moments, while the uniform decoder uses two
nodal ordinates.  The agreement follows because both invert the same
coefficient chart on its regular mass-one image. -/
theorem restartFourCurrentActual_phaseWeightToCoefficientChart_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    {q : ℝ} {w : Fin 6 → ℝ}
    (hq : q ∈ restartFourQInterval)
    (hdet : (finiteMomentGram 4 (restartFourCoreRoot d q) w).det ≠ 0)
    (hscale : degreeFourRecoveredScale (restartFourCoreRoot d q) w ≠ 0)
    (hAeval : ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartPhaseWeightToCoefficientChart source q w =
      restartFourPhaseWeightToCoefficientChart d q w := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  let c := restartFourPhaseWeightToCoefficientChart d q w
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    restartFourCoreRoot_injective_of_certificate hd hq
  have hforward : restartFourPhaseCoefficientChartToWeight d q c = w := by
    exact restartFourPhaseCoefficientChartToWeight_toChart hcore hdet hscale
      hAeval hsum
  have hsourceDomain : q ∈ source.parameterDomain := by
    exact hq
  have hcoreRoot : source.germ.coreRoot q = restartFourCoreRoot d q := by
    funext i
    rfl
  have hdelta : scalarHopfDelta source.germ.coreRoot q =
      restartFourDelta d q := by
    rfl
  have hAeval : ∀ i : Fin 6,
      (generalMonicPolynomial 4 c.2).eval
        (source.germ.coreRoot q i) ≠ 0 := by
    simpa only [c, restartFourPhaseWeightToCoefficientChart,
      degreeFourRecoveredPolynomial, canonicalMonicPolynomial, hcoreRoot] using
        hAeval
  have hrawOld : (∑ i : Fin 6,
      restartFourPhaseCoefficientRawWeight d q c.1
        (generalMonicPolynomial 4 c.2) i) ≠ 0 := by
    have hn := restartFour_recovered_phaseNormalizer_eq_scale
      hcore hdet hscale hAeval hsum
    intro hz
    have hz' : (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q
          (degreeFourRecoveredRoot (restartFourCoreRoot d q) w)
          (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w) i) = 0 := by
      simpa only [c, restartFourPhaseWeightToCoefficientChart,
        degreeFourRecoveredPolynomial, canonicalMonicPolynomial] using hz
    have : degreeFourRecoveredScale (restartFourCoreRoot d q) w = 0 := by
      rw [← hn, restartFourPhaseCoefficientNormalizer, hz', inv_zero]
    exact hscale this
  have hraw : (∑ i : Fin 6,
      twoRestartPhaseCoefficientRawWeight source q c.1
        (generalMonicPolynomial 4 c.2) i) ≠ 0 := by
    simpa only [c,
      twoRestartPhaseCoefficientRawWeight,
      restartFourPhaseCoefficientRawWeight, hcoreRoot, hdelta] using
        hrawOld
  have hsourceForward :
      twoRestartPhaseCoefficientChartToWeight source q c = w := by
    rw [restartFourCurrentActual_phaseCoefficientChartToWeight_eq]
    exact hforward
  have hsourceDet :
      (finiteMomentGram 4 (source.germ.coreRoot q)
        (twoRestartPhaseCoefficientChartToWeight source q c)).det ≠ 0 := by
    rw [hsourceForward]
    exact hdet
  change twoRestartPhaseWeightToCoefficientChart source q w = c
  rw [← hsourceForward]
  exact twoRestartPhaseWeightToCoefficientChart_chartToWeight
    hsourceDomain hAeval hraw hsourceDet

/-- The canonical finite reindexing does not alter the restart-four core
normalization. -/
theorem restartFourCurrentActual_normalizeCoreWeight_eq
    (w : Fin 8 → ℝ) :
    twoRestartCurrentNormalizeCoreWeight (r := 4) w =
      restartFourIntrinsicNormalizeCoreWeight w := by
  funext i
  fin_cases i <;>
    simp [twoRestartCurrentNormalizeCoreWeight,
      twoRestartCurrentNormalizeUncastCoreWeight,
      twoRestartUncastCoreWeight,
      twoRestartUncastExternalWeight,
      twoRestartWeightIndexEquiv,
      restartFourIntrinsicNormalizeCoreWeight,
      Fin.sum_univ_two] <;> ring

/-- The raw-to-scalar translation is likewise the same restart-four
translation. -/
theorem restartFourCurrentActual_rawPhaseToScalar_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    (q : ℝ) (y : TwoRestartPhaseFactorState 4)
    (external : Fin 2 → ℝ) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartCurrentRawPhaseToScalar source q y external =
      restartFourCurrentIntrinsicRawToScalarState d q
        (restartFourIntrinsicStateOfPhaseExternal y external) := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  have hcritical : source.germ.criticalB q = restartFourCriticalB d q := by
    funext j
    rfl
  have hH : scalarHopfH source.removedRoot q = restartFourH d q := by
    rfl
  have hnormalEq :
      twoRestartNormalVector source.restart_ge_two
          (source.germ.equilibrium source.restart_ge_two q) =
        ![0, restartFourCriticalB d q 0,
          restartFourCriticalB d q 1, restartFourCriticalB d q 2] := by
    rw [ScalarHopfLeadingGerm.equilibrium,
      twoRestartNormalVector_stateJoin, hcritical]
    funext j
    fin_cases j <;> rfl
  dsimp only [twoRestartCurrentRawPhaseToScalar]
  rw [hnormalEq]
  funext i
  fin_cases i <;>
    simp [twoRestartPhaseIntrinsicBase,
      twoRestartNormalUIndex,
      twoRestartNormalBIndex,
      restartFourIntrinsicStateOfPhaseExternal,
      restartFourCurrentIntrinsicRawToScalarState,
      scalarHopfStateJoin_four,
      restartFourCurrentActualSpectralConfiguration] <;> ring

/-- On the open partner locus, the full core decoder is the restart-four
decoder. -/
theorem restartFourCurrentActual_intrinsicCoreWeightToChart_eq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint)
    {q : ℝ} {w : Fin 6 → ℝ}
    (hq : q ∈ restartFourQInterval)
    (hdet : (finiteMomentGram 4 (restartFourCoreRoot d q) w).det ≠ 0)
    (hscale : degreeFourRecoveredScale (restartFourCoreRoot d q) w ≠ 0)
    (hAeval : ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) w).eval
        (restartFourCoreRoot d q i) ≠ 0)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hreg : RestartFourPhaseOpenNonzeroData d
      (q, restartFourPhaseWeightToCoefficientChart d q w)) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    twoRestartCurrentIntrinsicCoreWeightToChart source q w =
      restartFourCurrentIntrinsicCoreWeightToChart d q w := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  change twoRestartPhaseCoordinateMap source q
      (twoRestartPhaseWeightToCoefficientChart source q w) = _
  unfold
    restartFourCurrentIntrinsicCoreWeightToChart
  rw [restartFourCurrentActual_phaseWeightToCoefficientChart_eq
    d hd halphaInterior hq hdet hscale hAeval hsum]
  exact restartFourCurrentActual_phaseCoordinateMap_eq
    d hd halphaInterior hq
      (by simpa [restartFourPhaseIncomingEval] using hreg.incomingEval)
      (by simpa [restartFourPhasePartnerRawDet] using hreg.partnerRawDet)

/-! ## Germ equality of the complete physical returns -/

/-- The generic current encoder and the certified restart-four encoder have
the same germ at the retained scalar equilibrium. -/
theorem restartFourCurrentActual_intrinsicChartToWeight_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    let hcoprime := restartFourCertifiedPhase_coprime d hd
    (fun qz : TwoRestartParameterState 4 ↦
      twoRestartCurrentIntrinsicChartToWeight source hcoprime
        qz.1 qz.2) =ᶠ[nhds
          (source.parameter,
            source.germ.equilibrium source.restart_ge_two source.parameter)]
      (fun qz ↦ restartFourCurrentIntrinsicScalarChartToWeight
        hd qz.1 qz.2) := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  let hcoprime := restartFourCertifiedPhase_coprime d hd
  let p : TwoRestartParameterState 4 :=
    (source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter)
  let f : TwoRestartParameterState 4 →
      (ℝ × TwoRestartPhaseFactorState 4) :=
    fun qz ↦ (qz.1,
      twoRestartCurrentScalarToRawPhase source qz.1 qz.2)
  let c₀ := twoRestartPhaseCoefficientBase source source.parameter
    (source.germ.recovery source.parameter)
  have hf : ContinuousAt f p := by
    exact (analyticAt_fst.prod
      (twoRestartCurrentScalarToRawPhase_joint_analyticAt_base
        source)).continuousAt
  have hfbase : f p = restartFourPhaseCoordinateJointMap d
      (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
    calc
      f p = twoRestartPhaseCoordinateJointMap source
          (source.parameter, c₀) := by
        apply Prod.ext
        · rfl
        · dsimp only [f, p]
          rw [twoRestartCurrentScalarToRawPhase_equilibrium]
          exact (twoRestartPhaseCoordinateMap_base source
            source.parameter_mem (source.germ.recovery source.parameter)
              (twoRestartPhasePartner_base_det_ne_zero source)).symm
      _ = restartFourPhaseCoordinateJointMap d
          (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
        exact
          (restartFourCurrentActual_phaseCoordinateJointMap_eventuallyEq
            d hd halphaInterior).eq_of_nhds
  have hcore :=
    restartFourCurrentActual_intrinsicCoreChartToWeight_eventuallyEq
      d hd halphaInterior
  have hpull : ∀ᶠ qz in nhds p,
      twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime
          qz.1 (twoRestartCurrentScalarToRawPhase
            source qz.1 qz.2) =
        restartFourCurrentIntrinsicCoreChartToWeight hd qz.1
          (twoRestartCurrentScalarToRawPhase source qz.1 qz.2) := by
    have ht : Tendsto f (nhds p)
        (nhds (restartFourPhaseCoordinateJointMap d
          (d.qStar, restartFourPhaseCoefficientBase (d.alpha d.qStar)))) := by
      rw [← hfbase]
      exact hf
    exact ht.eventually hcore
  filter_upwards [hpull] with qz hcoreEq
  have hraw : twoRestartCurrentScalarToRawPhase source qz.1 qz.2 =
      restartFourIntrinsicPhaseState
        (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) := by
    exact restartFourCurrentActual_scalarToRawPhase_eq
      d hd halphaInterior qz.1 qz.2
  have hcoreEq' :
      twoRestartCurrentIntrinsicCoreChartToWeight source hcoprime qz.1
          (restartFourIntrinsicPhaseState
            (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2)) =
        restartFourCurrentIntrinsicCoreChartToWeight hd qz.1
          (restartFourIntrinsicPhaseState
            (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2)) := by
    rw [← hraw]
    exact hcoreEq
  have huncast :
      twoRestartCurrentIntrinsicChartToUncastWeight source hcoprime
          qz.1 qz.2 =
        Fin.append
          (fun i ↦ twoRestartPhysicalRemainingMass qz.2 *
            restartFourCurrentIntrinsicCoreChartToWeight hd qz.1
              (restartFourIntrinsicPhaseState
                (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2)) i)
          (scalarHopfStatePhi qz.2) := by
    unfold twoRestartCurrentIntrinsicChartToUncastWeight
    rw [hraw, hcoreEq']
  unfold twoRestartCurrentIntrinsicChartToWeight
  rw [huncast]
  unfold restartFourCurrentIntrinsicScalarChartToWeight
    restartFourCurrentIntrinsicChartToWeight
  have hequiv (i : Fin 8) : twoRestartWeightIndexEquiv 4 i = i := by
    apply Fin.ext
    rfl
  have hremaining : twoRestartPhysicalRemainingMass qz.2 =
      1 - (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 5 -
        (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 6 := by
    simp [twoRestartPhysicalRemainingMass,
      restartFourCurrentIntrinsicScalarToRawState,
      scalarHopfStatePhi, Fin.sum_univ_two]
    ring
  funext i
  simp only [Function.comp_apply]
  rw [hequiv i]
  fin_cases i
  · change twoRestartPhysicalRemainingMass qz.2 * _ =
      (1 - (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 5 -
        (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 6) * _
    rw [hremaining]
    congr 1
  · change twoRestartPhysicalRemainingMass qz.2 * _ =
      (1 - (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 5 -
        (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 6) * _
    rw [hremaining]
    congr 1
  · change twoRestartPhysicalRemainingMass qz.2 * _ =
      (1 - (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 5 -
        (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 6) * _
    rw [hremaining]
    congr 1
  · change twoRestartPhysicalRemainingMass qz.2 * _ =
      (1 - (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 5 -
        (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 6) * _
    rw [hremaining]
    congr 1
  · change twoRestartPhysicalRemainingMass qz.2 * _ =
      (1 - (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 5 -
        (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 6) * _
    rw [hremaining]
    congr 1
  · change twoRestartPhysicalRemainingMass qz.2 * _ =
      (1 - (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 5 -
        (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 6) * _
    rw [hremaining]
    congr 1
  · change scalarHopfStatePhi qz.2 0 =
      (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 5
    rfl
  · change scalarHopfStatePhi qz.2 1 =
      (restartFourCurrentIntrinsicScalarToRawState d qz.1 qz.2) 6
    rfl

/-- On the regular mass-one germ at the certified fixed-sheet weight, the
generic decoder is exactly the restart-four current decoder. -/
theorem restartFourCurrentActual_intrinsicWeightToChart_eventuallyEq_of_sum
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let source := restartFourCurrentActualSpectralConfiguration
      d hd halphaInterior
    ∀ᶠ qw in nhds
        (d.qStar,
          restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)),
      (∑ i, qw.2 i = 1) →
        twoRestartCurrentIntrinsicWeightToChart
            source qw.1 qw.2 =
          restartFourCurrentIntrinsicScalarWeightToChart d qw.1 qw.2 := by
  let source := restartFourCurrentActualSpectralConfiguration
    d hd halphaInterior
  let p : ℝ × (Fin 8 → ℝ) :=
    (d.qStar,
      restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar))
  let core : (ℝ × (Fin 8 → ℝ)) → (Fin 6 → ℝ) :=
    fun qw ↦ restartFourIntrinsicNormalizeCoreWeight qw.2
  let coefficient : (ℝ × (Fin 8 → ℝ)) →
      (ℝ × RestartFourPhaseCoefficientState) :=
    fun qw ↦ (qw.1,
      restartFourPhaseWeightToCoefficientChart d qw.1 (core qw))
  have hcoreAnalytic : AnalyticAt ℝ core p := by
    change AnalyticAt ℝ
      (restartFourIntrinsicNormalizeCoreWeight ∘ Prod.snd) p
    exact (restartFourIntrinsicNormalizeCoreWeight_analyticAt_embeddedWeightP
      d d.qStar (d.alpha d.qStar)).comp_of_eq analyticAt_snd rfl
  have hcoreBase : core p =
      restartFourWeightP d d.qStar (d.alpha d.qStar) := by
    exact restartFourIntrinsicNormalizeCoreWeight_embeddedWeightP
      d d.qStar (d.alpha d.qStar)
  have hcoefficientAnalytic : AnalyticAt ℝ coefficient p := by
    have hpair : AnalyticAt ℝ
        (fun qw : ℝ × (Fin 8 → ℝ) ↦ (qw.1, core qw)) p :=
      analyticAt_fst.prod hcoreAnalytic
    change AnalyticAt ℝ
      ((fun qw : ℝ × (Fin 6 → ℝ) ↦
        (qw.1, restartFourPhaseWeightToCoefficientChart d qw.1 qw.2)) ∘
          fun qw : ℝ × (Fin 8 → ℝ) ↦ (qw.1, core qw)) p
    exact (analyticAt_fst.prod
      (restartFourPhaseWeightToCoefficientChart_joint_analyticAt_of_certificate
        hd)).comp_of_eq hpair (by
          apply Prod.ext
          · rfl
          · exact hcoreBase)
  have hcoefficientBase : coefficient p =
      (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar)) := by
    apply Prod.ext
    · rfl
    · dsimp only [coefficient]
      rw [hcoreBase]
      exact restartFourPhaseWeightToCoefficientChart_weightP_of_certificate hd
  have hcoefficientTendsto : Tendsto coefficient (nhds p)
      (nhds (d.qStar,
        restartFourPhaseCoefficientBase (d.alpha d.qStar))) := by
    rw [← hcoefficientBase]
    exact hcoefficientAnalytic.continuousAt
  have hmap : ∀ᶠ qw in nhds p,
      twoRestartPhaseCoordinateJointMap source (coefficient qw) =
        restartFourPhaseCoordinateJointMap d (coefficient qw) :=
    hcoefficientTendsto.eventually
      (restartFourCurrentActual_phaseCoordinateJointMap_eventuallyEq
        d hd halphaInterior)
  have hregular := restartFourCurrentExactChartCoreRegular_eventually hd
  have hparameter : ∀ᶠ qw in nhds p, qw.1 ∈ restartFourQInterval :=
    continuousAt_fst.eventually (restartFour_eventually_parameter_mem hd)
  change ∀ᶠ qw in nhds p, _
  filter_upwards [hmap, hregular, hparameter] with qw hmap hregular hq
  intro hsum
  have hnormalize :
      twoRestartCurrentNormalizeCoreWeight (r := 4) qw.2 =
        restartFourIntrinsicNormalizeCoreWeight qw.2 :=
    restartFourCurrentActual_normalizeCoreWeight_eq qw.2
  have hcoreSum : ∑ i : Fin 6,
      restartFourIntrinsicNormalizeCoreWeight qw.2 i = 1 :=
    restartFourIntrinsicNormalizeCoreWeight_sum hsum hregular.remaining_ne
  have hcoefficient :
      twoRestartPhaseWeightToCoefficientChart source qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2) =
        restartFourPhaseWeightToCoefficientChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2) :=
    restartFourCurrentActual_phaseWeightToCoefficientChart_eq
      d hd halphaInterior hq hregular.gram_det_ne
        hregular.recovered_scale_ne hregular.recovered_eval_ne hcoreSum
  have hphase :
      twoRestartPhaseCoordinateMap source qw.1
          (restartFourPhaseWeightToCoefficientChart d qw.1
            (restartFourIntrinsicNormalizeCoreWeight qw.2)) =
        restartFourPhaseCoordinateMap d qw.1
          (restartFourPhaseWeightToCoefficientChart d qw.1
            (restartFourIntrinsicNormalizeCoreWeight qw.2)) := by
    exact congrArg Prod.snd hmap
  have hcore :
      twoRestartCurrentIntrinsicCoreWeightToChart source qw.1
          (twoRestartCurrentNormalizeCoreWeight (r := 4) qw.2) =
        restartFourCurrentIntrinsicCoreWeightToChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2) := by
    unfold twoRestartCurrentIntrinsicCoreWeightToChart
      restartFourCurrentIntrinsicCoreWeightToChart
    rw [hnormalize, hcoefficient]
    exact hphase
  have hexternal :
      twoRestartUncastExternalWeight
          (qw.2 ∘ (twoRestartWeightIndexEquiv 4).symm) =
        ![qw.2 6, qw.2 7] := by
    funext g
    fin_cases g <;>
      simp [twoRestartUncastExternalWeight,
        twoRestartWeightIndexEquiv]
  unfold twoRestartCurrentIntrinsicWeightToChart
    twoRestartCurrentIntrinsicUncastWeightToChart
    restartFourCurrentIntrinsicScalarWeightToChart
    restartFourCurrentIntrinsicWeightToChart
  change twoRestartCurrentRawPhaseToScalar source qw.1
      (twoRestartCurrentIntrinsicCoreWeightToChart source qw.1
        (twoRestartCurrentNormalizeCoreWeight (r := 4) qw.2))
      (twoRestartUncastExternalWeight
        (qw.2 ∘ (twoRestartWeightIndexEquiv 4).symm)) =
    restartFourCurrentIntrinsicRawToScalarState d qw.1
      (restartFourIntrinsicStateOfPhaseExternal
        (restartFourCurrentIntrinsicCoreWeightToChart d qw.1
          (restartFourIntrinsicNormalizeCoreWeight qw.2))
        ![qw.2 6, qw.2 7])
  rw [hcore, hexternal,
    restartFourCurrentActual_rawPhaseToScalar_eq]

/-- The generic current physical return and the certified
restart-four current return are the same germ at the retained equilibrium. -/
theorem restartFourCurrentActual_intrinsicPhysicalJointReturn_eventuallyEq
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let regular := restartFourCurrentActualTwoRestartRegularHopfConfiguration
      d hd halphaInterior
    twoRestartCurrentIntrinsicPhysicalJointReturn
        regular.source regular.phase_coprime =ᶠ[nhds
          (regular.source.parameter,
            regular.source.germ.equilibrium
              regular.source.restart_ge_two regular.source.parameter)]
      restartFourCurrentIntrinsicJointChartReturn d hd := by
  let regular := restartFourCurrentActualTwoRestartRegularHopfConfiguration
    d hd halphaInterior
  let source := regular.source
  let p : ℝ × (Fin 7 → ℝ) :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  change twoRestartCurrentIntrinsicPhysicalJointReturn
      source regular.phase_coprime =ᶠ[nhds
        (source.parameter,
          source.germ.equilibrium source.restart_ge_two source.parameter)]
    restartFourCurrentIntrinsicJointChartReturn d hd
  have hsourceParameter : source.parameter = d.qStar := by
    rfl
  have hsourceEquilibrium :
      source.germ.equilibrium source.restart_ge_two source.parameter =
        restartFourLeadingEquilibrium d d.qStar := by
    rw [hsourceParameter]
    exact restartFourCurrentActualSpectralConfiguration_equilibrium
      hd halphaInterior d.qStar
  have hsourceBase :
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) = p := by
    exact Prod.ext hsourceParameter hsourceEquilibrium
  have hencoder : ∀ᶠ qz in nhds p,
      twoRestartCurrentIntrinsicChartToWeight source
          regular.phase_coprime qz.1 qz.2 =
        restartFourCurrentIntrinsicScalarChartToWeight hd qz.1 qz.2 := by
    rw [← hsourceBase]
    exact restartFourCurrentActual_intrinsicChartToWeight_eventuallyEq
      d hd halphaInterior
  let returnedPair : (ℝ × (Fin 7 → ℝ)) →
      (ℝ × (Fin 8 → ℝ)) :=
    fun qz ↦ (qz.1, restartFourCurrentReturnedWeight hd qz)
  have hreturnedPairAnalytic : AnalyticAt ℝ returnedPair p := by
    exact analyticAt_fst.prod (restartFourCurrentReturnedWeight_analyticAt hd)
  have hreturnedPairBase : returnedPair p =
      (d.qStar,
        restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar)) := by
    apply Prod.ext
    · rfl
    · exact restartFourCurrentReturnedWeight_base hd
  have hreturnedPairTendsto : Tendsto returnedPair (nhds p)
      (nhds (d.qStar,
        restartFourEmbeddedWeightP d d.qStar (d.alpha d.qStar))) := by
    rw [← hreturnedPairBase]
    exact hreturnedPairAnalytic.continuousAt
  have hdecoder : ∀ᶠ qz in nhds p,
      (∑ i, restartFourCurrentReturnedWeight hd qz i = 1) →
        twoRestartCurrentIntrinsicWeightToChart source qz.1
            (restartFourCurrentReturnedWeight hd qz) =
          restartFourCurrentIntrinsicScalarWeightToChart d qz.1
            (restartFourCurrentReturnedWeight hd qz) := by
    exact hreturnedPairTendsto.eventually
      (restartFourCurrentActual_intrinsicWeightToChart_eventuallyEq_of_sum
        d hd halphaInterior)
  have hsum := restartFourCurrentReturnedWeight_sum_eventually hd
  rw [hsourceBase]
  filter_upwards [hencoder, hdecoder, hsum] with qz hencoder hdecoder hsum
  have hspectrum : source.spectrumAt qz.1 =
      restartFourSelectedSpectrum d qz.1 := by
    funext i
    fin_cases i <;> rfl
  have hreturned :
      spectralExactSquaredWeightReturn source qz.1
          (twoRestartCurrentIntrinsicChartToWeight source
            regular.phase_coprime qz.1 qz.2) =
        restartFourCurrentReturnedWeight hd qz := by
    rw [hencoder]
    unfold spectralExactSquaredWeightReturn
      restartFourCurrentReturnedWeight
      restartFourSelectedSquaredWeightReturn
    rw [hspectrum]
  unfold twoRestartCurrentIntrinsicPhysicalJointReturn
    twoRestartCurrentIntrinsicPhysicalReturn
    restartFourCurrentIntrinsicJointChartReturn
  rw [hreturned, hdecoder hsum]
  rfl

/-- The certified restart-four current return realizes the generic
physical return after transport across their checked germ equality. -/
def restartFourCurrentActualTwoRestartRealizedRegularHopfConfiguration
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (halphaInterior : d.alpha d.qStar ∈
      Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    TwoRestartRealizedRegularHopfConfiguration 4 := by
  let regular := restartFourCurrentActualTwoRestartRegularHopfConfiguration
    d hd halphaInterior
  let source := regular.source
  have hcertified : TwoRestartQuadraticJetRealization source
      (restartFourCurrentIntrinsicJointChartReturn d hd) := by
    exact restartFourCurrentActual_quadraticJetRealization
      d hd halphaInterior
  have hliteral : AnalyticAt ℝ
      (twoRestartCurrentIntrinsicPhysicalJointReturn
        source regular.phase_coprime)
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    exact twoRestartCurrentIntrinsicPhysicalJointReturn_analyticAt_base
      regular
  have hgerm :
      twoRestartCurrentIntrinsicPhysicalJointReturn
          source regular.phase_coprime =ᶠ[nhds
            (source.parameter,
              source.germ.equilibrium source.restart_ge_two source.parameter)]
        restartFourCurrentIntrinsicJointChartReturn d hd := by
    exact restartFourCurrentActual_intrinsicPhysicalJointReturn_eventuallyEq
      d hd halphaInterior
  exact
    { regular := regular
      quadraticJet := hcertified.congr_of_eventuallyEq hliteral hgerm }

/-- The kernel-checked restart-four numerical certificate supplies a
literal-return-realized regular base, with no realization interface as
an assumption. -/
theorem nonempty_twoRestartRealizedRegularHopfConfiguration_four :
    Nonempty (TwoRestartRealizedRegularHopfConfiguration 4) := by
  obtain ⟨d, hd, halphaInterior⟩ :=
    exists_restartFourAlgebraicHopfCertificate_with_alphaInterior_certified
  exact ⟨restartFourCurrentActualTwoRestartRealizedRegularHopfConfiguration
    d hd halphaInterior⟩

end

end ProofProject

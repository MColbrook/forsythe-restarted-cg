module

public import ProofProject.SixNodeSignedEndpointMovingNormalOppositeJetBoundary
public import ProofProject.SixNodeSignedEndpointMovingNormalFaceEvenJets
public import ProofProject.SixNodeSignedEndpointMovingNormalRegularQuotients
public import ProofProject.SmoothOuterSquareGeometry

@[expose] public section


/-!
# Moving-normal outer collision data

This module combines the four checked geometric germs of the actual
current-to-return root increments with the regular outer square quotients.
The common outer-square cancellation theorem then supplies the quotient
germs consumed by the two reflected collision-side Hadamard divisions.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

/-- The actual signed endpoint return has the complete paired outer
collision datum at every regular two-face fixed-sheet base whose retained
masses are positive. -/
theorem nonempty_sixNodeSignedEndpointMovingNormalOuterCollisionData
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    Nonempty (SixNodeSignedEndpointMovingNormalOuterCollisionData
      deltaRho deltaSigma target₀) := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  have hamplitude₀ : target₀.1 = 0 := by rfl
  have hnormal₀ : target₀.2.2 = 0 :=
    sixNodeSignedEndpointJointCoordinateMap_zero_normal
      hlam hdet henergy hdetNext henergyNext hfixed
  obtain ⟨qRho, qSigma, hqRho, hqSigma, houterRho, houterSigma⟩ :=
    exists_sixNodeSignedEndpointMovingNormalRootIncrement_sq_factors_contDiffAt_four
      (pivot := pivot) hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  let factRho : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ t.1.1 ^ 2 * qRho t
  let factSigma : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ t.1.2 ^ 2 * qSigma t
  have hfactRho : ContDiffAt ℝ 4 factRho target₀ := by
    have hx : ContDiffAt ℝ 4
        (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.1.1 ^ 2)
        target₀ := by fun_prop
    exact hx.mul hqRho
  have hfactSigma : ContDiffAt ℝ 4 factSigma target₀ := by
    have hy : ContDiffAt ℝ 4
        (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.1.2 ^ 2)
        target₀ := by fun_prop
    exact hy.mul hqSigma
  have hdeltaRho : ContDiffAt ℝ 4 deltaRho target₀ :=
    hfactRho.congr_of_eventuallyEq houterRho
  have hdeltaSigma : ContDiffAt ℝ 4 deltaSigma target₀ :=
    hfactSigma.congr_of_eventuallyEq houterSigma
  have hdeltaRhoLocal : ∀ᶠ t in nhds target₀,
      DifferentiableAt ℝ deltaRho t :=
    (hdeltaRho.eventually (by simp)).mono fun _ h ↦
      h.differentiableAt (by norm_num)
  have hdeltaSigmaLocal : ∀ᶠ t in nhds target₀,
      DifferentiableAt ℝ deltaSigma t :=
    (hdeltaSigma.eventually (by simp)).mono fun _ h ↦
      h.differentiableAt (by norm_num)
  let nestedBase : SixNodeSignedEndpointNestedCollisionPoint :=
    (((((0, target₀.2.1), 0), 0), 0))
  have hlowerBase :
      sixNodeSignedEndpointLowerNestedPack nestedBase = target₀ := by
    have hz0 : target₀.2.2 0 = 0 := congrFun hnormal₀ 0
    have hz1 : target₀.2.2 1 = 0 := congrFun hnormal₀ 1
    apply Prod.ext
    · exact hamplitude₀.symm
    apply Prod.ext
    · rfl
    funext i
    fin_cases i
    · simpa [nestedBase, sixNodeSignedEndpointLowerNestedPack] using hz0.symm
    · simpa [nestedBase, sixNodeSignedEndpointLowerNestedPack] using hz1.symm
  have hupperBase :
      sixNodeSignedEndpointUpperNestedPack nestedBase = target₀ := by
    have hz0 : target₀.2.2 0 = 0 := congrFun hnormal₀ 0
    have hz1 : target₀.2.2 1 = 0 := congrFun hnormal₀ 1
    apply Prod.ext
    · exact hamplitude₀.symm
    apply Prod.ext
    · rfl
    funext i
    fin_cases i
    · simpa [nestedBase, sixNodeSignedEndpointUpperNestedPack] using hz0.symm
    · simpa [nestedBase, sixNodeSignedEndpointUpperNestedPack] using hz1.symm
  have hlowerT : Tendsto sixNodeSignedEndpointLowerNestedPack
      (nhds nestedBase) (nhds target₀) := by
    rw [← hlowerBase]
    exact contDiff_sixNodeSignedEndpointLowerNestedPack.continuous.continuousAt.tendsto
  have hupperT : Tendsto sixNodeSignedEndpointUpperNestedPack
      (nhds nestedBase) (nhds target₀) := by
    rw [← hupperBase]
    exact contDiff_sixNodeSignedEndpointUpperNestedPack.continuous.continuousAt.tendsto
  have hqRhoNested : ContDiffAt ℝ 4
      (fun p ↦ qRho (sixNodeSignedEndpointLowerNestedPack p)) nestedBase := by
    have houter : ContDiffAt ℝ 4 qRho
        (sixNodeSignedEndpointLowerNestedPack nestedBase) := by
      rw [hlowerBase]
      exact hqRho
    exact houter.comp nestedBase
      (contDiff_sixNodeSignedEndpointLowerNestedPack.contDiffAt.of_le
        (by norm_num))
  have hqSigmaNested : ContDiffAt ℝ 4
      (fun p ↦ qSigma (sixNodeSignedEndpointUpperNestedPack p)) nestedBase := by
    have houter : ContDiffAt ℝ 4 qSigma
        (sixNodeSignedEndpointUpperNestedPack nestedBase) := by
      rw [hupperBase]
      exact hqSigma
    exact houter.comp nestedBase
      (contDiff_sixNodeSignedEndpointUpperNestedPack.contDiffAt.of_le
        (by norm_num))
  have hfactorRhoNested : ∀ᶠ p in nhds nestedBase,
      deltaRho (sixNodeSignedEndpointLowerNestedPack p) =
        p.1.1.1.1 ^ 2 * qRho
          (sixNodeSignedEndpointLowerNestedPack p) := by
    have hpull := hlowerT.eventually houterRho
    filter_upwards [hpull] with p hp
    change sixNodeSignedEndpointLowerRootIncrement lam base gamma beta pivot
        ((inv (movingInv (sixNodeSignedEndpointLowerNestedPack p))).2,
          (inv (movingInv (sixNodeSignedEndpointLowerNestedPack p))).1) =
      p.1.1.1.1 ^ 2 * qRho (sixNodeSignedEndpointLowerNestedPack p)
    simpa only [sixNodeSignedEndpointLowerNestedPack] using hp
  have hfactorSigmaNested : ∀ᶠ p in nhds nestedBase,
      deltaSigma (sixNodeSignedEndpointUpperNestedPack p) =
        p.1.1.1.1 ^ 2 * qSigma
          (sixNodeSignedEndpointUpperNestedPack p) := by
    have hpull := hupperT.eventually houterSigma
    filter_upwards [hpull] with p hp
    change sixNodeSignedEndpointUpperRootIncrement lam base gamma beta pivot
        ((inv (movingInv (sixNodeSignedEndpointUpperNestedPack p))).2,
          (inv (movingInv (sixNodeSignedEndpointUpperNestedPack p))).1) =
      p.1.1.1.1 ^ 2 * qSigma (sixNodeSignedEndpointUpperNestedPack p)
    simpa only [sixNodeSignedEndpointUpperNestedPack] using hp
  have hcornerTarget :=
    eventually_sixNodeSignedEndpointMovingNormalRootIncrements_eq_zero_of_normal_zero
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hcornerTargetRho :=
    hcornerTarget.mono (fun _ ht hn ↦ (ht hn).1)
  have hcornerTargetSigma :=
    hcornerTarget.mono (fun _ ht hn ↦ (ht hn).2)
  have hfaceTarget :=
    eventually_sixNodeSignedEndpointMovingNormalRootIncrements_eq_zero_on_opposite_faces
      (pivot := pivot) hlam hgb hgp hbp horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hsum hfixed hcoprime
  have hfaceTargetRho := hfaceTarget.mono (fun _ ht ↦ ht.1)
  have hfaceTargetSigma := hfaceTarget.mono (fun _ ht ↦ ht.2)
  obtain ⟨hevenTargetRho, hevenTargetSigma⟩ :=
    eventually_sixNodeSignedEndpointMovingNormalRootIncrements_neg_opposite
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hjetTarget :=
    eventually_sixNodeSignedEndpointMovingNormalRootIncrements_opposite_fderiv_eq_zero
      (pivot := pivot) hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  let lowerCorner : SixNodeSignedEndpointNestedRemainder × ℝ →
      SixNodeSignedEndpointParameterizedTarget := fun ry ↦
    sixNodeSignedEndpointLowerNestedPack ((ry, 0), 0)
  let upperCorner : SixNodeSignedEndpointNestedRemainder × ℝ →
      SixNodeSignedEndpointParameterizedTarget := fun ry ↦
    sixNodeSignedEndpointUpperNestedPack ((ry, 0), 0)
  have hlowerCornerBase : lowerCorner
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0) = target₀ := by
    exact hlowerBase
  have hupperCornerBase : upperCorner
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0) = target₀ := by
    exact hupperBase
  have hlowerCornerT : Tendsto lowerCorner
      (nhds (sixNodeSignedEndpointNestedCollisionBase target₀, 0))
      (nhds target₀) := by
    rw [← hlowerCornerBase]
    have hinsert : Continuous
        (fun ry : SixNodeSignedEndpointNestedRemainder × ℝ ↦
          ((ry, (0 : ℝ)), (0 : ℝ))) := by fun_prop
    exact (contDiff_sixNodeSignedEndpointLowerNestedPack.continuous.comp
      hinsert).continuousAt.tendsto
  have hupperCornerT : Tendsto upperCorner
      (nhds (sixNodeSignedEndpointNestedCollisionBase target₀, 0))
      (nhds target₀) := by
    rw [← hupperCornerBase]
    have hinsert : Continuous
        (fun ry : SixNodeSignedEndpointNestedRemainder × ℝ ↦
          ((ry, (0 : ℝ)), (0 : ℝ))) := by fun_prop
    exact (contDiff_sixNodeSignedEndpointUpperNestedPack.continuous.comp
      hinsert).continuousAt.tendsto
  have hcornerRho : ∀ᶠ ry in nhds
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      deltaRho (sixNodeSignedEndpointLowerNestedPack ((ry, 0), 0)) = 0 := by
    have hpull := hlowerCornerT.eventually hcornerTargetRho
    filter_upwards [hpull] with ry hr
    apply hr
    funext i
    fin_cases i <;> rfl
  have hcornerSigma : ∀ᶠ ry in nhds
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      deltaSigma (sixNodeSignedEndpointUpperNestedPack ((ry, 0), 0)) = 0 := by
    have hpull := hupperCornerT.eventually hcornerTargetSigma
    filter_upwards [hpull] with ry hr
    apply hr
    funext i
    fin_cases i <;> rfl
  have hlinearRho : ∀ᶠ ry in nhds
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      fderiv ℝ
        (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
          deltaRho (sixNodeSignedEndpointLowerNestedPack (p, 0)))
        (ry, 0) (0, 1) = 0 := by
    have hj := hlowerCornerT.eventually hjetTarget
    have hd := hlowerCornerT.eventually hdeltaRhoLocal
    filter_upwards [hj, hd] with ry hjry hdry
    rw [fderiv_comp_sixNodeSignedEndpointLowerNestedPack_resetPrimary_apply_opposite
      deltaRho (ry, 0) hdry]
    exact (hjry (by funext i; fin_cases i <;> rfl)).1
  have hlinearSigma : ∀ᶠ ry in nhds
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      fderiv ℝ
        (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
          deltaSigma (sixNodeSignedEndpointUpperNestedPack (p, 0)))
        (ry, 0) (0, 1) = 0 := by
    have hj := hupperCornerT.eventually hjetTarget
    have hd := hupperCornerT.eventually hdeltaSigmaLocal
    filter_upwards [hj, hd] with ry hjry hdry
    rw [fderiv_comp_sixNodeSignedEndpointUpperNestedPack_resetPrimary_apply_opposite
      deltaSigma (ry, 0) hdry]
    exact (hjry (by funext i; fin_cases i <;> rfl)).2
  let lowerFace : SixNodeSignedEndpointNestedRemainder × ℝ →
      SixNodeSignedEndpointParameterizedTarget := fun rs ↦
    sixNodeSignedEndpointLowerNestedPack (((rs.1, 0), rs.2), 0)
  let upperFace : SixNodeSignedEndpointNestedRemainder × ℝ →
      SixNodeSignedEndpointParameterizedTarget := fun rs ↦
    sixNodeSignedEndpointUpperNestedPack (((rs.1, 0), rs.2), 0)
  have hlowerFaceBase : lowerFace
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0) = target₀ := by
    exact hlowerBase
  have hupperFaceBase : upperFace
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0) = target₀ := by
    exact hupperBase
  have hlowerFaceT : Tendsto lowerFace
      (nhds (sixNodeSignedEndpointNestedCollisionBase target₀, 0))
      (nhds target₀) := by
    rw [← hlowerFaceBase]
    have hinsert : Continuous
        (fun rs : SixNodeSignedEndpointNestedRemainder × ℝ ↦
          (((rs.1, (0 : ℝ)), rs.2), (0 : ℝ))) := by fun_prop
    exact (contDiff_sixNodeSignedEndpointLowerNestedPack.continuous.comp
      hinsert).continuousAt.tendsto
  have hupperFaceT : Tendsto upperFace
      (nhds (sixNodeSignedEndpointNestedCollisionBase target₀, 0))
      (nhds target₀) := by
    rw [← hupperFaceBase]
    have hinsert : Continuous
        (fun rs : SixNodeSignedEndpointNestedRemainder × ℝ ↦
          (((rs.1, (0 : ℝ)), rs.2), (0 : ℝ))) := by fun_prop
    exact (contDiff_sixNodeSignedEndpointUpperNestedPack.continuous.comp
      hinsert).continuousAt.tendsto
  have hfaceRho : ∀ᶠ rs in nhds
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      deltaRho (sixNodeSignedEndpointLowerNestedPack
        (((rs.1, 0), rs.2), 0)) = 0 := by
    have hpull := hlowerFaceT.eventually hfaceTargetRho
    filter_upwards [hpull] with rs hr
    exact hr (by rfl) (by rfl)
  have hfaceSigma : ∀ᶠ rs in nhds
      (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      deltaSigma (sixNodeSignedEndpointUpperNestedPack
        (((rs.1, 0), rs.2), 0)) = 0 := by
    have hpull := hupperFaceT.eventually hfaceTargetSigma
    filter_upwards [hpull] with rs hr
    exact hr (by rfl) (by rfl)
  let lowerEvenBase : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ :=
    ((sixNodeSignedEndpointNestedCollisionBase target₀, 0), 0)
  let lowerReset : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ →
      SixNodeSignedEndpointParameterizedTarget := fun p ↦
    sixNodeSignedEndpointLowerNestedPack (p, 0)
  let upperReset : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ →
      SixNodeSignedEndpointParameterizedTarget := fun p ↦
    sixNodeSignedEndpointUpperNestedPack (p, 0)
  have hlowerResetBase : lowerReset lowerEvenBase = target₀ := hlowerBase
  have hupperResetBase : upperReset lowerEvenBase = target₀ := hupperBase
  have hlowerResetT : Tendsto lowerReset (nhds lowerEvenBase) (nhds target₀) := by
    rw [← hlowerResetBase]
    have hinsert : Continuous
        (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
          (p, (0 : ℝ))) := by fun_prop
    exact (contDiff_sixNodeSignedEndpointLowerNestedPack.continuous.comp
      hinsert).continuousAt.tendsto
  have hupperResetT : Tendsto upperReset (nhds lowerEvenBase) (nhds target₀) := by
    rw [← hupperResetBase]
    have hinsert : Continuous
        (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
          (p, (0 : ℝ))) := by fun_prop
    exact (contDiff_sixNodeSignedEndpointUpperNestedPack.continuous.comp
      hinsert).continuousAt.tendsto
  have hevenRho :
      (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        deltaRho (sixNodeSignedEndpointLowerNestedPack
          (((p.1.1, -p.1.2), p.2), 0))) =ᶠ[nhds lowerEvenBase]
      (fun p ↦ deltaRho (sixNodeSignedEndpointLowerNestedPack
        (((p.1.1, p.1.2), p.2), 0))) := by
    have hpull := hlowerResetT.eventually hevenTargetRho
    filter_upwards [hpull] with p hp
    simpa [lowerReset, sixNodeSignedEndpointTargetNegUpper,
      sixNodeSignedEndpointLowerNestedPack] using hp
  have hevenSigma :
      (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        deltaSigma (sixNodeSignedEndpointUpperNestedPack
          (((p.1.1, -p.1.2), p.2), 0))) =ᶠ[nhds lowerEvenBase]
      (fun p ↦ deltaSigma (sixNodeSignedEndpointUpperNestedPack
        (((p.1.1, p.1.2), p.2), 0))) := by
    have hpull := hupperResetT.eventually hevenTargetSigma
    filter_upwards [hpull] with p hp
    simpa [upperReset, sixNodeSignedEndpointTargetNegLower,
      sixNodeSignedEndpointUpperNestedPack] using hp
  have hgeomRho := outerSquareGeometry_of_factor
    (delta := fun p ↦ deltaRho (sixNodeSignedEndpointLowerNestedPack p))
    (q := fun p ↦ qRho (sixNodeSignedEndpointLowerNestedPack p))
    (H₀ := target₀.2.1) hqRhoNested hfactorRhoNested
      hcornerRho hlinearRho hfaceRho hevenRho
  have hgeomSigma := outerSquareGeometry_of_factor
    (delta := fun p ↦ deltaSigma (sixNodeSignedEndpointUpperNestedPack p))
    (q := fun p ↦ qSigma (sixNodeSignedEndpointUpperNestedPack p))
    (H₀ := target₀.2.1) hqSigmaNested hfactorSigmaNested
      hcornerSigma hlinearSigma hfaceSigma hevenSigma
  obtain ⟨hlowerJet, hlowerPrincipal⟩ :=
    exists_sixNodeSignedEndpointLowerCollisionSideJet_of_face_even
      hamplitude₀ hnormal₀ hqRho hgeomRho.1 hgeomRho.2.1
        hgeomRho.2.2.1 hgeomRho.2.2.2
  obtain ⟨hupperJet, hupperPrincipal⟩ :=
    exists_sixNodeSignedEndpointUpperCollisionSideJet_of_face_even
      hamplitude₀ hnormal₀ hqSigma hgeomSigma.1 hgeomSigma.2.1
        hgeomSigma.2.2.1 hgeomSigma.2.2.2
  exact ⟨{
    qRho := qRho
    qSigma := qSigma
    qRho_contDiffAt_four := hqRho
    qSigma_contDiffAt_four := hqSigma
    qRho_continuousAt := hqRho.continuousAt
    qSigma_continuousAt := hqSigma.continuousAt
    outerRho := houterRho
    outerSigma := houterSigma
    collisionJets := { lower := hlowerJet, upper := hupperJet }
    lowerPrincipal_eq_fderiv := hlowerPrincipal
    upperPrincipal_eq_fderiv := hupperPrincipal }⟩

/-- Immediate promoted local colon division for the actual signed endpoint
return, with its two principal coefficients left existential. -/
theorem exists_sixNodeSignedEndpointMovingNormalLocalColonDivision_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    ∃ lowerPrincipal upperPrincipal : ℝ,
      Nonempty (SixNodeSignedEndpointMovingNormalLocalColonDivision
        deltaRho deltaSigma target₀ lowerPrincipal upperPrincipal) := by
  dsimp only
  obtain ⟨data⟩ :=
    nonempty_sixNodeSignedEndpointMovingNormalOuterCollisionData
      (pivot := pivot) hlam hgb hgp hbp horder hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed hcoprime
  refine ⟨data.collisionJets.lower.principal,
    data.collisionJets.upper.principal, ?_⟩
  exact data.localColonDivision (by rfl)
    (sixNodeSignedEndpointJointCoordinateMap_zero_normal
      hlam hdet henergy hdetNext henergyNext hfixed)

end

end ProofProject

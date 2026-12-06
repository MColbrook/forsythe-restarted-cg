module

public import ProofProject.SixNodeCompletionSelfDualFixedForward
public import ProofProject.SixNodeActualReturnFirstJet

@[expose] public section


namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

private theorem hasFDerivAt_positiveWeightAffineMovingNormalDrift_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {g u : E → Fin 2 → ℝ} {rPlus dr : E → ℝ}
    (hg : DifferentiableAt ℝ g x) (hfg : fderiv ℝ g x = 0)
    (hu : DifferentiableAt ℝ u x)
    (hrPlus : DifferentiableAt ℝ rPlus x)
    (hdr : DifferentiableAt ℝ dr x)
    (hg0 : g x = 0) (hu0 : u x = 0) (hdr0 : dr x = 0) :
    HasFDerivAt (fun p ↦
      g p 1 * rPlus p + g p 0 + u p 1 * dr p)
      (0 : E →L[ℝ] ℝ) x := by
  have hgCoord (j : Fin 2) :
      HasFDerivAt (fun p ↦ g p j) (0 : E →L[ℝ] ℝ) x := by
    have hgj : DifferentiableAt ℝ (fun p ↦ g p j) x :=
      (differentiableAt_pi.mp hg) j
    have hgjF : fderiv ℝ (fun p ↦ g p j) x = 0 := by
      rw [fderiv_apply hg j, hfg]
      simp
    rw [← hgjF]
    exact hgj.hasFDerivAt
  have hfirst : HasFDerivAt ((fun p ↦ g p 1) * rPlus)
      (0 : E →L[ℝ] ℝ) x := by
    simpa [hg0] using (hgCoord 1).mul hrPlus.hasFDerivAt
  have hthird : HasFDerivAt ((fun p ↦ u p 1) * dr)
      (0 : E →L[ℝ] ℝ) x := by
    have hu1 : DifferentiableAt ℝ (fun p ↦ u p 1) x :=
      (differentiableAt_pi.mp hu) 1
    simpa [hu0, hdr0] using hu1.hasFDerivAt.mul hdr.hasFDerivAt
  change HasFDerivAt
    ((((fun p ↦ g p 1) * rPlus) + (fun p ↦ g p 0)) +
      ((fun p ↦ u p 1) * dr)) (0 : E →L[ℝ] ℝ) x
  simpa only [zero_add] using (hfirst.add (hgCoord 0)).add hthird

/-- In every smooth mass-one parameterization through a positive fixed
sheet, both returned-minus-current moving-root normals have zero value and
zero complete first derivative.  The coefficient-return first-jet theorem
supplies the only dynamical input; multiplication by the vanishing affine
normal removes the root-motion terms. -/
theorem parameterized_positiveWeight_movingNormal_increment_zeroJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam w : Fin 6 → ℝ} {W : E → Fin 6 → ℝ} {x : E}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hdisc : sixNodeQuadraticDiscriminant
      (sixNodeExplicitRecoveredQuadraticCoefficients lam w) ≠ 0)
    (hW : DifferentiableAt ℝ W x)
    (hWbase : W x = w)
    (hWsum : (fun p ↦ ∑ i : Fin 6, W p i) =ᶠ[nhds x]
      fun _ ↦ (1 : ℝ)) :
    let lowerIncrement : E → ℝ := fun p ↦
      sixNodeActualWeightMovingLowerRootNormalReturn lam (W p) -
        sixNodeCleanFactorCoordinateCurrentLowerNormal
          (sixNodeExplicitFactorCoordinates lam (W p))
    let upperIncrement : E → ℝ := fun p ↦
      sixNodeActualWeightMovingUpperRootNormalReturn lam (W p) -
        sixNodeCleanFactorCoordinateCurrentUpperNormal
          (sixNodeExplicitFactorCoordinates lam (W p))
    (lowerIncrement x = 0 ∧
        HasFDerivAt lowerIncrement (0 : E →L[ℝ] ℝ) x) ∧
      (upperIncrement x = 0 ∧
        HasFDerivAt upperIncrement (0 : E →L[ℝ] ℝ) x) := by
  dsimp only
  let Rw : (Fin 6 → ℝ) → Fin 6 → ℝ := threeStepWeightReturn lam
  let R : E → Fin 6 → ℝ := fun p ↦ Rw (W p)
  let U : E → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (W p)
  let UPlus : E → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (R p)
  let G : E → Fin 2 → ℝ := fun p ↦ UPlus p - U p
  let K : E → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitRecoveredQuadraticCoefficients lam (W p)
  let KPlus : E → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitRecoveredQuadraticCoefficients lam (R p)
  let lower : E → ℝ := fun p ↦ sixNodeLowerRootOfCoefficients (K p)
  let lowerPlus : E → ℝ := fun p ↦
    sixNodeLowerRootOfCoefficients (KPlus p)
  let upper : E → ℝ := fun p ↦ sixNodeUpperRootOfCoefficients (K p)
  let upperPlus : E → ℝ := fun p ↦
    sixNodeUpperRootOfCoefficients (KPlus p)
  let dLower : E → ℝ := fun p ↦ lowerPlus p - lower p
  let dUpper : E → ℝ := fun p ↦ upperPlus p - upper p
  let Gweight : (Fin 6 → ℝ) → Fin 2 → ℝ := fun v ↦
    sixNodeExplicitFactorNormalCoefficients lam (Rw v) -
      sixNodeExplicitFactorNormalCoefficients lam v
  have hreturn : Rw w = w := by
    simpa only [Rw] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet hlam hw hfixed
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have hHnext := sixNode_threeStepWeightEnergy_pos_of_positive hlam hnextPos
  have hRwDiff : DifferentiableAt ℝ Rw w :=
    (contDiffAt_threeStepWeightReturn lam hdet hHpos.ne'
      hdetNext hHnext.ne').differentiableAt (by simp [Rw])
  have hRDiff : DifferentiableAt ℝ R x := by
    have hout : DifferentiableAt ℝ Rw (W x) := by
      rw [hWbase]
      exact hRwDiff
    have hcomp := hout.comp x hW
    simpa only [R, Function.comp_def] using hcomp
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  have hcoords : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates lam) w :=
    contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hlam hw heval
  have hUouter : DifferentiableAt ℝ
      (sixNodeExplicitFactorNormalCoefficients lam) w :=
    hcoords.snd.snd.differentiableAt (by simp)
  have hKouter : DifferentiableAt ℝ
      (sixNodeExplicitRecoveredQuadraticCoefficients lam) w :=
    hcoords.snd.fst.differentiableAt (by simp)
  have hUDiff : DifferentiableAt ℝ U x := by
    have hout : DifferentiableAt ℝ
        (sixNodeExplicitFactorNormalCoefficients lam) (W x) := by
      rw [hWbase]
      exact hUouter
    have hcomp := hout.comp x hW
    simpa only [U, Function.comp_def] using hcomp
  have hUPlusDiff : DifferentiableAt ℝ UPlus x := by
    have hout : DifferentiableAt ℝ
        (sixNodeExplicitFactorNormalCoefficients lam) (R x) := by
      rw [show R x = w by simp [R, hWbase, hreturn]]
      exact hUouter
    exact hout.comp x hRDiff
  have hGDiff : DifferentiableAt ℝ G x := hUPlusDiff.sub hUDiff
  have hKDiff : DifferentiableAt ℝ K x := by
    have hout : DifferentiableAt ℝ
        (sixNodeExplicitRecoveredQuadraticCoefficients lam) (W x) := by
      rw [hWbase]
      exact hKouter
    have hcomp := hout.comp x hW
    simpa only [K, Function.comp_def] using hcomp
  have hKPlusDiff : DifferentiableAt ℝ KPlus x := by
    have hout : DifferentiableAt ℝ
        (sixNodeExplicitRecoveredQuadraticCoefficients lam) (R x) := by
      rw [show R x = w by simp [R, hWbase, hreturn]]
      exact hKouter
    exact hout.comp x hRDiff
  have hKBase : K x =
      sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    simp [K, hWbase]
  have hlowerDiff : DifferentiableAt ℝ lower x := by
    have hout : DifferentiableAt ℝ sixNodeLowerRootOfCoefficients
        (K x) := by
      rw [hKBase]
      exact (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).differentiableAt
        (by simp)
    exact hout.comp x hKDiff
  have hlowerPlusDiff : DifferentiableAt ℝ lowerPlus x := by
    have hKPlusBase : KPlus x =
        sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
      simp [KPlus, R, hWbase, hreturn]
    have hout : DifferentiableAt ℝ sixNodeLowerRootOfCoefficients
        (KPlus x) := by
      rw [hKPlusBase]
      exact (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).differentiableAt
        (by simp)
    exact hout.comp x hKPlusDiff
  have hupperDiff : DifferentiableAt ℝ upper x := by
    have hout : DifferentiableAt ℝ sixNodeUpperRootOfCoefficients
        (K x) := by
      rw [hKBase]
      exact (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).differentiableAt
        (by simp)
    exact hout.comp x hKDiff
  have hupperPlusDiff : DifferentiableAt ℝ upperPlus x := by
    have hKPlusBase : KPlus x =
        sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
      simp [KPlus, R, hWbase, hreturn]
    have hout : DifferentiableAt ℝ sixNodeUpperRootOfCoefficients
        (KPlus x) := by
      rw [hKPlusBase]
      exact (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).differentiableAt
        (by simp)
    exact hout.comp x hKPlusDiff
  have hdLowerDiff : DifferentiableAt ℝ dLower x :=
    hlowerPlusDiff.sub hlowerDiff
  have hdUpperDiff : DifferentiableAt ℝ dUpper x :=
    hupperPlusDiff.sub hupperDiff
  have hGweightDiff : DifferentiableAt ℝ Gweight w := by
    have hUreturn : DifferentiableAt ℝ
        ((sixNodeExplicitFactorNormalCoefficients lam) ∘ Rw) w := by
      have hout : DifferentiableAt ℝ
          (sixNodeExplicitFactorNormalCoefficients lam) (Rw w) := by
        rw [hreturn]
        exact hUouter
      exact hout.comp w hRwDiff
    exact hUreturn.sub hUouter
  have hGDeriv : fderiv ℝ G x = 0 := by
    apply ContinuousLinearMap.ext
    intro dx
    let z := (fderiv ℝ W x) dx
    have hcoordDiff (i : Fin 6) : DifferentiableAt ℝ
        (fun p ↦ W p i) x := by
      change DifferentiableAt ℝ ((fun v : Fin 6 → ℝ ↦ v i) ∘ W) x
      exact (differentiableAt_apply i _).comp x hW
    have hsumDerivative :
        fderiv ℝ (fun p ↦ ∑ i : Fin 6, W p i) x = 0 := by
      rw [hWsum.fderiv_eq]
      simp
    have hsumMaps :
        (∑ i : Fin 6, fderiv ℝ (fun p ↦ W p i) x) = 0 := by
      rw [← fderiv_fun_sum (u := (Finset.univ : Finset (Fin 6)))
        (fun i _ ↦ hcoordDiff i)]
      simpa only [Finset.sum_apply] using hsumDerivative
    have hzsum : ∑ i : Fin 6, z i = 0 := by
      calc
        ∑ i : Fin 6, z i =
            ∑ i : Fin 6, (fderiv ℝ (fun p ↦ W p i) x) dx := by
          apply Finset.sum_congr rfl
          intro i _
          have happ := congrArg (fun L ↦ L dx) (fderiv_apply hW i)
          simpa only [z, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply] using happ.symm
        _ = (∑ i : Fin 6,
            fderiv ℝ (fun p ↦ W p i) x) dx := by simp
        _ = 0 := by rw [hsumMaps]; simp
    have hGweightDiffAt : DifferentiableAt ℝ Gweight (W x) := by
      rw [hWbase]
      exact hGweightDiff
    have hchain := congrArg (fun L ↦ L dx)
      (fderiv_comp x hGweightDiffAt hW)
    change (fderiv ℝ G x) dx = 0
    have hGfun : G = Gweight ∘ W := by rfl
    rw [hGfun, hchain, hWbase]
    simpa [Gweight, Rw, z] using
      sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero
        (z := z) hlam hw hsum hzsum hfixed
  have hnormal :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed).2.2
  have hUzero : U x = 0 := by
    funext j
    simp [U, hWbase, sixNodeExplicitFactorNormalCoefficients, hnormal]
  have hGzero : G x = 0 := by
    simp [G, UPlus, U, R, hWbase, hreturn]
  have hdLowerZero : dLower x = 0 := by
    simp [dLower, lowerPlus, lower, KPlus, K, R, hWbase, hreturn]
  have hdUpperZero : dUpper x = 0 := by
    simp [dUpper, upperPlus, upper, KPlus, K, R, hWbase, hreturn]
  have hlowerHas := hasFDerivAt_positiveWeightAffineMovingNormalDrift_zero
    hGDiff hGDeriv hUDiff hlowerPlusDiff hdLowerDiff
      hGzero hUzero hdLowerZero
  have hupperHas := hasFDerivAt_positiveWeightAffineMovingNormalDrift_zero
    hGDiff hGDeriv hUDiff hupperPlusDiff hdUpperDiff
      hGzero hUzero hdUpperZero
  let lowerIncrement : E → ℝ := fun p ↦
    sixNodeActualWeightMovingLowerRootNormalReturn lam (W p) -
      sixNodeCleanFactorCoordinateCurrentLowerNormal
        (sixNodeExplicitFactorCoordinates lam (W p))
  let upperIncrement : E → ℝ := fun p ↦
    sixNodeActualWeightMovingUpperRootNormalReturn lam (W p) -
      sixNodeCleanFactorCoordinateCurrentUpperNormal
        (sixNodeExplicitFactorCoordinates lam (W p))
  have hlowerEq : lowerIncrement = fun p ↦
      G p 1 * lowerPlus p + G p 0 + U p 1 * dLower p := by
    funext p
    simp only [lowerIncrement, sixNodeActualWeightMovingLowerRootNormalReturn,
      sixNodeCleanFactorCoordinateCurrentLowerNormal,
      sixNodeAffineCoefficientEval_apply, sixNodeExplicitFactorCoordinates]
    dsimp only [R, Rw, U, UPlus, G, K, KPlus, lower, lowerPlus, dLower]
    simp only [Pi.sub_apply]
    ring
  have hupperEq : upperIncrement = fun p ↦
      G p 1 * upperPlus p + G p 0 + U p 1 * dUpper p := by
    funext p
    simp only [upperIncrement, sixNodeActualWeightMovingUpperRootNormalReturn,
      sixNodeCleanFactorCoordinateCurrentUpperNormal,
      sixNodeAffineCoefficientEval_apply, sixNodeExplicitFactorCoordinates]
    dsimp only [R, Rw, U, UPlus, G, K, KPlus, upper, upperPlus, dUpper]
    simp only [Pi.sub_apply]
    ring
  have hlowerValue : lowerIncrement x = 0 := by
    rw [hlowerEq]
    simp [hGzero, hUzero]
  have hupperValue : upperIncrement x = 0 := by
    rw [hupperEq]
    simp [hGzero, hUzero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [lowerIncrement] using hlowerValue
  · change HasFDerivAt lowerIncrement (0 : E →L[ℝ] ℝ) x
    rw [hlowerEq]
    exact hlowerHas
  · simpa only [upperIncrement] using hupperValue
  · change HasFDerivAt upperIncrement (0 : E →L[ℝ] ℝ) x
    rw [hupperEq]
    exact hupperHas

end

end ProofProject

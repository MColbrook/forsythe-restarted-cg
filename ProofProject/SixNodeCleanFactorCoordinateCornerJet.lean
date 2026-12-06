module

public import ProofProject.SixNodeMovingRootFixedMultiplierBarrier
public import ProofProject.SmoothPairSubmersionSquareDivision

@[expose] public section


/-!
# Clean full-factor-coordinate corner jets

At a positive coprime fixed sheet we work in one fixed canonical
`(H,K,U)` chart. This avoids choosing a family of moving inverse-function
charts. The two evaluations of the affine normal `U` are the intrinsic
normal pair, while the actual returned normals are read from the two-block return of the reconstructed weight.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- Current lower moving normal in full factor coordinates. -/
def sixNodeCleanFactorCoordinateCurrentLowerNormal
    (x : SixNodeFactorCoordinateSpace) : ℝ :=
  x.2.2 1 * sixNodeLowerRootOfCoefficients x.2.1 + x.2.2 0

/-- Current upper moving normal in full factor coordinates. -/
def sixNodeCleanFactorCoordinateCurrentUpperNormal
    (x : SixNodeFactorCoordinateSpace) : ℝ :=
  x.2.2 1 * sixNodeUpperRootOfCoefficients x.2.1 + x.2.2 0

/-- Returned lower moving normal in a fixed clean factor chart. -/
def sixNodeCleanFactorCoordinateReturnedLowerNormal
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (x : SixNodeFactorCoordinateSpace) : ℝ :=
  let returned :=
    sixNodeActualFactorCoordinateReturn hlam hw hsum hfixed hcoprime x
  returned.2.2 1 * sixNodeLowerRootOfCoefficients returned.2.1 +
    returned.2.2 0

/-- Returned upper moving normal in a fixed clean factor chart. -/
def sixNodeCleanFactorCoordinateReturnedUpperNormal
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (x : SixNodeFactorCoordinateSpace) : ℝ :=
  let returned :=
    sixNodeActualFactorCoordinateReturn hlam hw hsum hfixed hcoprime x
  returned.2.2 1 * sixNodeUpperRootOfCoefficients returned.2.1 +
    returned.2.2 0

private theorem hasFDerivAt_cleanAffineMovingNormalDrift_zero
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

/-- Both returned-minus-current moving normals have zero value and zero
complete first derivative on the nearby two-normal corner of one fixed
clean factor chart. -/
theorem eventually_sixNodeCleanFactorCoordinateMovingNormalIncrement_cornerJets
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    let a := sixNodeExplicitFactorCoordinates lam w
    let lowerCurrent := sixNodeCleanFactorCoordinateCurrentLowerNormal
    let upperCurrent := sixNodeCleanFactorCoordinateCurrentUpperNormal
    let lowerIncrement : SixNodeFactorCoordinateSpace → ℝ := fun x ↦
      sixNodeCleanFactorCoordinateReturnedLowerNormal
          hlam hw hsum hfixed hcoprime x - lowerCurrent x
    let upperIncrement : SixNodeFactorCoordinateSpace → ℝ := fun x ↦
      sixNodeCleanFactorCoordinateReturnedUpperNormal
          hlam hw hsum hfixed hcoprime x - upperCurrent x
    ∀ᶠ x in nhds a,
      lowerCurrent x = 0 → upperCurrent x = 0 →
        (lowerIncrement x = 0 ∧
            HasFDerivAt lowerIncrement
              (0 : SixNodeFactorCoordinateSpace →L[ℝ] ℝ) x) ∧
          (upperIncrement x = 0 ∧
            HasFDerivAt upperIncrement
              (0 : SixNodeFactorCoordinateSpace →L[ℝ] ℝ) x) := by
  dsimp only
  let a := sixNodeExplicitFactorCoordinates lam w
  let W := sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime
  let returned :=
    sixNodeActualFactorCoordinateReturn hlam hw hsum hfixed hcoprime
  let G := sixNodeActualFactorNormalIncrement
    hlam hw hsum hfixed hcoprime
  let lower := fun x : SixNodeFactorCoordinateSpace ↦
    sixNodeLowerRootOfCoefficients x.2.1
  let upper := fun x : SixNodeFactorCoordinateSpace ↦
    sixNodeUpperRootOfCoefficients x.2.1
  let lowerPlus := fun x : SixNodeFactorCoordinateSpace ↦
    sixNodeLowerRootOfCoefficients (returned x).2.1
  let upperPlus := fun x : SixNodeFactorCoordinateSpace ↦
    sixNodeUpperRootOfCoefficients (returned x).2.1
  let Uc := fun x : SixNodeFactorCoordinateSpace ↦ x.2.2
  let dLower := fun x : SixNodeFactorCoordinateSpace ↦
    lowerPlus x - lower x
  let dUpper := fun x : SixNodeFactorCoordinateSpace ↦
    upperPlus x - upper x
  let lowerCurrent := sixNodeCleanFactorCoordinateCurrentLowerNormal
  let upperCurrent := sixNodeCleanFactorCoordinateCurrentUpperNormal
  let lowerIncrement : SixNodeFactorCoordinateSpace → ℝ := fun x ↦
    sixNodeCleanFactorCoordinateReturnedLowerNormal
          hlam hw hsum hfixed hcoprime x - lowerCurrent x
  let upperIncrement : SixNodeFactorCoordinateSpace → ℝ := fun x ↦
    sixNodeCleanFactorCoordinateReturnedUpperNormal
          hlam hw hsum hfixed hcoprime x - upperCurrent x
  have ha0 : a.2.1 0 = rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have ha1 : a.2.1 1 = -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hK]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant a.2.1 ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant a.2.1 = (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, ha0, ha1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower a := by
    exact (contDiffAt_sixNodeLowerRootOfCoefficients hdisc).comp a
      contDiffAt_id.snd.fst
  have hupperSmooth : ContDiffAt ℝ ⊤ upper a := by
    exact (contDiffAt_sixNodeUpperRootOfCoefficients hdisc).comp a
      contDiffAt_id.snd.fst
  have hlowerA : lower a = rho := by
    exact sixNodeLowerRootOfCoefficients_eq ha0 ha1 hrs
  have hupperA : upper a = sigma := by
    exact sixNodeUpperRootOfCoefficients_eq ha0 ha1 hrs
  have hrootOrder : ∀ᶠ x in nhds a, lower x < upper x := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper a - lower a := by
      rw [hupperA, hlowerA]
      exact sub_pos.mpr hrs
    filter_upwards [hcont (eventually_gt_nhds hpos)] with x hx
    exact sub_pos.mp hx
  have hW := contDiffAt_sixNodeActualCoordinateWeight
    hlam hw hsum hfixed hcoprime
  have hreturned := contDiffAt_sixNodeActualFactorCoordinateReturn
    hlam hw hsum hfixed hcoprime
  have hG := contDiffAt_sixNodeActualFactorNormalIncrement
    hlam hw hsum hfixed hcoprime
  have hlowerPlusSmooth : ContDiffAt ℝ ⊤ lowerPlus a := by
    have hout : ContDiffAt ℝ ⊤ sixNodeLowerRootOfCoefficients
        (returned a).2.1 := by
      rw [show returned a = a by
        simpa [returned, a] using
          sixNodeActualFactorCoordinateReturn_base
            hlam hw hsum hfixed hcoprime]
      exact contDiffAt_sixNodeLowerRootOfCoefficients hdisc
    exact hout.comp a hreturned.snd.fst
  have hupperPlusSmooth : ContDiffAt ℝ ⊤ upperPlus a := by
    have hout : ContDiffAt ℝ ⊤ sixNodeUpperRootOfCoefficients
        (returned a).2.1 := by
      rw [show returned a = a by
        simpa [returned, a] using
          sixNodeActualFactorCoordinateReturn_base
            hlam hw hsum hfixed hcoprime]
      exact contDiffAt_sixNodeUpperRootOfCoefficients hdisc
    exact hout.comp a hreturned.snd.fst
  have hright := eventually_sixNodeExplicitFactorCoordinates_actualCoordinateWeight
    hlam hw hsum hfixed hcoprime
  have hbaseData := eventually_sixNodeActualCoordinateFixedBase_fixedSheet
    hlam hw hsum hfixed hcoprime
  have hGactual : G =ᶠ[nhds a] fun x ↦
      sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam (W x)) -
        sixNodeExplicitFactorNormalCoefficients lam (W x) := by
    have hraw := eventually_sixNodeActualFactorNormalIncrement_eq_actual
      hlam hw hsum hfixed hcoprime
    filter_upwards [hraw] with x hx
    exact hx
  have hGactualLocal : ∀ᶠ x in nhds a,
      G =ᶠ[nhds x] fun q ↦
        sixNodeExplicitFactorNormalCoefficients lam
            (threeStepWeightReturn lam (W q)) -
          sixNodeExplicitFactorNormalCoefficients lam (W q) :=
    hGactual.eventually_nhds
  have hWAround : ∀ᶠ x in nhds a, ContDiffAt ℝ ⊤ W x :=
    hW.eventually (by simp)
  have hGAround : ∀ᶠ x in nhds a, ContDiffAt ℝ ⊤ G x :=
    hG.eventually (by simp)
  have hlowerAround : ∀ᶠ x in nhds a, ContDiffAt ℝ ⊤ lower x :=
    hlowerSmooth.eventually (by simp)
  have hupperAround : ∀ᶠ x in nhds a, ContDiffAt ℝ ⊤ upper x :=
    hupperSmooth.eventually (by simp)
  have hlowerPlusAround : ∀ᶠ x in nhds a,
      ContDiffAt ℝ ⊤ lowerPlus x :=
    hlowerPlusSmooth.eventually (by simp)
  have hupperPlusAround : ∀ᶠ x in nhds a,
      ContDiffAt ℝ ⊤ upperPlus x :=
    hupperPlusSmooth.eventually (by simp)
  filter_upwards [hrootOrder, hright, hbaseData, hGactualLocal,
      hWAround, hGAround, hlowerAround, hupperAround,
      hlowerPlusAround, hupperPlusAround] with
      x horder hrightX hbaseX hGerm hWx hGx hlx hux hlpx hupx
  intro hlowerZero hupperZero
  have hUone : x.2.2 1 = 0 := by
    dsimp only [lowerCurrent, upperCurrent,
      sixNodeCleanFactorCoordinateCurrentLowerNormal,
      sixNodeCleanFactorCoordinateCurrentUpperNormal] at hlowerZero hupperZero
    nlinarith
  have hUzero : x.2.2 0 = 0 := by
    dsimp only [lowerCurrent,
      sixNodeCleanFactorCoordinateCurrentLowerNormal] at hlowerZero
    rw [hUone, zero_mul, zero_add] at hlowerZero
    exact hlowerZero
  have hUcZero : Uc x = 0 := by
    funext j
    fin_cases j
    · exact hUzero
    · exact hUone
  have hfixedBaseX : sixNodeFactorCoordinateFixedBase x = x := by
    change (x.1, x.2.1, 0) = x
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · simpa only [Uc] using hUcZero.symm
  have hbasePos : ∀ i, 0 < W x i := by
    simpa only [hfixedBaseX, W] using hbaseX.1
  have hbaseSum : ∑ i : Fin 6, W x i = 1 := by
    simpa only [hfixedBaseX, W] using hbaseX.2.1
  have hbaseFixed : sixNodeCanonicalCubic lam (W x) *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam (W x)) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam (W x)) := by
    simpa only [hfixedBaseX, W] using hbaseX.2.2
  have hreturnWeight : threeStepWeightReturn lam (W x) = W x :=
    sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet
      hlam hbasePos hbaseFixed
  have hreturnedX : returned x = x := by
    dsimp only [returned, sixNodeActualFactorCoordinateReturn]
    rw [hreturnWeight]
    exact hrightX
  have hGZero : G x = 0 := by
    dsimp only [G, sixNodeActualFactorNormalIncrement]
    change (returned x).2.2 - x.2.2 = 0
    rw [hreturnedX]
    exact sub_self _
  have hGDeriv : fderiv ℝ G x = 0 := by
    let R := threeStepWeightReturn lam
    let UC := sixNodeExplicitFactorNormalCoefficients lam
    let weightG : (Fin 6 → ℝ) → (Fin 2 → ℝ) := fun v ↦
      UC (R v) - UC v
    have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive
      hlam hbasePos
    have hnextPos : ∀ i, 0 < threeStepWeightMap lam (W x) i :=
      sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
        hlam hbasePos hbaseFixed
    have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hbasePos
    have hdetNext :=
      sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
    have hHnext := sixNode_threeStepWeightEnergy_pos_of_positive
      hlam hnextPos
    have hRdiff : DifferentiableAt ℝ R (W x) :=
      (contDiffAt_threeStepWeightReturn lam hdet hHpos.ne'
        hdetNext hHnext.ne').differentiableAt (by simp [R])
    have hUCdiff : DifferentiableAt ℝ UC (W x) := by
      rw [differentiableAt_pi]
      intro j
      exact (contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
        hlam hbasePos
          (sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
            hlam hbasePos hbaseFixed) j).differentiableAt (by simp [UC])
    have hUCreturnDiff : DifferentiableAt ℝ (UC ∘ R) (W x) := by
      have hout : DifferentiableAt ℝ UC (R (W x)) := by
        rw [show R (W x) = W x by simpa [R] using hreturnWeight]
        exact hUCdiff
      exact hout.comp (W x) hRdiff
    have hweightGDiff : DifferentiableAt ℝ weightG (W x) :=
      hUCreturnDiff.sub hUCdiff
    have hcompDiff : DifferentiableAt ℝ (weightG ∘ W) x :=
      hweightGDiff.comp x (hWx.differentiableAt (by simp))
    rw [hGerm.fderiv_eq]
    apply ContinuousLinearMap.ext
    intro dx
    let z := (fderiv ℝ W x) dx
    have hzsum : ∑ i : Fin 6, z i = 0 := by
      have hcoordDiff (i : Fin 6) : DifferentiableAt ℝ
          (fun q ↦ W q i) x :=
        by
          change DifferentiableAt ℝ ((fun v : Fin 6 → ℝ ↦ v i) ∘ W) x
          exact (differentiableAt_apply i _).comp x
            (hWx.differentiableAt (by simp))
      have hsumDerivative :
          fderiv ℝ (fun q ↦ ∑ i : Fin 6, W q i) x = 0 := by
        have heq : (fun q ↦ ∑ i : Fin 6, W q i) =
            (fun _ : SixNodeFactorCoordinateSpace ↦ (1 : ℝ)) := by
          funext q
          exact sum_sixNodeActualCoordinateWeight
            hlam hw hsum hfixed hcoprime q
        rw [heq]
        simp
      have hsumMaps :
          (∑ i : Fin 6, fderiv ℝ (fun q ↦ W q i) x) = 0 := by
        rw [← fderiv_fun_sum (u := (Finset.univ : Finset (Fin 6)))
          (fun i _ ↦ hcoordDiff i)]
        simpa only [Finset.sum_apply] using hsumDerivative
      calc
        ∑ i : Fin 6, z i =
            ∑ i : Fin 6, (fderiv ℝ (fun q ↦ W q i) x) dx := by
          apply Finset.sum_congr rfl
          intro i _
          have happ := congrArg (fun L ↦ L dx)
            (fderiv_apply (hWx.differentiableAt (by simp)) i)
          have happ' : ((fderiv ℝ W x) dx) i =
              (fderiv ℝ (fun q ↦ W q i) x) dx := by
            simpa only [ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.proj_apply] using happ.symm
          simpa only [z] using happ'
        _ = (∑ i : Fin 6, fderiv ℝ (fun q ↦ W q i) x) dx := by
          simp
        _ = 0 := by rw [hsumMaps]; simp
    have hchain := congrArg (fun L ↦ L dx)
      (fderiv_comp x hweightGDiff
        (hWx.differentiableAt (by simp)))
    change (fderiv ℝ (weightG ∘ W) x) dx = 0
    rw [hchain]
    simpa [weightG, R, UC, z] using
      sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero
        (z := z) hlam hbasePos hbaseSum hzsum hbaseFixed
  have hLowerPlusDiff : DifferentiableAt ℝ lowerPlus x :=
    hlpx.differentiableAt (by simp)
  have hUpperPlusDiff : DifferentiableAt ℝ upperPlus x :=
    hupx.differentiableAt (by simp)
  have hLowerDiff : DifferentiableAt ℝ lower x :=
    hlx.differentiableAt (by simp)
  have hUpperDiff : DifferentiableAt ℝ upper x :=
    hux.differentiableAt (by simp)
  have hGDiff : DifferentiableAt ℝ G x :=
    hGx.differentiableAt (by simp)
  have hUcDiff : DifferentiableAt ℝ Uc x := by
    dsimp only [Uc]
    fun_prop
  have hdLowerDiff : DifferentiableAt ℝ dLower x :=
    hLowerPlusDiff.sub hLowerDiff
  have hdUpperDiff : DifferentiableAt ℝ dUpper x :=
    hUpperPlusDiff.sub hUpperDiff
  have hdLowerZero : dLower x = 0 := by
    simp [dLower, lowerPlus, lower, hreturnedX]
  have hdUpperZero : dUpper x = 0 := by
    simp [dUpper, upperPlus, upper, hreturnedX]
  have hlowerHas : HasFDerivAt lowerIncrement
      (0 : SixNodeFactorCoordinateSpace →L[ℝ] ℝ) x := by
    have haux := hasFDerivAt_cleanAffineMovingNormalDrift_zero
      hGDiff hGDeriv hUcDiff hLowerPlusDiff hdLowerDiff
        hGZero hUcZero hdLowerZero
    have heq : lowerIncrement = fun q ↦
        G q 1 * lowerPlus q + G q 0 + Uc q 1 * dLower q := by
      funext q
      dsimp only [lowerIncrement, lowerCurrent,
        sixNodeCleanFactorCoordinateReturnedLowerNormal,
        sixNodeCleanFactorCoordinateCurrentLowerNormal,
        G, Uc, lowerPlus, lower, dLower,
        sixNodeActualFactorNormalIncrement, returned]
      simp only [Pi.sub_apply]
      ring
    rw [heq]
    exact haux
  have hupperHas : HasFDerivAt upperIncrement
      (0 : SixNodeFactorCoordinateSpace →L[ℝ] ℝ) x := by
    have haux := hasFDerivAt_cleanAffineMovingNormalDrift_zero
      hGDiff hGDeriv hUcDiff hUpperPlusDiff hdUpperDiff
        hGZero hUcZero hdUpperZero
    have heq : upperIncrement = fun q ↦
        G q 1 * upperPlus q + G q 0 + Uc q 1 * dUpper q := by
      funext q
      dsimp only [upperIncrement, upperCurrent,
        sixNodeCleanFactorCoordinateReturnedUpperNormal,
        sixNodeCleanFactorCoordinateCurrentUpperNormal,
        G, Uc, upperPlus, upper, dUpper,
        sixNodeActualFactorNormalIncrement, returned]
      simp only [Pi.sub_apply]
      ring
    rw [heq]
    exact haux
  have hlowerValue : lowerIncrement x = 0 := by
    change
      (returned x).2.2 1 * sixNodeLowerRootOfCoefficients (returned x).2.1 +
          (returned x).2.2 0 -
        (x.2.2 1 * sixNodeLowerRootOfCoefficients x.2.1 + x.2.2 0) = 0
    rw [hreturnedX]
    ring
  have hupperValue : upperIncrement x = 0 := by
    change
      (returned x).2.2 1 * sixNodeUpperRootOfCoefficients (returned x).2.1 +
          (returned x).2.2 0 -
        (x.2.2 1 * sixNodeUpperRootOfCoefficients x.2.1 + x.2.2 0) = 0
    rw [hreturnedX]
    ring
  exact ⟨⟨hlowerValue, hlowerHas⟩, ⟨hupperValue, hupperHas⟩⟩

end

end ProofProject

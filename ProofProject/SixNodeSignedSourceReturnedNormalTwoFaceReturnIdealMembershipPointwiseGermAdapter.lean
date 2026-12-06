module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnIdealMembershipCorrectionPointwiseJet

@[expose] public section


/-!
# The actual correction as an analytic germ

The coefficientwise local-ring correction was defined algebraically using
`Polynomial.modByMonic` over the analytic-germ ring. The pointwise correction
uses the actual recovered quadratic and affine normal. This file proves that
the two constructions give the same germ. The only neighborhood restriction
is regularity of the explicit recovered coordinates; no rank or collision
assumption enters this comparison.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def realAnalyticFunctionAtSubringIdealMembership (x : E) :
    Subring (E → ℝ) where
  carrier := {f | AnalyticAt ℝ f x}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := fun hf hg ↦ hf.add hg
  mul_mem' := fun hf hg ↦ hf.mul hg
  neg_mem' := fun hf ↦ hf.neg

private def realAnalyticFunctionAtToGermRingHomIdealMembership (x : E) :
    realAnalyticFunctionAtSubringIdealMembership x →+* RealAnalyticGermAt x where
  toFun f := analyticGermOfFun x f f.property
  map_one' := by apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; rfl
  map_zero' := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl

private theorem analyticFunctionPolynomialRemainder_to_germ
    (x : E) (D : Polynomial ℝ)
    (k0 k1 u0 u1 : E → ℝ)
    (hk0 : AnalyticAt ℝ k0 x) (hk1 : AnalyticAt ℝ k1 x)
    (hu0 : AnalyticAt ℝ u0 x) (hu1 : AnalyticAt ℝ u1 x)
    (j : ℕ) :
    let A := realAnalyticFunctionAtSubringIdealMembership x
    let cA : ℝ →+* A :=
      (Pi.constRingHom E ℝ).codRestrict A (fun _ ↦ analyticAt_const)
    let KA : Polynomial A :=
      monicQuadraticOfFreeCoefficientsGerm ⟨k0, hk0⟩ ⟨k1, hk1⟩
    let UA : Polynomial A :=
      affineOfFreeCoefficientsGerm ⟨u0, hu0⟩ ⟨u1, hu1⟩
    let RA : Polynomial A := (D.map cA * UA) %ₘ KA
    realAnalyticFunctionAtToGermRingHomIdealMembership x (RA.coeff j) =
      (((D.map (realAnalyticGermConstRingHomTwoFaceReturn x)) *
          affineOfFreeCoefficientsGerm
            (analyticGermOfFun x u0 hu0) (analyticGermOfFun x u1 hu1)) %ₘ
        monicQuadraticOfFreeCoefficientsGerm
          (analyticGermOfFun x k0 hk0) (analyticGermOfFun x k1 hk1)).coeff j := by
  dsimp only
  rw [← Polynomial.coeff_map]
  rw [Polynomial.map_modByMonic
    (realAnalyticFunctionAtToGermRingHomIdealMembership x)
      (monic_monicQuadraticOfFreeCoefficientsGerm
        (⟨k0, hk0⟩ : realAnalyticFunctionAtSubringIdealMembership x) ⟨k1, hk1⟩)]
  simp only [Polynomial.map_mul, Polynomial.map_map, affineOfFreeCoefficientsGerm,
    monicQuadraticOfFreeCoefficientsGerm, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  rfl

private theorem analyticFunctionPolynomialRemainder_coeff_apply
    (x : E) (D : Polynomial ℝ)
    (k0 k1 u0 u1 : E → ℝ)
    (hk0 : AnalyticAt ℝ k0 x) (hk1 : AnalyticAt ℝ k1 x)
    (hu0 : AnalyticAt ℝ u0 x) (hu1 : AnalyticAt ℝ u1 x)
    (j : ℕ) (p : E) :
    let A := realAnalyticFunctionAtSubringIdealMembership x
    let cA : ℝ →+* A :=
      (Pi.constRingHom E ℝ).codRestrict A (fun _ ↦ analyticAt_const)
    let KA : Polynomial A :=
      monicQuadraticOfFreeCoefficientsGerm ⟨k0, hk0⟩ ⟨k1, hk1⟩
    let UA : Polynomial A :=
      affineOfFreeCoefficientsGerm ⟨u0, hu0⟩ ⟨u1, hu1⟩
    let RA : Polynomial A := (D.map cA * UA) %ₘ KA
    (RA.coeff j : E → ℝ) p =
      ((D * affineOfFreeCoefficientsGerm (u0 p) (u1 p)) %ₘ
        monicQuadraticOfFreeCoefficientsGerm (k0 p) (k1 p)).coeff j := by
  dsimp only
  let A := realAnalyticFunctionAtSubringIdealMembership x
  let ev : A →+* ℝ :=
    (Pi.evalRingHom (fun _ : E ↦ ℝ) p).comp A.subtype
  let cA : ℝ →+* A :=
    (Pi.constRingHom E ℝ).codRestrict A (fun _ ↦ analyticAt_const)
  let KA : Polynomial A :=
    monicQuadraticOfFreeCoefficientsGerm ⟨k0, hk0⟩ ⟨k1, hk1⟩
  let UA : Polynomial A :=
    affineOfFreeCoefficientsGerm ⟨u0, hu0⟩ ⟨u1, hu1⟩
  have h := Polynomial.map_modByMonic
    (p := D.map cA * UA) (q := KA) ev
    (monic_monicQuadraticOfFreeCoefficientsGerm
      (⟨k0, hk0⟩ : A) ⟨k1, hk1⟩)
  have hj := congrArg (fun q : Polynomial ℝ ↦ q.coeff j) h
  have hcomp : ev.comp cA = RingHom.id ℝ := by
    ext c
    rfl
  have hD : (D.map cA).map ev = D := by
    rw [Polynomial.map_map, hcomp, Polynomial.map_id]
  rw [Polynomial.map_mul, hD] at hj
  simpa [A, ev, cA, KA, UA, affineOfFreeCoefficientsGerm,
    monicQuadraticOfFreeCoefficientsGerm] using hj

/-- The analytic germ of the actual pointwise coefficient of
`rem_K (D U)` is exactly the algebraic remainder germ. -/
theorem
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficientGerm_eq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) (j : Fin 2) :
    let hA : AnalyticAt ℝ
        (fun p ↦ sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot p j) 0 :=
      analyticAt_pi_iff.mp
        (sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients_analytic_zero_hasFDerivAt
          (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
            hdetNext henergyNext hfixed horder).1 j
    analyticGermOfFun 0
        (fun p ↦ sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot p j) hA =
      (sixNodeSignedEndpointLowerRawFactorRemainderGerm
        (pivot := pivot) hlam hdet henergy hdetNext).coeff (j : ℕ) := by
  dsimp only
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let pack : Raw → Chart := sixNodeSignedEndpointLowerRawColonPack
  let weight : Raw → (Fin 6 → ℝ) := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let k0 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      lam base gamma beta pivot 0
  let k1 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      lam base gamma beta pivot 1
  let u0 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 0
  let u1 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 1
  have hk0 : AnalyticAt ℝ k0 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy 0
  have hk1 : AnalyticAt ℝ k1 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
      (pivot := pivot) hlam hdet henergy 1
  have hu0 : AnalyticAt ℝ u0 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext 0
  have hu1 : AnalyticAt ℝ u1 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext 1
  let A := realAnalyticFunctionAtSubringIdealMembership (0 : Raw)
  let cA : ℝ →+* A :=
    (Pi.constRingHom Raw ℝ).codRestrict A (fun _ ↦ analyticAt_const)
  let KA : Polynomial A :=
    monicQuadraticOfFreeCoefficientsGerm ⟨k0, hk0⟩ ⟨k1, hk1⟩
  let UA : Polynomial A :=
    affineOfFreeCoefficientsGerm ⟨u0, hu0⟩ ⟨u1, hu1⟩
  let RA : Polynomial A :=
    ((sixNodeNodalPolynomial lam).map cA * UA) %ₘ KA
  have hRAgerm := analyticFunctionPolynomialRemainder_to_germ
    (x := (0 : Raw)) (sixNodeNodalPolynomial lam)
      k0 k1 u0 u1 hk0 hk1 hu0 hu1 (j : ℕ)
  have hRAgerm' :
      realAnalyticFunctionAtToGermRingHomIdealMembership 0 (RA.coeff (j : ℕ)) =
        (sixNodeSignedEndpointLowerRawFactorRemainderGerm
          (pivot := pivot) hlam hdet henergy hdetNext).coeff (j : ℕ) := by
    simpa [RA, KA, UA, cA, A, k0, k1, u0, u1,
      sixNodeSignedEndpointLowerRawFactorRemainderGerm,
      sixNodeSignedEndpointLowerRawCurrentQuadraticPolynomialGerm,
      sixNodeSignedEndpointLowerRawFactorNormalPolynomialGerm,
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficientGerm,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm] using hRAgerm
  rw [← hRAgerm']
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  have hpack : ContDiffAt ℝ ⊤ pack 0 := by
    change ContDiffAt ℝ ⊤
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2))) 0
    fun_prop
  have hpack0 : pack 0 = (0 : Chart) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> rfl
  have hpackT : Tendsto pack (nhds 0) (nhds (0 : Chart)) := by
    rw [← hpack0]
    exact hpack.continuousAt.tendsto
  have hregularChart :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext
  filter_upwards [hpackT.eventually hregularChart] with p hp
  let K := sixNodeExplicitRecoveredQuadratic lam (weight p)
  let U := sixNodeExplicitFactorNormal lam (weight p)
  have hKmono : K.IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hp.1 hp.2.1
  have hUdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hK : K = monicQuadraticOfFreeCoefficientsGerm (k0 p) (k1 p) := by
    apply Polynomial.funext
    intro t
    rw [monicQuadratic_eval_eq_coefficients hKmono]
    simp [monicQuadraticOfFreeCoefficientsGerm, k0, k1, K, weight, pack,
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients]
    ring
  have hU : U = affineOfFreeCoefficientsGerm (u0 p) (u1 p) := by
    apply Polynomial.funext
    intro t
    rw [affinePolynomial_eval_eq_coefficients hUdegree]
    simp [affineOfFreeCoefficientsGerm, u0, u1, U, weight, pack,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficient]
  have hpoint := analyticFunctionPolynomialRemainder_coeff_apply
    (x := (0 : Raw)) (sixNodeNodalPolynomial lam)
      k0 k1 u0 u1 hk0 hk1 hu0 hu1 (j : ℕ) p
  calc
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot p j =
        ((sixNodeNodalPolynomial lam * U) %ₘ K).coeff (j : ℕ) := by
      rfl
    _ = ((sixNodeNodalPolynomial lam *
          affineOfFreeCoefficientsGerm (u0 p) (u1 p)) %ₘ
        monicQuadraticOfFreeCoefficientsGerm (k0 p) (k1 p)).coeff
          (j : ℕ) := by rw [hK, hU]
    _ = (RA.coeff (j : ℕ) : Raw → ℝ) p := by
      simpa [RA, KA, UA, cA, A] using hpoint.symm

/-- The analytic germ of the actual affine-normal coefficient increment is
the coefficient-increment germ used by the adapters. -/
theorem
    analyticGermOf_lowerRawFactorNormalCoefficientIncrement_eq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (j : Fin 2) :
    let hA : AnalyticAt ℝ
        (fun p ↦
          sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot j p -
            sixNodeSignedEndpointLowerRawFactorNormalCoefficient
              lam base gamma beta pivot j p) 0 :=
      (analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j).sub
        (analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
          (pivot := pivot) hlam hdet henergy hdetNext j)
    analyticGermOfFun 0
        (fun p ↦
          sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot j p -
            sixNodeSignedEndpointLowerRawFactorNormalCoefficient
              lam base gamma beta pivot j p) hA =
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hdet henergy hdetNext henergyNext hfixed j := by
  dsimp only
  apply Subtype.ext
  rfl

/-- The analytic germ of the actual corrected quadratic coefficient
increment is exactly the sum `K⁺-K + (2/H₀) rem_K(DU)` appearing in the
cleared hypothesis, with the current energy coordinate `H₀`. -/
theorem
    analyticGermOf_lowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement_eq
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) (j : Fin 2) :
    let hA : AnalyticAt ℝ
        (fun p ↦
          sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
            lam base gamma beta pivot p j) 0 :=
      analyticAt_pi_iff.mp
        (analyticAt_sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
            hdetNext henergyNext hfixed horder) j
    analyticGermOfFun 0
        (fun p ↦
          sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
            lam base gamma beta pivot p j) hA =
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j +
        sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
          (pivot := pivot) hlam hdet henergy hdetNext j := by
  dsimp only
  have hrem :=
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficientGerm_eq
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder j
  unfold sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
  rw [← hrem]
  apply Subtype.ext
  rfl

end

end ProofProject

module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnClearedQuadraticPointwiseJet
public import ProofProject.SixNodeSignedEndpointMovingNormalDeletedFace

@[expose] public section


/-!
# The pointwise first jet of the correction

The correction `rem_K (D U)` is interpolated at the two labelled roots of
the current recovered quadratic. At the two-face corner those roots are the
two omitted spectral nodes, so both the nodal factor and the affine normal
vanish at each root. The interpolation coefficients consequently have zero
complete first derivative, without any coprimality assumption on the two
limiting cubics.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 5000000

private theorem hasFDerivAt_mul_zero_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hf0 : f x = 0) (hg0 : g x = 0) :
    HasFDerivAt (f * g) (0 : E →L[ℝ] ℝ) x := by
  have hprod := hf.mul hg
  rw [hf0, hg0] at hprod
  simpa using hprod

private theorem hasFDerivAt_mul_left_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f (0 : E →L[ℝ] ℝ) x)
    (hg : HasFDerivAt g g' x) (hf0 : f x = 0) :
    HasFDerivAt (f * g) (0 : E →L[ℝ] ℝ) x := by
  have hprod := hf.mul hg
  rw [hf0] at hprod
  simpa using hprod

private theorem hasFDerivAt_div_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E}
    (hf : HasFDerivAt f (0 : E →L[ℝ] ℝ) x)
    (hg : DifferentiableAt ℝ g x) (hf0 : f x = 0) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun p ↦ f p / g p) (0 : E →L[ℝ] ℝ) x := by
  have hinv : DifferentiableAt ℝ (fun p ↦ (g p)⁻¹) x := by
    fun_prop
  have hprod := hf.mul hinv.hasFDerivAt
  rw [hf0] at hprod
  have hzero :
      (0 : ℝ) • fderiv ℝ (fun p ↦ (g p)⁻¹) x +
          (g x)⁻¹ • (0 : E →L[ℝ] ℝ) =
        (0 : E →L[ℝ] ℝ) := by
    simp
  rw [hzero] at hprod
  apply hprod.congr_of_eventuallyEq
  filter_upwards [] with p
  simp [div_eq_mul_inv]

private theorem analyticAt_polynomial_eval_idealMembership
    (p : Polynomial ℝ) (x : ℝ) :
    AnalyticAt ℝ (fun y ↦ p.eval y) x :=
  AnalyticOnNhd.eval_polynomial p x (Set.mem_univ x)

/-- The actual pointwise coefficient pair underlying
`rem_K (D U)`, before the current-energy scalar `2/H₀` is applied. -/
def sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) :
    Fin 2 → ℝ :=
  let w := sixNodeSignedEndpointWeight base gamma beta pivot
    (sixNodeSignedEndpointLowerRawColonPack p)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let U := sixNodeExplicitFactorNormal lam w
  fun j ↦ (sixNodeFactorRemainder K (sixNodeNodalPolynomial lam * U)).coeff
    (j : ℕ)

/-- The factor-remainder coefficient pair has exact zero value and
zero complete first derivative at the raw lower corner. The proof is valid
on every factor-collision stratum. -/
theorem sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients_analytic_zero_hasFDerivAt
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
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
        (sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot) 0 ∧
      sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot 0 = 0 ∧
        HasFDerivAt
        (sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot)
        (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →L[ℝ]
          (Fin 2 → ℝ)) 0 := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let pack : Raw → Chart := sixNodeSignedEndpointLowerRawColonPack
  let weight : Raw → (Fin 6 → ℝ) := fun p ↦
    sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let K : Raw → Polynomial ℝ := fun p ↦
    sixNodeExplicitRecoveredQuadratic lam (weight p)
  let U : Raw → Polynomial ℝ := fun p ↦
    sixNodeExplicitFactorNormal lam (weight p)
  let rho : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentRoot
      lam base gamma beta pivot false
  let sigma : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawCurrentRoot
      lam base gamma beta pivot true
  let u0 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 0
  let u1 : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 1
  let Drho : Raw → ℝ := fun p ↦
    (sixNodeNodalPolynomial lam).eval (rho p)
  let Dsigma : Raw → ℝ := fun p ↦
    (sixNodeNodalPolynomial lam).eval (sigma p)
  let Urho : Raw → ℝ := fun p ↦ u1 p * rho p + u0 p
  let Usigma : Raw → ℝ := fun p ↦ u1 p * sigma p + u0 p
  let nrho : Raw → ℝ := Drho * Urho
  let nsigma : Raw → ℝ := Dsigma * Usigma
  let gapRho : Raw → ℝ := rho - sigma
  let gapSigma : Raw → ℝ := sigma - rho
  let a : Raw → ℝ := fun p ↦ nrho p / gapRho p
  let b : Raw → ℝ := fun p ↦ nsigma p / gapSigma p
  let r0 : Raw → ℝ := -(a * sigma) + -(b * rho)
  let r1 : Raw → ℝ := a + b
  let interp : Raw → (Fin 2 → ℝ) := fun p ↦ ![r0 p, r1 p]
  let remainder : Raw → (Fin 2 → ℝ) :=
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
      lam base gamma beta pivot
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
  have hrhoA : AnalyticAt ℝ rho 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta false
  have hsigmaA : AnalyticAt ℝ sigma 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawCurrentRoot
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta true
  have hu0A : AnalyticAt ℝ u0 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext 0
  have hu1A : AnalyticAt ℝ u1 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext 1
  have hDrhoA : AnalyticAt ℝ Drho 0 := by
    dsimp only [Drho]
    exact (analyticAt_polynomial_eval_idealMembership
      (sixNodeNodalPolynomial lam) (rho 0)).comp hrhoA
  have hDsigmaA : AnalyticAt ℝ Dsigma 0 := by
    dsimp only [Dsigma]
    exact (analyticAt_polynomial_eval_idealMembership
      (sixNodeNodalPolynomial lam) (sigma 0)).comp hsigmaA
  have hUrhoA : AnalyticAt ℝ Urho 0 := by
    exact (hu1A.mul hrhoA).add hu0A
  have hUsigmaA : AnalyticAt ℝ Usigma 0 := by
    exact (hu1A.mul hsigmaA).add hu0A
  have hrho0 : rho 0 = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack (0 : Raw)) = lam gamma
    have hcolon0 : sixNodeSignedEndpointLowerRawColonPack (0 : Raw) =
        sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> rfl
    rw [hcolon0]
    exact sixNodeSignedEndpointCurrentLowerRoot_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hsigma0 : sigma 0 = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack (0 : Raw)) = lam beta
    have hcolon0 : sixNodeSignedEndpointLowerRawColonPack (0 : Raw) =
        sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> rfl
    rw [hcolon0]
    exact sixNodeSignedEndpointCurrentUpperRoot_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta horder
  have hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hUbase : sixNodeExplicitFactorNormal lam base = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      hfixed hKbase
  have hweight0 : weight 0 = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot (pack 0) = base
    rw [hpack0]
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = base
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hu00 : u0 0 = 0 := by
    change (sixNodeExplicitFactorNormal lam (weight 0)).coeff 0 = 0
    rw [hweight0, hUbase]
    simp
  have hu10 : u1 0 = 0 := by
    change (sixNodeExplicitFactorNormal lam (weight 0)).coeff 1 = 0
    rw [hweight0, hUbase]
    simp
  have hDrho0 : Drho 0 = 0 := by
    rw [show Drho 0 = (sixNodeNodalPolynomial lam).eval (lam gamma) by
      simp only [Drho, hrho0]]
    exact sixNodeNodalPolynomial_eval_node lam gamma
  have hDsigma0 : Dsigma 0 = 0 := by
    rw [show Dsigma 0 = (sixNodeNodalPolynomial lam).eval (lam beta) by
      simp only [Dsigma, hsigma0]]
    exact sixNodeNodalPolynomial_eval_node lam beta
  have hUrho0 : Urho 0 = 0 := by
    simp [Urho, hu00, hu10]
  have hUsigma0 : Usigma 0 = 0 := by
    simp [Usigma, hu00, hu10]
  have hnrho : HasFDerivAt nrho (0 : Raw →L[ℝ] ℝ) 0 := by
    dsimp only [nrho]
    exact hasFDerivAt_mul_zero_zero hDrhoA.differentiableAt.hasFDerivAt
      hUrhoA.differentiableAt.hasFDerivAt hDrho0 hUrho0
  have hnsigma : HasFDerivAt nsigma (0 : Raw →L[ℝ] ℝ) 0 := by
    dsimp only [nsigma]
    exact hasFDerivAt_mul_zero_zero hDsigmaA.differentiableAt.hasFDerivAt
      hUsigmaA.differentiableAt.hasFDerivAt hDsigma0 hUsigma0
  have hnrhoA : AnalyticAt ℝ nrho 0 := hDrhoA.mul hUrhoA
  have hnsigmaA : AnalyticAt ℝ nsigma 0 := hDsigmaA.mul hUsigmaA
  have hnrho0 : nrho 0 = 0 := by simp [nrho, hDrho0]
  have hnsigma0 : nsigma 0 = 0 := by simp [nsigma, hDsigma0]
  have hgapRhoA : AnalyticAt ℝ gapRho 0 := hrhoA.sub hsigmaA
  have hgapSigmaA : AnalyticAt ℝ gapSigma 0 := hsigmaA.sub hrhoA
  have hgapRho0 : gapRho 0 ≠ 0 := by
    rw [show gapRho 0 = lam gamma - lam beta by
      simp only [gapRho, Pi.sub_apply, hrho0, hsigma0]]
    exact sub_ne_zero.mpr horder.ne
  have hgapSigma0 : gapSigma 0 ≠ 0 := by
    rw [show gapSigma 0 = lam beta - lam gamma by
      simp only [gapSigma, Pi.sub_apply, hsigma0, hrho0]]
    exact sub_ne_zero.mpr horder.ne'
  have ha : HasFDerivAt a (0 : Raw →L[ℝ] ℝ) 0 := by
    dsimp only [a]
    exact hasFDerivAt_div_zero hnrho hgapRhoA.differentiableAt
      hnrho0 hgapRho0
  have hb : HasFDerivAt b (0 : Raw →L[ℝ] ℝ) 0 := by
    dsimp only [b]
    exact hasFDerivAt_div_zero hnsigma hgapSigmaA.differentiableAt
      hnsigma0 hgapSigma0
  have haA : AnalyticAt ℝ a 0 := by
    dsimp only [a]
    exact hnrhoA.div hgapRhoA hgapRho0
  have hbA : AnalyticAt ℝ b 0 := by
    dsimp only [b]
    exact hnsigmaA.div hgapSigmaA hgapSigma0
  have ha0 : a 0 = 0 := by simp [a, hnrho0]
  have hb0 : b 0 = 0 := by simp [b, hnsigma0]
  have haSigma : HasFDerivAt (a * sigma)
      (0 : Raw →L[ℝ] ℝ) 0 :=
    hasFDerivAt_mul_left_zero ha hsigmaA.differentiableAt.hasFDerivAt ha0
  have hbRho : HasFDerivAt (b * rho)
      (0 : Raw →L[ℝ] ℝ) 0 :=
    hasFDerivAt_mul_left_zero hb hrhoA.differentiableAt.hasFDerivAt hb0
  have hr0 : HasFDerivAt r0 (0 : Raw →L[ℝ] ℝ) 0 := by
    dsimp only [r0]
    simpa only [neg_zero, zero_add] using haSigma.neg.add hbRho.neg
  have hr1 : HasFDerivAt r1 (0 : Raw →L[ℝ] ℝ) 0 := by
    dsimp only [r1]
    simpa only [zero_add] using ha.add hb
  have hr0A : AnalyticAt ℝ r0 0 := by
    dsimp only [r0]
    exact (haA.mul hsigmaA).neg.add (hbA.mul hrhoA).neg
  have hr1A : AnalyticAt ℝ r1 0 := by
    dsimp only [r1]
    exact haA.add hbA
  have hinterpA : AnalyticAt ℝ interp 0 := by
    apply AnalyticAt.pi
    intro j
    fin_cases j
    · change AnalyticAt ℝ r0 0
      exact hr0A
    · change AnalyticAt ℝ r1 0
      exact hr1A
  have hinterp : HasFDerivAt interp
      (0 : Raw →L[ℝ] (Fin 2 → ℝ)) 0 := by
    rw [hasFDerivAt_pi']
    intro j
    fin_cases j
    · change HasFDerivAt r0 0 0
      exact hr0
    · change HasFDerivAt r1 0 0
      exact hr1
  have hregularChart :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext
  have hdiscChart :=
    eventually_sixNodeSignedEndpoint_discriminants_positive_and_opposite_separated
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta horder
  have hlocal : remainder =ᶠ[nhds 0] interp := by
    filter_upwards [hpackT.eventually hregularChart,
      hpackT.eventually hdiscChart] with p hreg hdisc
    let k := K p
    let u := U p
    have hkMonic : k.IsMonicOfDegree 2 :=
      sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
        hlam hreg.1 hreg.2.1
    have huDegree : u.natDegree ≤ 1 :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2
    have hord : rho p < sigma p := by
      have hsqrt : 0 < Real.sqrt
          (sixNodeQuadraticDiscriminant
            (sixNodeSignedEndpointCurrentQuadraticCoefficients
              lam base gamma beta pivot (pack p))) :=
        Real.sqrt_pos.2 hdisc.1
      rw [← sub_pos]
      simpa [rho, sigma, sixNodeSignedEndpointLowerRawCurrentRoot,
        sixNodeSignedEndpointCurrentUpperRoot,
        sixNodeSignedEndpointCurrentLowerRoot] using hsqrt
    have hkFac : k =
        (Polynomial.X - Polynomial.C (rho p)) *
          (Polynomial.X - Polynomial.C (sigma p)) := by
      change K p = _
      exact monicQuadratic_eq_factored_formula_roots hkMonic hord
    have huRho : u.eval (rho p) = Urho p := by
      simpa [u, U, Urho, u0, u1, weight, pack,
        sixNodeSignedEndpointLowerRawFactorNormalCoefficient] using
        affinePolynomial_eval_eq_coefficients huDegree (rho p)
    have huSigma : u.eval (sigma p) = Usigma p := by
      simpa [u, U, Usigma, u0, u1, weight, pack,
        sixNodeSignedEndpointLowerRawFactorNormalCoefficient] using
        affinePolynomial_eval_eq_coefficients huDegree (sigma p)
    have hrem := sixNodeFactorRemainder_eq_rootNormals
      (D := sixNodeNodalPolynomial lam) (U := u)
        hkMonic hkFac (ne_of_lt hord)
    funext j
    have hj := congrArg (fun q : Polynomial ℝ ↦ q.coeff (j : ℕ)) hrem
    fin_cases j
    · simpa [remainder,
        sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients,
        k, u, K, U, weight, pack, interp, r0, a, b, nrho, nsigma,
        Drho, Dsigma, gapRho, gapSigma, huRho, huSigma] using hj
    · simpa [remainder,
        sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients,
        k, u, K, U, weight, pack, interp, r1, a, b, nrho, nsigma,
        Drho, Dsigma, gapRho, gapSigma, huRho, huSigma] using hj
  have hremainder : HasFDerivAt remainder
      (0 : Raw →L[ℝ] (Fin 2 → ℝ)) 0 :=
    hinterp.congr_of_eventuallyEq hlocal
  have hremainderA : AnalyticAt ℝ remainder 0 :=
    hinterpA.congr hlocal.symm
  have hvalue : remainder 0 = 0 := by
    rw [hlocal.self_of_nhds]
    simp [interp, r0, r1, ha0, hb0]
  exact ⟨hremainderA, hvalue, hremainder⟩

/-- The actual factor-remainder coefficients have zero complete
first jet at the lower raw corner. -/
theorem sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients_zero_hasFDerivAt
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
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot 0 = 0 ∧
      HasFDerivAt
        (sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot)
        (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →L[ℝ]
          (Fin 2 → ℝ)) 0 := by
  have h :=
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients_analytic_zero_hasFDerivAt
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder
  exact ⟨h.2.1, h.2.2⟩

/-- `fderiv` projection of the stronger zero-jet statement. -/
theorem sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients_zero_fderiv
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
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot 0 = 0 ∧
      fderiv ℝ
        (sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot) 0 = 0 := by
  have h :=
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients_zero_hasFDerivAt
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder
  exact ⟨h.1, h.2.fderiv⟩

/-- The corrected quadratic coefficient pair,
`K⁺-K + (2/H₀) rem_K(DU)`, as an actual function on the lower raw
chart. Here `H₀` is the current norm coordinate, not its base value. -/
def sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →
      (Fin 2 → ℝ) :=
  fun p ↦
    (fun j ↦
      sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
            lam base gamma beta pivot j p -
        sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
          lam base gamma beta pivot j p) +
      (2 / sixNodeSignedEndpointLowerRawCurrentEnergy
        lam base gamma beta pivot p) •
        sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
          lam base gamma beta pivot p

/-- Analyticity of the complete corrected quadratic coefficient
pair. This is separated from its zero-jet statement so the actual
pointwise function can be inserted into the analytic-germ ring. -/
theorem
    analyticAt_sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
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
    (horder : lam gamma < lam beta) :
    AnalyticAt ℝ
      (sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot) 0 := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let delta : Raw → (Fin 2 → ℝ) := fun p j ↦
    sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
        lam base gamma beta pivot j p
  let remainder : Raw → (Fin 2 → ℝ) :=
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
      lam base gamma beta pivot
  have hdelta : AnalyticAt ℝ delta 0 := by
    apply AnalyticAt.pi
    intro j
    exact
      (analyticAt_sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j).sub
        (analyticAt_sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
          (pivot := pivot) hlam hdet henergy j)
  have hremainder : AnalyticAt ℝ remainder 0 := by
    exact
      (sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients_analytic_zero_hasFDerivAt
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder).1
  have hscalar : AnalyticAt ℝ
      (fun p : Raw ↦ 2 /
        sixNodeSignedEndpointLowerRawCurrentEnergy
          lam base gamma beta pivot p) 0 :=
    analyticAt_const.div
      (analyticAt_sixNodeSignedEndpointLowerRawCurrentEnergy hdet)
      (by
        simpa only [sixNodeSignedEndpointLowerRawCurrentEnergy_zero] using
          henergy)
  have h := hdelta.add (hscalar.smul hremainder)
  change AnalyticAt ℝ
    (fun p ↦ delta p +
      (2 / sixNodeSignedEndpointLowerRawCurrentEnergy
        lam base gamma beta pivot p) • remainder p) 0
  exact h

/-- The complete actual corrected quadratic pair has zero value and
zero full first derivative. This is the pointwise first-jet statement prior
to the still-singular ordinary-ideal-square promotion. -/
theorem sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement_zero_hasFDerivAt
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot 0 = 0 ∧
      HasFDerivAt
        (sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot)
        (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →L[ℝ]
          (Fin 2 → ℝ)) 0 := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let delta : Raw → (Fin 2 → ℝ) := fun p j ↦
    sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
        lam base gamma beta pivot j p
  let remainder : Raw → (Fin 2 → ℝ) :=
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients
      lam base gamma beta pivot
  let scalar : Raw → ℝ := fun p ↦
    2 / sixNodeSignedEndpointLowerRawCurrentEnergy
      lam base gamma beta pivot p
  let corrected : Raw → (Fin 2 → ℝ) :=
    fun p ↦ delta p + scalar p • remainder p
  have hdeltaJet :=
    sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrement_zero_fderiv
      (pivot := pivot) hlam hgb hgp hbp hbaseGamma hbaseBeta
        hdet henergy hdetNext henergyNext hfixed
  have hdeltaJet' : delta 0 = 0 ∧ fderiv ℝ delta 0 = 0 := by
    simpa only [delta] using hdeltaJet
  have hdeltaDiff : DifferentiableAt ℝ delta 0 := by
    rw [differentiableAt_pi]
    intro j
    exact
      (analyticAt_sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j).sub
        (analyticAt_sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient
          (pivot := pivot) hlam hdet henergy j) |>.differentiableAt
  have hdelta : HasFDerivAt delta
      (0 : Raw →L[ℝ] (Fin 2 → ℝ)) 0 := by
    have h := hdeltaDiff.hasFDerivAt
    rw [hdeltaJet'.2] at h
    exact h
  have hremainder :=
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients_zero_hasFDerivAt
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder
  have hrem0 : remainder 0 = 0 := by
    simpa only [remainder] using hremainder.1
  have hscalarA : AnalyticAt ℝ scalar 0 := by
    exact analyticAt_const.div
      (analyticAt_sixNodeSignedEndpointLowerRawCurrentEnergy hdet)
      (by
        simpa only [sixNodeSignedEndpointLowerRawCurrentEnergy_zero] using
          henergy)
  have hscalar := hscalarA.differentiableAt.hasFDerivAt
  have hscaled : HasFDerivAt
      (fun p ↦ scalar p • remainder p)
      (0 : Raw →L[ℝ] (Fin 2 → ℝ)) 0 := by
    rw [hasFDerivAt_pi']
    intro j
    have hremj : remainder 0 j = 0 := congrFun hrem0 j
    have hremDeriv : HasFDerivAt (fun p ↦ remainder p j)
        (0 : Raw →L[ℝ] ℝ) 0 := by
      simpa using (hasFDerivAt_pi'.1 hremainder.2 j)
    have hprod : HasFDerivAt
        (scalar * fun p ↦ remainder p j) (0 : Raw →L[ℝ] ℝ) 0 := by
      simpa only [hremj, smul_zero, zero_smul, zero_add] using
        hscalar.mul hremDeriv
    apply hprod.congr_of_eventuallyEq
    filter_upwards [] with p
    rfl
  have hcorrected : HasFDerivAt corrected
      (0 : Raw →L[ℝ] (Fin 2 → ℝ)) 0 := by
    have h := hdelta.add hscaled
    rw [zero_add] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [] with p
    rfl
  have hvalue : corrected 0 = 0 := by
    simp [corrected, hdeltaJet'.1, hrem0]
  constructor
  · simpa only [
      sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement,
      corrected, delta, scalar, remainder] using hvalue
  · apply hcorrected.congr_of_eventuallyEq
    filter_upwards [] with p
    rfl

/-- `fderiv` projection of the corrected pointwise zero jet. -/
theorem sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement_zero_fderiv
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
    (horder : lam gamma < lam beta) :
    sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot 0 = 0 ∧
      fderiv ℝ
        (sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot) 0 = 0 := by
  have h :=
    sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement_zero_hasFDerivAt
      (pivot := pivot) hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hfixed horder
  exact ⟨h.1, h.2.fderiv⟩

end

end ProofProject

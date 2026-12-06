module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnIdealMembershipCorrectionPointwiseJet
public import ProofProject.SpectralAnalyticPolynomialFamilies
public import ProofProject.SixNodeWeightRootIncrementShear

@[expose] public section


/-!
# Current-energy coefficient jets

This module gives the differential form of the collision-safe
quadratic shear. The scalar in the cleared coefficient is the reciprocal of
the current energy, rather than a reciprocal frozen at a surrounding chart
base.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 7000000

/-- The pointwise coefficient pair of `rem_K (D U)` on weight space. -/
def sixNodeIdealMembershipWeightFactorRemainderCoefficients
    (lam : Fin 6 → ℝ) (w : Fin 6 → ℝ) : Fin 2 → ℝ :=
  fun j ↦
    (sixNodeFactorRemainder
      (sixNodeExplicitRecoveredQuadratic lam w)
      (sixNodeNodalPolynomial lam * sixNodeExplicitFactorNormal lam w)).coeff
        (j : ℕ)

/-- The current-energy corrected recovered-quadratic coefficient pair on
weight space. -/
def sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement
    (lam : Fin 6 → ℝ) (w : Fin 6 → ℝ) : Fin 2 → ℝ :=
  fun j ↦
    (sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam w)).coeff (j : ℕ) -
      (sixNodeExplicitRecoveredQuadratic lam w).coeff (j : ℕ) +
      (2 / threeStepWeightEnergy lam w) *
        sixNodeIdealMembershipWeightFactorRemainderCoefficients lam w j

private theorem eventually_sixNodeWeight_regular_three_denominators
    {lam w : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    ∀ᶠ v in nhds w,
      (finiteMomentGram 3 lam v).det ≠ 0 ∧
      threeStepWeightEnergy lam v ≠ 0 ∧
      (finiteMomentGram 3 lam (threeStepWeightMap lam v)).det ≠ 0 ∧
      threeStepWeightEnergy lam (threeStepWeightMap lam v) ≠ 0 := by
  let T : (Fin 6 → ℝ) → Fin 6 → ℝ := threeStepWeightMap lam
  have hTSmooth : ContDiffAt ℝ ⊤ T w := by
    simpa only [T] using contDiffAt_threeStepWeightMap lam hdet henergy
  have hd : ∀ᶠ v in nhds w, (finiteMomentGram 3 lam v).det ≠ 0 :=
    (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.eventually_ne
      hdet
  have hH : ∀ᶠ v in nhds w, threeStepWeightEnergy lam v ≠ 0 :=
    (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.eventually_ne
      henergy
  have hdT : ∀ᶠ v in nhds w,
      (finiteMomentGram 3 lam (T v)).det ≠ 0 := by
    exact ((contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.comp
      hTSmooth.continuousAt).eventually_ne hdetNext
  have hHT : ∀ᶠ v in nhds w,
      threeStepWeightEnergy lam (T v) ≠ 0 := by
    exact ((contDiffAt_threeStepWeightEnergy lam hdetNext).continuousAt.comp
      hTSmooth.continuousAt).eventually_ne henergyNext
  filter_upwards [hd, hH, hdT, hHT] with v hdv hHv hdTv hHTv
  exact ⟨hdv, hHv, hdTv, hHTv⟩

/-- Coefficientwise analyticity of the factor normal on the regular locus,
including the identically-zero coefficients above degree one. -/
private theorem spectral_sixNodeExplicitFactorNormal_analyticAt
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    SpectralPolynomialCoeffAnalyticAt
      (sixNodeExplicitFactorNormal lam) w := by
  have hregular := eventually_sixNodeWeight_regular_three_denominators
    hdet henergy hdetNext henergyNext
  intro n
  by_cases hn : n < 2
  · let j : Fin 2 := ⟨n, hn⟩
    simpa only [j] using
      analyticAt_sixNodeExplicitFactorNormal_coeff
        hlam hdet henergy hdetNext j
  · apply analyticAt_const.congr
    filter_upwards [hregular] with v hv
    have hdegree := sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (hdegree.trans_lt (by omega))

/-- Every coefficient of the pointwise monic remainder is analytic at a
regular weight. -/
theorem analyticAt_sixNodeIdealMembershipWeightFactorRemainderCoefficient
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (n : ℕ) :
    AnalyticAt ℝ
      (fun v ↦
        (sixNodeFactorRemainder
          (sixNodeExplicitRecoveredQuadratic lam v)
          (sixNodeNodalPolynomial lam *
            sixNodeExplicitFactorNormal lam v)).coeff n) w := by
  let K : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let U : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitFactorNormal lam
  let N : (Fin 6 → ℝ) → Polynomial ℝ := fun v ↦
    sixNodeNodalPolynomial lam * U v
  have hregular := eventually_sixNodeWeight_regular_three_denominators
    hdet henergy hdetNext henergyNext
  have hK : SpectralPolynomialCoeffAnalyticAt K w := by
    intro j
    exact analyticAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy j
  have hU : SpectralPolynomialCoeffAnalyticAt U w :=
    spectral_sixNodeExplicitFactorNormal_analyticAt
      hlam hdet henergy hdetNext henergyNext
  have hD : SpectralPolynomialCoeffAnalyticAt
      (fun _ : Fin 6 → ℝ ↦ sixNodeNodalPolynomial lam) w := by
    intro j
    exact analyticAt_const
  have hN : SpectralPolynomialCoeffAnalyticAt N w := by
    simpa only [N] using hD.mul hU
  have hNdegree : ∀ᶠ v in nhds w, (N v).natDegree < 8 := by
    filter_upwards [hregular] with v hv
    have hUdegree :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    have hUdegree' : (U v).natDegree ≤ 1 := by
      simpa only [U] using hUdegree
    have hDdegree := (sixNodeNodalPolynomial_isMonicOfDegree lam).natDegree_eq
    calc
      (N v).natDegree ≤
          (sixNodeNodalPolynomial lam).natDegree + (U v).natDegree := by
        exact Polynomial.natDegree_mul_le
      _ ≤ 6 + 1 := by omega
      _ < 8 := by omega
  have hKmonic : ∀ᶠ v in nhds w, (K v).IsMonicOfDegree 2 := by
    filter_upwards [hregular] with v hv
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hv.1 hv.2.1
  have hR := hN.modByMonic hK hNdegree hKmonic
  simpa only [sixNodeFactorRemainder, N, K, U] using hR n

/-- At a zero factor normal, differentiating the moving monic remainder
commutes with first taking the affine-normal directional variation.  The
proof uses evaluation at the two separated roots and is independent of a
cubic-factor resultant. -/
theorem sixNodeIdealMembershipWeightFactorRemainder_directionalVariation
    {lam w z : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hKfac : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma)
    (hUzero : sixNodeExplicitFactorNormal lam w = 0) :
    sixNodeAffinePolynomialDirectionalVariation
        (fun v ↦ sixNodeFactorRemainder
          (sixNodeExplicitRecoveredQuadratic lam v)
          (sixNodeNodalPolynomial lam * sixNodeExplicitFactorNormal lam v))
        w z =
      sixNodeFactorRemainder
        (sixNodeExplicitRecoveredQuadratic lam w)
        (sixNodeNodalPolynomial lam *
          sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z) := by
  let K : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let U : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitFactorNormal lam
  let R : (Fin 6 → ℝ) → Polynomial ℝ := fun v ↦
    sixNodeFactorRemainder (K v) (sixNodeNodalPolynomial lam * U v)
  let line : ℝ → Fin 6 → ℝ := sixNodeAffineWeightLine w z
  let k : (Fin 6 → ℝ) → (Fin 2 → ℝ) :=
    sixNodeExplicitRecoveredQuadraticCoefficients lam
  let lower : (Fin 6 → ℝ) → ℝ :=
    sixNodeLowerRootOfCoefficients ∘ k
  let upper : (Fin 6 → ℝ) → ℝ :=
    sixNodeUpperRootOfCoefficients ∘ k
  have hregularLine := eventually_sixNodeAffineWeightLine_regular_denominators
    (z := z) hdet henergy hdetNext henergyNext
  have hKmonicLine : ∀ᶠ s in nhds 0, (K (line s)).IsMonicOfDegree 2 := by
    filter_upwards [hregularLine] with s hs
    exact sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hs.1 hs.2.1
  have hUaffineLine : ∀ᶠ s in nhds 0, (U (line s)).natDegree ≤ 1 := by
    filter_upwards [hregularLine] with s hs
    simpa only [U, line] using
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hRaffineLine : ∀ᶠ s in nhds 0, (R (line s)).natDegree ≤ 1 := by
    filter_upwards [hKmonicLine] with s hs
    exact sixNodeFactorRemainder_natDegree_le_one hs
  have hKmonic : (K w).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hk0 : k w 0 = rho * sigma := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 0 = _
    rw [hKfac]
    exact sixNode_factoredMonicQuadratic_coeff_zero rho sigma
  have hk1 : k w 1 = -(rho + sigma) := by
    change (sixNodeExplicitRecoveredQuadratic lam w).coeff 1 = _
    rw [hKfac]
    exact sixNode_factoredMonicQuadratic_coeff_one rho sigma
  have hdisc : sixNodeQuadraticDiscriminant (k w) ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant (k w) = (sigma - rho) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, hk0, hk1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hkDiff : DifferentiableAt ℝ k w := by
    rw [differentiableAt_pi]
    intro j
    exact (analyticAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy (j : ℕ)).differentiableAt
  have hlowerDiff : DifferentiableAt ℝ lower w := by
    exact ((contDiffAt_sixNodeLowerRootOfCoefficients hdisc).differentiableAt
      (by simp)).comp w hkDiff
  have hupperDiff : DifferentiableAt ℝ upper w := by
    exact ((contDiffAt_sixNodeUpperRootOfCoefficients hdisc).differentiableAt
      (by simp)).comp w hkDiff
  have hlowerLine : HasDerivAt (fun s ↦ lower (line s))
      ((fderiv ℝ lower w) z) 0 :=
    ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      hlowerDiff
  have hupperLine : HasDerivAt (fun s ↦ upper (line s))
      ((fderiv ℝ upper w) z) 0 :=
    ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      hupperDiff
  have hlower0 : lower w = rho :=
    sixNodeLowerRootOfCoefficients_eq hk0 hk1 hrs
  have hupper0 : upper w = sigma :=
    sixNodeUpperRootOfCoefficients_eq hk0 hk1 hrs
  have hline0 : line 0 = w := by
    simp [line, sixNodeAffineWeightLine]
  have hRzero : R w = 0 := by
    simp [R, U, hUzero, sixNodeFactorRemainder]
  have hRcoeff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (R v).coeff (j : ℕ)) w := by
    exact (analyticAt_sixNodeIdealMembershipWeightFactorRemainderCoefficient
      hlam hdet henergy hdetNext henergyNext (j : ℕ)).differentiableAt
  have hUcoeff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (U v).coeff (j : ℕ)) w := by
    exact (analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j).differentiableAt
  have hRlower :=
    hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
      (F := R) (W := line) (r := fun s ↦ lower (line s))
      (w := w) (z := z) (rho := rho)
      (hasDerivAt_sixNodeAffineWeightLine w z) hline0
      hlowerLine (by simp [hline0, hlower0]) hRzero hRaffineLine hRcoeff
  have hRupper :=
    hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
      (F := R) (W := line) (r := fun s ↦ upper (line s))
      (w := w) (z := z) (rho := sigma)
      (hasDerivAt_sixNodeAffineWeightLine w z) hline0
      hupperLine (by simp [hline0, hupper0]) hRzero hRaffineLine hRcoeff
  have hUlower :=
    hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
      (F := U) (W := line) (r := fun s ↦ lower (line s))
      (w := w) (z := z) (rho := rho)
      (hasDerivAt_sixNodeAffineWeightLine w z) hline0
      hlowerLine (by simp [hline0, hlower0]) hUzero hUaffineLine hUcoeff
  have hUupper :=
    hasDerivAt_affinePolynomialFamily_eval_comp_moving_curve_of_zero
      (F := U) (W := line) (r := fun s ↦ upper (line s))
      (w := w) (z := z) (rho := sigma)
      (hasDerivAt_sixNodeAffineWeightLine w z) hline0
      hupperLine (by simp [hline0, hupper0]) hUzero hUaffineLine hUcoeff
  have hDlower : DifferentiableAt ℝ
      (fun s ↦ (sixNodeNodalPolynomial lam).eval (lower (line s))) 0 := by
    exact (AnalyticOnNhd.eval_polynomial (sixNodeNodalPolynomial lam)
      (lower (line 0)) (Set.mem_univ _)).differentiableAt.comp
        0 hlowerLine.differentiableAt
  have hDupper : DifferentiableAt ℝ
      (fun s ↦ (sixNodeNodalPolynomial lam).eval (upper (line s))) 0 := by
    exact (AnalyticOnNhd.eval_polynomial (sixNodeNodalPolynomial lam)
      (upper (line 0)) (Set.mem_univ _)).differentiableAt.comp
        0 hupperLine.differentiableAt
  have hprodLower : HasDerivAt
      (fun s ↦ (sixNodeNodalPolynomial lam).eval (lower (line s)) *
        (U (line s)).eval (lower (line s)))
      ((sixNodeNodalPolynomial lam).eval rho *
        (sixNodeAffinePolynomialDirectionalVariation U w z).eval rho) 0 := by
    have h := hDlower.hasDerivAt.mul hUlower
    have h' : HasDerivAt
        ((fun s ↦ (sixNodeNodalPolynomial lam).eval (lower (line s))) *
          fun s ↦ (U (line s)).eval (lower (line s)))
        ((sixNodeNodalPolynomial lam).eval rho *
          (sixNodeAffinePolynomialDirectionalVariation U w z).eval rho) 0 := by
      simpa [hline0, hlower0, U, hUzero] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [] with s
    rfl
  have hprodUpper : HasDerivAt
      (fun s ↦ (sixNodeNodalPolynomial lam).eval (upper (line s)) *
        (U (line s)).eval (upper (line s)))
      ((sixNodeNodalPolynomial lam).eval sigma *
        (sixNodeAffinePolynomialDirectionalVariation U w z).eval sigma) 0 := by
    have h := hDupper.hasDerivAt.mul hUupper
    have h' : HasDerivAt
        ((fun s ↦ (sixNodeNodalPolynomial lam).eval (upper (line s))) *
          fun s ↦ (U (line s)).eval (upper (line s)))
        ((sixNodeNodalPolynomial lam).eval sigma *
          (sixNodeAffinePolynomialDirectionalVariation U w z).eval sigma) 0 := by
      simpa [hline0, hupper0, U, hUzero] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [] with s
    rfl
  have hdiscPositiveLine : ∀ᶠ s in nhds 0,
      0 < sixNodeQuadraticDiscriminant (k (line s)) := by
    have hdisc0 : 0 < sixNodeQuadraticDiscriminant (k w) := by
      rw [sixNodeQuadraticDiscriminant, hk0, hk1]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hrs)]
    have hkLine (j : Fin 2) : DifferentiableAt ℝ
        (fun s ↦ k (line s) j) 0 := by
      have hkCoord : DifferentiableAt ℝ (fun v ↦ k v j) w :=
        (analyticAt_sixNodeExplicitRecoveredQuadratic_coeff
          hlam hdet henergy (j : ℕ)).differentiableAt
      simpa only [line] using
        (ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
          hkCoord).differentiableAt
    have hcont : ContinuousAt
        (fun s ↦ sixNodeQuadraticDiscriminant (k (line s))) 0 := by
      unfold sixNodeQuadraticDiscriminant
      exact ((hkLine 1).continuousAt.pow 2).sub
        (continuousAt_const.mul (hkLine 0).continuousAt)
    have hdisc0Line : 0 < sixNodeQuadraticDiscriminant (k (line 0)) := by
      simpa only [hline0] using hdisc0
    exact hcont (eventually_gt_nhds hdisc0Line)
  have hrootLower : ∀ᶠ s in nhds 0,
      (K (line s)).eval (lower (line s)) = 0 := by
    filter_upwards [hKmonicLine, hdiscPositiveLine] with s hKs hds
    rw [monicQuadratic_eval_eq_coefficients hKs]
    exact sixNodeLowerRootOfCoefficients_equation hds.le
  have hrootUpper : ∀ᶠ s in nhds 0,
      (K (line s)).eval (upper (line s)) = 0 := by
    filter_upwards [hKmonicLine, hdiscPositiveLine] with s hKs hds
    rw [monicQuadratic_eval_eq_coefficients hKs]
    exact sixNodeUpperRootOfCoefficients_equation hds.le
  have heqLower :
      (fun s ↦ (R (line s)).eval (lower (line s))) =ᶠ[nhds 0]
        (fun s ↦ (sixNodeNodalPolynomial lam).eval (lower (line s)) *
          (U (line s)).eval (lower (line s))) := by
    filter_upwards [hrootLower] with s hs
    rw [show (R (line s)).eval (lower (line s)) =
        (sixNodeNodalPolynomial lam * U (line s)).eval
          (lower (line s)) by
      exact sixNodeFactorRemainder_eval_of_root hs]
    simp
  have heqUpper :
      (fun s ↦ (R (line s)).eval (upper (line s))) =ᶠ[nhds 0]
        (fun s ↦ (sixNodeNodalPolynomial lam).eval (upper (line s)) *
          (U (line s)).eval (upper (line s))) := by
    filter_upwards [hrootUpper] with s hs
    rw [show (R (line s)).eval (upper (line s)) =
        (sixNodeNodalPolynomial lam * U (line s)).eval
          (upper (line s)) by
      exact sixNodeFactorRemainder_eval_of_root hs]
    simp
  have hevalLower :
      (sixNodeAffinePolynomialDirectionalVariation R w z).eval rho =
        (sixNodeNodalPolynomial lam).eval rho *
          (sixNodeAffinePolynomialDirectionalVariation U w z).eval rho :=
    (hRlower.congr_of_eventuallyEq heqLower.symm).unique hprodLower
  have hevalUpper :
      (sixNodeAffinePolynomialDirectionalVariation R w z).eval sigma =
        (sixNodeNodalPolynomial lam).eval sigma *
          (sixNodeAffinePolynomialDirectionalVariation U w z).eval sigma :=
    (hRupper.congr_of_eventuallyEq heqUpper.symm).unique hprodUpper
  let target := sixNodeFactorRemainder (K w)
    (sixNodeNodalPolynomial lam *
      sixNodeAffinePolynomialDirectionalVariation U w z)
  have htargetDegree : target.natDegree ≤ 1 :=
    sixNodeFactorRemainder_natDegree_le_one hKmonic
  have htargetLower : target.eval rho =
      (sixNodeNodalPolynomial lam).eval rho *
        (sixNodeAffinePolynomialDirectionalVariation U w z).eval rho := by
    have hroot : (K w).eval rho = 0 := by
      change (sixNodeExplicitRecoveredQuadratic lam w).eval rho = 0
      rw [hKfac]
      simp
    exact (sixNodeFactorRemainder_eval_of_root hroot).trans (by simp)
  have htargetUpper : target.eval sigma =
      (sixNodeNodalPolynomial lam).eval sigma *
        (sixNodeAffinePolynomialDirectionalVariation U w z).eval sigma := by
    have hroot : (K w).eval sigma = 0 := by
      change (sixNodeExplicitRecoveredQuadratic lam w).eval sigma = 0
      rw [hKfac]
      simp
    exact (sixNodeFactorRemainder_eval_of_root hroot).trans (by simp)
  have hvariationDegree :=
    sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one R w z
  change sixNodeAffinePolynomialDirectionalVariation R w z = target
  rw [affinePolynomial_eq_of_two_evals hvariationDegree hrs.ne,
    affinePolynomial_eq_of_two_evals htargetDegree hrs.ne]
  rw [hevalLower, hevalUpper, htargetLower, htargetUpper]

/-- At every regular separated fixed-sheet weight, the current-energy
corrected quadratic coefficient pair has zero value and zero full
first derivative. -/
theorem sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement_zero_hasFDerivAt
    {lam w : Fin 6 → ℝ} {rho sigma : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w))
    (hKfac : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement lam w = 0 ∧
      HasFDerivAt
        (sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement lam)
        (0 : (Fin 6 → ℝ) →L[ℝ] (Fin 2 → ℝ)) w := by
  let KF : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let KR : (Fin 6 → ℝ) → Polynomial ℝ := fun v ↦
    KF (threeStepWeightReturn lam v)
  let U : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitFactorNormal lam
  let R : (Fin 6 → ℝ) → Polynomial ℝ := fun v ↦
    sixNodeFactorRemainder (KF v) (sixNodeNodalPolynomial lam * U v)
  let scalar : (Fin 6 → ℝ) → ℝ := fun v ↦
    2 / threeStepWeightEnergy lam v
  let corr : (Fin 6 → ℝ) → (Fin 2 → ℝ) := fun v j ↦
    (KR v).coeff (j : ℕ) - (KF v).coeff (j : ℕ) +
      scalar v * (R v).coeff (j : ℕ)
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hUzero : U w = 0 := by
    exact sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      hfixed hKfac
  have hRzero : R w = 0 := by
    simp [R, U, hUzero, sixNodeFactorRemainder]
  have hreturnA : AnalyticAt ℝ (threeStepWeightReturn lam) w :=
    analyticAt_threeStepWeightReturn lam hdet henergy hdetNext henergyNext
  have hKF (j : Fin 2) : AnalyticAt ℝ
      (fun v ↦ (KF v).coeff (j : ℕ)) w :=
    analyticAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet henergy (j : ℕ)
  have hKR (j : Fin 2) : AnalyticAt ℝ
      (fun v ↦ (KR v).coeff (j : ℕ)) w := by
    have hout : AnalyticAt ℝ (fun v ↦ (KF v).coeff (j : ℕ))
        (threeStepWeightReturn lam w) := by
      rw [hreturn]
      exact hKF j
    exact hout.comp hreturnA
  have hR (j : Fin 2) : AnalyticAt ℝ
      (fun v ↦ (R v).coeff (j : ℕ)) w :=
    analyticAt_sixNodeIdealMembershipWeightFactorRemainderCoefficient
      hlam hdet henergy hdetNext henergyNext (j : ℕ)
  have hscalar : AnalyticAt ℝ scalar w := by
    exact analyticAt_const.div
      (analyticAt_threeStepWeightEnergy lam hdet) henergy
  have hcorr : AnalyticAt ℝ corr w := by
    apply AnalyticAt.pi
    intro j
    exact ((hKR j).sub (hKF j)).add (hscalar.mul (hR j))
  have hcorr0 : corr w = 0 := by
    funext j
    simp [corr, KR, KF, scalar, R, hreturn, hRzero]
  have hcorrDeriv : fderiv ℝ corr w = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    funext j
    let line : ℝ → Fin 6 → ℝ := sixNodeAffineWeightLine w z
    have hline0 : line 0 = w := by
      simp [line, sixNodeAffineWeightLine]
    have hKFline : HasDerivAt
        (fun s ↦ (KF (line s)).coeff (j : ℕ))
        ((fderiv ℝ (fun v ↦ (KF v).coeff (j : ℕ)) w) z) 0 :=
      ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        (hKF j).differentiableAt
    have hKRline : HasDerivAt
        (fun s ↦ (KR (line s)).coeff (j : ℕ))
        ((fderiv ℝ (fun v ↦ (KR v).coeff (j : ℕ)) w) z) 0 :=
      ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        (hKR j).differentiableAt
    have hDeltaline := hKRline.sub hKFline
    have hRline : HasDerivAt
        (fun s ↦ (R (line s)).coeff (j : ℕ))
        ((fderiv ℝ (fun v ↦ (R v).coeff (j : ℕ)) w) z) 0 :=
      ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        (hR j).differentiableAt
    have hscalarLine : HasDerivAt (fun s ↦ scalar (line s))
        ((fderiv ℝ scalar w) z) 0 :=
      ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        hscalar.differentiableAt
    have htotal := hDeltaline.add (hscalarLine.mul hRline)
    have hRvariation :=
      sixNodeIdealMembershipWeightFactorRemainder_directionalVariation
        (z := z) hlam hdet henergy hdetNext henergyNext hKfac hrs hUzero
    have hshear := sixNode_quadraticVariation_tangentTwoStep_shear_of_regular
      (z := z) hlam hdet henergy hdetNext henergyNext hfixed
    have hcancel :
        ((fderiv ℝ (fun v ↦ (KR v).coeff (j : ℕ)) w) z -
            (fderiv ℝ (fun v ↦ (KF v).coeff (j : ℕ)) w) z) +
          scalar w *
            (fderiv ℝ (fun v ↦ (R v).coeff (j : ℕ)) w) z = 0 := by
      have hRcoeff :
          (fderiv ℝ (fun v ↦ (R v).coeff (j : ℕ)) w) z =
            (sixNodeFactorRemainder
              (sixNodeExplicitRecoveredQuadratic lam w)
              (sixNodeNodalPolynomial lam *
                sixNodeAffinePolynomialDirectionalVariation
                  (sixNodeExplicitFactorNormal lam) w z)).coeff (j : ℕ) := by
        have hj := congrArg (fun P : Polynomial ℝ ↦ P.coeff (j : ℕ))
          hRvariation
        fin_cases j <;>
          simpa [R, U, KF,
            sixNodeAffinePolynomialDirectionalVariation] using hj
      have hdeltaCoeff :
          (fderiv ℝ (fun v ↦ (KR v).coeff (j : ℕ)) w) z -
              (fderiv ℝ (fun v ↦ (KF v).coeff (j : ℕ)) w) z =
            (-2 / threeStepWeightEnergy lam w) *
              (sixNodeFactorRemainder
                (sixNodeExplicitRecoveredQuadratic lam w)
                (sixNodeNodalPolynomial lam *
                  sixNodeAffinePolynomialDirectionalVariation
                    (sixNodeExplicitFactorNormal lam) w z)).coeff
                      (j : ℕ) := by
        have hj := congrArg (fun P : Polynomial ℝ ↦ P.coeff (j : ℕ))
          hshear
        fin_cases j <;>
          simpa [KR, KF, sixNodeMonicQuadraticDirectionalVariation] using hj
      rw [hRcoeff, hdeltaCoeff]
      dsimp only [scalar]
      ring
    have htotalZero : HasDerivAt
        (fun s ↦
          ((KR (line s)).coeff (j : ℕ) - (KF (line s)).coeff (j : ℕ)) +
            scalar (line s) * (R (line s)).coeff (j : ℕ)) 0 0 := by
      have h' := htotal
      have hderiv :
          ((fderiv ℝ (fun v ↦ (KR v).coeff (j : ℕ)) w) z -
              (fderiv ℝ (fun v ↦ (KF v).coeff (j : ℕ)) w) z) +
            ((fderiv ℝ scalar w) z * (R (line 0)).coeff (j : ℕ) +
              scalar (line 0) *
                (fderiv ℝ (fun v ↦ (R v).coeff (j : ℕ)) w) z) = 0 := by
        rw [hline0, hRzero]
        simpa only [Polynomial.coeff_zero, mul_zero, zero_add] using hcancel
      rw [hderiv] at h'
      apply h'.congr_of_eventuallyEq
      filter_upwards [] with s
      rfl
    have hactual : HasDerivAt (fun s ↦ corr (line s) j)
        ((fderiv ℝ (fun v ↦ corr v j) w) z) 0 :=
      ProofProject.DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        ((differentiableAt_pi.mp hcorr.differentiableAt) j)
    have hzero : (fderiv ℝ (fun v ↦ corr v j) w) z = 0 := by
      apply hactual.unique
      simpa only [corr] using htotalZero
    have happ := congrArg (fun L ↦ L z) (fderiv_apply hcorr.differentiableAt j)
    rw [hzero] at happ
    change ((fderiv ℝ corr w) z) j = 0
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, zero_apply] using happ.symm
  have hFD : HasFDerivAt corr
      (0 : (Fin 6 → ℝ) →L[ℝ] (Fin 2 → ℝ)) w := by
    have h := hcorr.differentiableAt.hasFDerivAt
    rw [hcorrDeriv] at h
    exact h
  constructor
  · change corr w = 0
    exact hcorr0
  · apply hFD.congr_of_eventuallyEq
    filter_upwards [] with v
    rfl

/-- Collision-safe current-energy corrected coefficient jets at every
nearby fixed-sheet point of the signed endpoint chart. -/
theorem
    eventually_sixNodeSignedEndpointIdealMembershipCorrectedQuadraticCoefficientIncrement_cornerJets
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
    let W := sixNodeSignedEndpointWeight base gamma beta pivot
    let G : SixNodeSignedEndpointWeightChartSpace gamma beta →
        (Fin 2 → ℝ) := fun p ↦
      sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement lam (W p)
    ∀ᶠ p in nhds origin,
      sixNodeExplicitFactorNormal lam (W p) = 0 →
        G p = 0 ∧ HasFDerivAt G
          (0 : SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ]
            (Fin 2 → ℝ)) p := by
  dsimp only
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W : Chart → Fin 6 → ℝ :=
    sixNodeSignedEndpointWeight base gamma beta pivot
  let G : Chart → Fin 2 → ℝ := fun p ↦
    sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement lam (W p)
  let lower := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot
  let upper := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot
  have hWDiff : Differentiable ℝ W :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower origin :=
    contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hupperSmooth : ContDiffAt ℝ ⊤ upper origin :=
    contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  obtain ⟨hcoeff0, hcoeff1⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hlower0 : lower origin = lam gamma :=
    sixNodeLowerRootOfCoefficients_eq hcoeff0 hcoeff1 horder
  have hupper0 : upper origin = lam beta :=
    sixNodeUpperRootOfCoefficients_eq hcoeff0 hcoeff1 horder
  have hrootOrder : ∀ᶠ p in nhds origin, lower p < upper p := by
    have hcont := hupperSmooth.continuousAt.sub hlowerSmooth.continuousAt
    have hpos : 0 < upper origin - lower origin := by
      rw [hupper0, hlower0]
      exact sub_pos.mpr horder
    filter_upwards [hcont (eventually_gt_nhds hpos)] with p hp
    exact sub_pos.mp hp
  filter_upwards [hregular, hrootOrder] with p hreg hord
  intro hnormal
  let w := W p
  have hmass : ∑ i : Fin 6, w i = 1 :=
    sum_sixNodeSignedEndpointWeight hsum gamma beta pivot p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hnormal
  have hKmonic : (sixNodeExplicitRecoveredQuadratic lam w).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hreg.1 hreg.2.1
  have hKfac : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C (lower p)) * (X - C (upper p)) := by
    exact monicQuadratic_eq_factored_formula_roots hKmonic hord
  have hweightJet :=
    sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement_zero_hasFDerivAt
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW hKfac hord
  have hcomp := hweightJet.2.comp p (hWDiff p).hasFDerivAt
  have hGFD : HasFDerivAt G
      (0 : Chart →L[ℝ] (Fin 2 → ℝ)) p := by
    simpa only [G, Function.comp_def, ContinuousLinearMap.zero_comp] using hcomp
  exact ⟨by simpa only [G, w] using hweightJet.1, hGFD⟩

end

end ProofProject

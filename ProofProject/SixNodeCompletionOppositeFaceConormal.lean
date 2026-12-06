module

public import ProofProject.SixNodePositiveJacobiChart
public import ProofProject.SixNodeFiveNodeFacePositiveReference

@[expose] public section


/-!
# Opposite-face conormal signs at six-node completion clusters

At a boundary fixed-pair point, deleting the endpoint occupied by the
*other* recovered root leaves the adjacent five-node recovered sheet. The
endpoint-safe five-node conormal law then transfers, through the checked
six-to-five incidence, to the six-node moving-root derivative.

This module gives that reduction directly from
`SixNodeCompletionClusterFixedPairData`; it is the boundary counterpart of
the positive six-node Jacobi-chart calculation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem upperRoot_face_order
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {sigma : ℝ} (hsigma : sigma ∈ Icc (mu 3) (mu 4))
    {alpha : Fin 6} (halpha : mu alpha = sigma) :
    FiveNodeStrictOrder (sixNodeFaceSpectrum alpha mu) ∧
      sixNodeFaceSpectrum alpha mu 2 = mu 2 ∧
      sixNodeFaceSpectrum alpha mu 2 < sigma := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  fin_cases alpha
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have : mu 0 < sigma := h01.trans (h12.trans (h23.trans_le hsigma.1))
    linarith
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have : mu 1 < sigma := h12.trans (h23.trans_le hsigma.1)
    linarith
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (2 : Fin 6) = sigma := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : mu 2 < sigma := h23.trans_le hsigma.1
    linarith
  · simp only [sixNodeFaceSpectrum]
    norm_num [Fin.succAbove]
    exact ⟨⟨h01, h12, h23.trans h34, h45⟩, h23.trans_le hsigma.1⟩
  · simp only [sixNodeFaceSpectrum]
    norm_num [Fin.succAbove]
    exact ⟨⟨h01, h12, h23, h34.trans h45⟩, h23.trans_le hsigma.1⟩
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (5 : Fin 6) = sigma := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : sigma < mu 5 := hsigma.2.trans_lt h45
    linarith

private theorem lowerRoot_face_order
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {rho : ℝ} (hrho : rho ∈ Icc (mu 1) (mu 2))
    {alpha : Fin 6} (halpha : mu alpha = rho) :
    FiveNodeStrictOrder (sixNodeFaceSpectrum alpha mu) ∧
      sixNodeFaceSpectrum alpha mu 2 = mu 3 ∧
      rho < sixNodeFaceSpectrum alpha mu 2 := by
  rcases hord with ⟨h01, h12, h23, h34, h45⟩
  fin_cases alpha
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have : mu 0 < rho := h01.trans_le hrho.1
    linarith
  · simp only [sixNodeFaceSpectrum]
    norm_num [Fin.succAbove]
    exact ⟨⟨h01.trans h12, h23, h34, h45⟩, hrho.2.trans_lt h23⟩
  · simp only [sixNodeFaceSpectrum]
    norm_num [Fin.succAbove]
    exact ⟨⟨h01, h12.trans h23, h34, h45⟩, hrho.2.trans_lt h23⟩
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (3 : Fin 6) = rho := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : rho < mu 3 := hrho.2.trans_lt h23
    linarith
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (4 : Fin 6) = rho := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : rho < mu 4 := hrho.2.trans_lt (h23.trans h34)
    linarith
  · exfalso
    norm_num [Fin.succAbove] at halpha
    have halpha' : mu (5 : Fin 6) = rho := by
      exact (congrArg mu (Fin.ext (by rfl))).trans halpha
    have : rho < mu 5 := hrho.2.trans_lt (h23.trans (h34.trans h45))
    linarith

/-! ## The lower response on an upper-root face -/

/-- If the upper recovered root occupies a spectral endpoint, the adjacent
five-node endpoint conormal has the strict sign needed to orient the six-node lower moving-root response. A second (lower-root) zero coordinate
is allowed. -/
theorem sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_upperFace
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hPmonic : P.IsMonicOfDegree 3)
    (hQmonic : Q.IsMonicOfDegree 3)
    (hQsign : SixNodeFixedSheetCubicSigns mu Q)
    (eta : ι → ℝ) (k : ι)
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -H)
    {alpha : Fin 6} (halpha : mu alpha = d.upperRoot)
    (hside : mu 2 < eta k) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingLowerNormalJoint mu eta)
        ((w, d.lowerRoot), 0)) (sixNodeExternalJointDirection k) := by
  let mu5 := sixNodeFaceSpectrum alpha mu
  let w5 := sixNodeFaceRestriction alpha w
  have hmu : Function.Injective mu := hord.injective
  have hmu5 : Function.Injective mu5 :=
    sixNodeFaceSpectrum_injective hmu alpha
  have hrs : d.lowerRoot < d.upperRoot :=
    d.lowerRoot_mem.2.trans_lt (hord.2.2.1.trans_le d.upperRoot_mem.1)
  obtain ⟨hord5, hmu5two, hdeletedRight⟩ :=
    upperRoot_face_order hord d.upperRoot_mem halpha
  have hzero : w alpha = 0 :=
    (d.zero_iff alpha).2 (Or.inr halpha)
  have hw5 : ∀ i, 0 ≤ w5 i := fun i ↦ d.weight_nonneg _
  have hmass5 : ∑ i, w5 i = 1 := by
    change ∑ i : Fin 5, w (alpha.succAbove i) = 1
    rw [← sum_fin_six_eq_face_of_eq_zero alpha w hzero]
    exact d.weight_sum
  have hCpos : 0 < threeStepWeightEnergy mu w := by
    rw [d.energy_eq]
    exact hHpos
  have hPface : threeStepWeightPolynomial mu5 w5 = P := by
    calc
      threeStepWeightPolynomial mu5 w5 =
          threeStepWeightPolynomial mu w :=
        (threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero
          hzero).symm
      _ = sixNodeCanonicalCubic mu w :=
        threeStepWeightPolynomial_eq_sixNodeCanonicalCubic mu w
      _ = P := d.cubic_eq
  have hrawZero : threeStepUnnormalizedNextWeight mu w alpha = 0 :=
    threeStepUnnormalizedNextWeight_sixNode_deleted hzero
  have hrawRestriction :
      sixNodeFaceRestriction alpha
          (threeStepUnnormalizedNextWeight mu w) =
        threeStepUnnormalizedNextWeight mu5 w5 := by
    funext i
    exact threeStepUnnormalizedNextWeight_sixNode_face hzero i
  have hQface :
      threeStepWeightPolynomial mu5
          (threeStepUnnormalizedNextWeight mu5 w5) = Q := by
    calc
      threeStepWeightPolynomial mu5
          (threeStepUnnormalizedNextWeight mu5 w5) =
          threeStepWeightPolynomial mu
            (threeStepUnnormalizedNextWeight mu w) := by
        rw [← hrawRestriction]
        exact (threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero
          hrawZero).symm
      _ = sixNodeCanonicalCubic mu (threeStepWeightMap mu w) :=
        threeStepWeightPolynomial_unnormalizedNext_eq_normalized_of_regular
          hCpos.ne' d.raw_det_ne d.next_det_ne
      _ = Q := d.next_cubic_eq
  have hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial mu5 w5).eval (mu5 i) *
          (threeStepWeightPolynomial mu5
            (threeStepUnnormalizedNextWeight mu5 w5)).eval (mu5 i) =
        threeStepWeightEnergy mu w := by
    intro i
    rw [hPface, hQface, ← d.cubic_eq, ← d.next_cubic_eq]
    exact sixNode_product_at_nodes_of_fixedSheet d.fixedSheet
      (alpha.succAbove i)
  have hproductPQ : ∀ i : Fin 5,
      P.eval (mu5 i) * Q.eval (mu5 i) =
        threeStepWeightEnergy mu w := by
    intro i
    simpa [hPface, hQface] using hproduct i
  have hrawRecovery : ∀ i : Fin 5,
      w5 i * P.eval (mu5 i) =
        threeStepWeightEnergy mu w * fiveNodeNodalWeight mu5 i *
          (mu5 i - d.lowerRoot) := by
    intro i
    have hsix := sixNode_explicit_recovery_identity_of_regular
      hmu d.det_ne hCpos.ne' (alpha.succAbove i)
    rw [d.cubic_eq, d.recovered_eq] at hsix
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hsix
    rw [fiveNodeNodalWeight_face_eq_gap_mul_sixNodeNodalWeight
      hmu alpha i]
    change w (alpha.succAbove i) * P.eval (mu (alpha.succAbove i)) = _
    calc
      w (alpha.succAbove i) * P.eval (mu (alpha.succAbove i)) =
          threeStepWeightEnergy mu w *
            sixNodeNodalWeight mu (alpha.succAbove i) *
              ((mu (alpha.succAbove i) - d.lowerRoot) *
                (mu (alpha.succAbove i) - d.upperRoot)) := hsix
      _ = threeStepWeightEnergy mu w *
            ((mu (alpha.succAbove i) - mu alpha) *
              sixNodeNodalWeight mu (alpha.succAbove i)) *
                (mu (alpha.succAbove i) - d.lowerRoot) := by
        rw [halpha]
        ring
  have hrec : ∀ i : Fin 5,
      w5 i = fiveNodeNodalWeight mu5 i *
        (mu5 i - d.lowerRoot) * Q.eval (mu5 i) :=
    fiveNode_fixedPair_recovery_of_raw hCpos hrawRecovery hproductPQ
  obtain ⟨theta0, htheta0, w0, hw0, hmass0, hrec0⟩ :=
    sixNode_exists_positive_lowerFaceReference
      hord hQmonic hQsign d.upperRoot_mem halpha
  have hfixedPQ : P * Q = sixNodeNodalPolynomial mu + C H := by
    simpa [d.cubic_eq, d.next_cubic_eq, d.energy_eq] using d.fixedSheet
  have hfactor : P * Q - C (threeStepWeightEnergy mu w) =
      Lagrange.nodal Finset.univ mu5 * (X - C d.upperRoot) := by
    calc
      P * Q - C (threeStepWeightEnergy mu w) =
          sixNodeNodalPolynomial mu := by
        rw [d.energy_eq]
        linear_combination hfixedPQ
      _ = (X - C (mu alpha)) *
          Lagrange.nodal Finset.univ mu5 :=
        sixNodeNodalPolynomial_eq_face_mul alpha mu
      _ = Lagrange.nodal Finset.univ mu5 *
          (X - C d.upperRoot) := by
        rw [halpha]
        ring
  have hPne (i : Fin 5) : P.eval (mu5 i) ≠ 0 := by
    intro hz
    have hp := hproduct i
    rw [hPface, hQface, hz, zero_mul] at hp
    exact hCpos.ne' hp.symm
  have hsumQ : ∑ i : Fin 5,
      fiveNodeNodalWeight mu5 i * Q.eval (mu5 i) = 0 := by
    apply fiveNode_nodalWeight_eval_sum_zero_of_natDegree_le_three hmu5
    rw [hQmonic.natDegree_eq]
  have hterm (i : Fin 5) :
      fiveNodeNodalWeight mu5 i / P.eval (mu5 i) =
        (fiveNodeNodalWeight mu5 i * Q.eval (mu5 i)) /
          threeStepWeightEnergy mu w := by
    apply (div_eq_div_iff (hPne i) hCpos.ne').2
    rw [← hproductPQ i]
    ring
  have hsum : ∑ i : Fin 5,
      fiveNodeNodalWeight mu5 i / P.eval (mu5 i) = 0 := by
    calc
      ∑ i : Fin 5, fiveNodeNodalWeight mu5 i / P.eval (mu5 i) =
          ∑ i : Fin 5,
            (fiveNodeNodalWeight mu5 i * Q.eval (mu5 i)) /
              threeStepWeightEnergy mu w := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
      _ = (∑ i : Fin 5,
          fiveNodeNodalWeight mu5 i * Q.eval (mu5 i)) /
            threeStepWeightEnergy mu w := by
        rw [Finset.sum_div]
      _ = 0 := by rw [hsumQ, zero_div]
  have hdetFace : (finiteMomentGram 3 mu5 w5).det ≠ 0 := by
    rw [← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    exact d.det_ne
  have hdetRawFace :
      (finiteMomentGram 3 mu5
        (threeStepUnnormalizedNextWeight mu5 w5)).det ≠ 0 := by
    rw [← hrawRestriction,
      ← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hrawZero]
    exact d.raw_det_ne
  have hv : fiveNodeExternalReturnedCoreRescaled
      mu5 eta w5 (threeStepWeightEnergy mu w) 0 = w5 :=
    fiveNodeExternalReturnedCoreRescaled_zero_of_product
      hCpos.ne' hproduct
  have hwRegular : FiveNodeExternalReturnedJointRegular
      mu5 eta (threeStepWeightEnergy mu w) (w5, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [finiteMomentGram_fiveNodeExternalAmbientWeight_zero] using
        hdetFace
    · simpa [finiteMomentGram_raw_fiveNodeExternalAmbientWeight_zero] using
        hdetRawFace
    · simpa [hv] using hdetFace
    · intro i
      simpa [hv, hPface] using hPne i
  have hneutralFace :
      P.eval (eta k) * Q.eval (eta k) =
        -threeStepWeightEnergy mu w := by
    simpa [d.energy_eq] using hneutral
  have hfaceJoint :=
    fiveNode_recoveredFixedPair_lower_jointSlope_sign_at_boundary
      hmu5 hord5 eta k (w := w5) (w₀ := w0)
      (theta := d.lowerRoot) (theta₀ := theta0)
      (alpha := d.upperRoot) (C0 := threeStepWeightEnergy mu w)
      (P := P) (Q := Q) hw5 hmass5 hw0 hmass0 hPmonic hQmonic
      hCpos htheta0 hdeletedRight hfactor hrec hrec0
      hneutralFace hsum hwRegular
  have hfaceNeg :
      (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha mu eta w) 0)
          (Pi.single k 1) < 0 := by
    rw [sixNodeExternalReturnedFaceConormal_eq_fiveNode eta hzero]
    rw [← fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_apply_external_eq_fixed
      mu5 eta (threeStepWeightEnergy mu w) w5 0 hwRegular k]
    exact hfaceJoint.2 (by
      change sixNodeFaceSpectrum alpha mu 2 < eta k
      rw [hmu5two]
      exact hside)
  have hQrhoQ : 0 < Q.eval d.lowerRoot :=
    sixNode_fixedSheetCubic_pos_on_lowerRootGap_closed
      hord hHpos hfixedPQ hQsign d.lowerRoot_mem
  have hQrho : 0 <
      (sixNodeCanonicalCubic mu
        (threeStepWeightMap mu w)).eval d.lowerRoot := by
    rw [d.next_cubic_eq]
    exact hQrhoQ
  have hregular : SixNodeExternalReturnedMovingRootRegular
      mu eta ((w, d.lowerRoot), 0) :=
    sixNodeCompletionClusterFixedPair_movingRootRegular
      (lam := eta) (t := d.lowerRoot) eta hord hHpos d
  exact sixNode_lowerMovingResponse_pos_of_faceConormal_neg
    eta k hmu halpha hzero d.next_energy_pos.ne' hproduct d.fixedSheet
      d.recovered_eq hrs hregular hCpos hQrho hfaceNeg

/-! ## The upper response on a lower-root face -/

/-- Reflected opposite-face transfer: a lower-root endpoint supports the
strict positive upper moving-root response, again allowing the
other retained root endpoint to vanish simultaneously. -/
theorem sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_lowerFace
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hPmonic : P.IsMonicOfDegree 3)
    (hQmonic : Q.IsMonicOfDegree 3)
    (hQsign : SixNodeFixedSheetCubicSigns mu Q)
    (eta : ι → ℝ) (k : ι)
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -H)
    {alpha : Fin 6} (halpha : mu alpha = d.lowerRoot)
    (hside : eta k < mu 3) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingUpperNormalJoint mu eta)
        ((w, d.upperRoot), 0)) (sixNodeExternalJointDirection k) := by
  let mu5 := sixNodeFaceSpectrum alpha mu
  let w5 := sixNodeFaceRestriction alpha w
  have hmu : Function.Injective mu := hord.injective
  have hmu5 : Function.Injective mu5 :=
    sixNodeFaceSpectrum_injective hmu alpha
  have hrs : d.lowerRoot < d.upperRoot :=
    d.lowerRoot_mem.2.trans_lt (hord.2.2.1.trans_le d.upperRoot_mem.1)
  obtain ⟨hord5, hmu5two, hdeletedLeft⟩ :=
    lowerRoot_face_order hord d.lowerRoot_mem halpha
  have hzero : w alpha = 0 :=
    (d.zero_iff alpha).2 (Or.inl halpha)
  have hw5 : ∀ i, 0 ≤ w5 i := fun i ↦ d.weight_nonneg _
  have hmass5 : ∑ i, w5 i = 1 := by
    change ∑ i : Fin 5, w (alpha.succAbove i) = 1
    rw [← sum_fin_six_eq_face_of_eq_zero alpha w hzero]
    exact d.weight_sum
  have hCpos : 0 < threeStepWeightEnergy mu w := by
    rw [d.energy_eq]
    exact hHpos
  have hPface : threeStepWeightPolynomial mu5 w5 = P := by
    calc
      threeStepWeightPolynomial mu5 w5 =
          threeStepWeightPolynomial mu w :=
        (threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero
          hzero).symm
      _ = sixNodeCanonicalCubic mu w :=
        threeStepWeightPolynomial_eq_sixNodeCanonicalCubic mu w
      _ = P := d.cubic_eq
  have hrawZero : threeStepUnnormalizedNextWeight mu w alpha = 0 :=
    threeStepUnnormalizedNextWeight_sixNode_deleted hzero
  have hrawRestriction :
      sixNodeFaceRestriction alpha
          (threeStepUnnormalizedNextWeight mu w) =
        threeStepUnnormalizedNextWeight mu5 w5 := by
    funext i
    exact threeStepUnnormalizedNextWeight_sixNode_face hzero i
  have hQface :
      threeStepWeightPolynomial mu5
          (threeStepUnnormalizedNextWeight mu5 w5) = Q := by
    calc
      threeStepWeightPolynomial mu5
          (threeStepUnnormalizedNextWeight mu5 w5) =
          threeStepWeightPolynomial mu
            (threeStepUnnormalizedNextWeight mu w) := by
        rw [← hrawRestriction]
        exact (threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero
          hrawZero).symm
      _ = sixNodeCanonicalCubic mu (threeStepWeightMap mu w) :=
        threeStepWeightPolynomial_unnormalizedNext_eq_normalized_of_regular
          hCpos.ne' d.raw_det_ne d.next_det_ne
      _ = Q := d.next_cubic_eq
  have hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial mu5 w5).eval (mu5 i) *
          (threeStepWeightPolynomial mu5
            (threeStepUnnormalizedNextWeight mu5 w5)).eval (mu5 i) =
        threeStepWeightEnergy mu w := by
    intro i
    rw [hPface, hQface, ← d.cubic_eq, ← d.next_cubic_eq]
    exact sixNode_product_at_nodes_of_fixedSheet d.fixedSheet
      (alpha.succAbove i)
  have hproductPQ : ∀ i : Fin 5,
      P.eval (mu5 i) * Q.eval (mu5 i) =
        threeStepWeightEnergy mu w := by
    intro i
    simpa [hPface, hQface] using hproduct i
  have hrawRecovery : ∀ i : Fin 5,
      w5 i * P.eval (mu5 i) =
        threeStepWeightEnergy mu w * fiveNodeNodalWeight mu5 i *
          (mu5 i - d.upperRoot) := by
    intro i
    have hsix := sixNode_explicit_recovery_identity_of_regular
      hmu d.det_ne hCpos.ne' (alpha.succAbove i)
    rw [d.cubic_eq, d.recovered_eq] at hsix
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hsix
    rw [fiveNodeNodalWeight_face_eq_gap_mul_sixNodeNodalWeight
      hmu alpha i]
    change w (alpha.succAbove i) * P.eval (mu (alpha.succAbove i)) = _
    calc
      w (alpha.succAbove i) * P.eval (mu (alpha.succAbove i)) =
          threeStepWeightEnergy mu w *
            sixNodeNodalWeight mu (alpha.succAbove i) *
              ((mu (alpha.succAbove i) - d.lowerRoot) *
                (mu (alpha.succAbove i) - d.upperRoot)) := hsix
      _ = threeStepWeightEnergy mu w *
            ((mu (alpha.succAbove i) - mu alpha) *
              sixNodeNodalWeight mu (alpha.succAbove i)) *
                (mu (alpha.succAbove i) - d.upperRoot) := by
        rw [halpha]
        ring
  have hrec : ∀ i : Fin 5,
      w5 i = fiveNodeNodalWeight mu5 i *
        (mu5 i - d.upperRoot) * Q.eval (mu5 i) :=
    fiveNode_fixedPair_recovery_of_raw hCpos hrawRecovery hproductPQ
  obtain ⟨theta0, htheta0, w0, hw0, hmass0, hrec0⟩ :=
    sixNode_exists_positive_upperFaceReference
      hord hQmonic hQsign d.lowerRoot_mem halpha
  have hfixedPQ : P * Q = sixNodeNodalPolynomial mu + C H := by
    simpa [d.cubic_eq, d.next_cubic_eq, d.energy_eq] using d.fixedSheet
  have hfactor : P * Q - C (threeStepWeightEnergy mu w) =
      Lagrange.nodal Finset.univ mu5 * (X - C d.lowerRoot) := by
    calc
      P * Q - C (threeStepWeightEnergy mu w) =
          sixNodeNodalPolynomial mu := by
        rw [d.energy_eq]
        linear_combination hfixedPQ
      _ = (X - C (mu alpha)) *
          Lagrange.nodal Finset.univ mu5 :=
        sixNodeNodalPolynomial_eq_face_mul alpha mu
      _ = Lagrange.nodal Finset.univ mu5 *
          (X - C d.lowerRoot) := by
        rw [halpha]
        ring
  have hPne (i : Fin 5) : P.eval (mu5 i) ≠ 0 := by
    intro hz
    have hp := hproduct i
    rw [hPface, hQface, hz, zero_mul] at hp
    exact hCpos.ne' hp.symm
  have hsumQ : ∑ i : Fin 5,
      fiveNodeNodalWeight mu5 i * Q.eval (mu5 i) = 0 := by
    apply fiveNode_nodalWeight_eval_sum_zero_of_natDegree_le_three hmu5
    rw [hQmonic.natDegree_eq]
  have hterm (i : Fin 5) :
      fiveNodeNodalWeight mu5 i / P.eval (mu5 i) =
        (fiveNodeNodalWeight mu5 i * Q.eval (mu5 i)) /
          threeStepWeightEnergy mu w := by
    apply (div_eq_div_iff (hPne i) hCpos.ne').2
    rw [← hproductPQ i]
    ring
  have hsum : ∑ i : Fin 5,
      fiveNodeNodalWeight mu5 i / P.eval (mu5 i) = 0 := by
    calc
      ∑ i : Fin 5, fiveNodeNodalWeight mu5 i / P.eval (mu5 i) =
          ∑ i : Fin 5,
            (fiveNodeNodalWeight mu5 i * Q.eval (mu5 i)) /
              threeStepWeightEnergy mu w := by
        apply Finset.sum_congr rfl
        intro i _
        exact hterm i
      _ = (∑ i : Fin 5,
          fiveNodeNodalWeight mu5 i * Q.eval (mu5 i)) /
            threeStepWeightEnergy mu w := by
        rw [Finset.sum_div]
      _ = 0 := by rw [hsumQ, zero_div]
  have hdetFace : (finiteMomentGram 3 mu5 w5).det ≠ 0 := by
    rw [← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    exact d.det_ne
  have hdetRawFace :
      (finiteMomentGram 3 mu5
        (threeStepUnnormalizedNextWeight mu5 w5)).det ≠ 0 := by
    rw [← hrawRestriction,
      ← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hrawZero]
    exact d.raw_det_ne
  have hv : fiveNodeExternalReturnedCoreRescaled
      mu5 eta w5 (threeStepWeightEnergy mu w) 0 = w5 :=
    fiveNodeExternalReturnedCoreRescaled_zero_of_product
      hCpos.ne' hproduct
  have hwRegular : FiveNodeExternalReturnedJointRegular
      mu5 eta (threeStepWeightEnergy mu w) (w5, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [finiteMomentGram_fiveNodeExternalAmbientWeight_zero] using
        hdetFace
    · simpa [finiteMomentGram_raw_fiveNodeExternalAmbientWeight_zero] using
        hdetRawFace
    · simpa [hv] using hdetFace
    · intro i
      simpa [hv, hPface] using hPne i
  have hneutralFace :
      P.eval (eta k) * Q.eval (eta k) =
        -threeStepWeightEnergy mu w := by
    simpa [d.energy_eq] using hneutral
  have hfaceJoint :=
    fiveNode_recoveredFixedPair_upper_jointSlope_sign_at_boundary
      hmu5 hord5 eta k (w := w5) (w₀ := w0)
      (theta := d.upperRoot) (theta₀ := theta0)
      (alpha := d.lowerRoot) (C0 := threeStepWeightEnergy mu w)
      (P := P) (Q := Q) hw5 hmass5 hw0 hmass0 hPmonic hQmonic
      hCpos htheta0 hdeletedLeft hfactor hrec hrec0
      hneutralFace hsum hwRegular
  have hfacePos : 0 <
      (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha mu eta w) 0)
          (Pi.single k 1) := by
    rw [sixNodeExternalReturnedFaceConormal_eq_fiveNode eta hzero]
    rw [← fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_apply_external_eq_fixed
      mu5 eta (threeStepWeightEnergy mu w) w5 0 hwRegular k]
    exact hfaceJoint.1 (by
      change eta k < sixNodeFaceSpectrum alpha mu 2
      rw [hmu5two]
      exact hside)
  have hQsigmaQ : Q.eval d.upperRoot < 0 :=
    sixNode_fixedSheetCubic_neg_on_upperRootGap_closed
      hord hHpos hfixedPQ hQsign d.upperRoot_mem
  have hQsigma :
      (sixNodeCanonicalCubic mu
        (threeStepWeightMap mu w)).eval d.upperRoot < 0 := by
    rw [d.next_cubic_eq]
    exact hQsigmaQ
  have hregular : SixNodeExternalReturnedMovingRootRegular
      mu eta ((w, d.upperRoot), 0) :=
    sixNodeCompletionClusterFixedPair_movingRootRegular
      (lam := eta) (t := d.upperRoot) eta hord hHpos d
  exact sixNode_upperMovingResponse_pos_of_faceConormal_pos
    eta k hmu halpha hzero d.next_energy_pos.ne' hproduct d.fixedSheet
      d.recovered_eq hrs hregular hCpos hQsigma hfacePos

end

end ProofProject

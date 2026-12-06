module

public import ProofProject.SixNodeCompletionOppositeFaceConormal
public import ProofProject.SixNodeFiveNodeSameFaceTransverseIncidence

@[expose] public section


/-!
# Same-root outer-face responses from the five-node transverse chart

The opposite-face conormal argument handles a six-node boundary point when
the *other* recovered root lies on a spectral node.  The only remaining
case has the selected root on its outer face and the other root strictly
inside its gap.  Deleting the selected zero coordinate then leaves a
positive five-node fixed pair.  Its collision-safe transverse response has
strictly negative external slope, and the signed root-gap incidence turns
that slope into the required positive six-node moving-normal response.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem fixedPair_weight_pos_of_ne_roots
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (i : Fin 6) (hlower : mu i ≠ d.lowerRoot)
    (hupper : mu i ≠ d.upperRoot) :
    0 < w i := by
  apply lt_of_le_of_ne (d.weight_nonneg i)
  intro hzero
  rcases (d.zero_iff i).1 hzero.symm with h | h
  · exact hlower h
  · exact hupper h

/-- The strict lower moving-normal response at the same-root outer
face `rho = mu 1`. Endpoint positions of the upper root are discharged by
the opposite-face theorem; only the interior upper-root
case uses the new transverse incidence. -/
theorem
    sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_lowerOuterFace
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hPmonic : P.IsMonicOfDegree 3)
    (hQmonic : Q.IsMonicOfDegree 3)
    (hQsign : SixNodeFixedSheetCubicSigns mu Q)
    (eta : ι → ℝ) (k : ι)
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -H)
    (hlower : d.lowerRoot = mu 1)
    (hside : mu 2 < eta k) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingLowerNormalJoint mu eta)
        ((w, d.lowerRoot), 0)) (sixNodeExternalJointDirection k) := by
  by_cases hupper3 : d.upperRoot = mu 3
  · exact
      sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_upperFace
        hord hHpos d hPmonic hQmonic hQsign eta k hneutral
          (alpha := 3) hupper3.symm hside
  by_cases hupper4 : d.upperRoot = mu 4
  · exact
      sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_upperFace
        hord hHpos d hPmonic hQmonic hQsign eta k hneutral
          (alpha := 4) hupper4.symm hside
  let alpha : Fin 6 := 1
  let mu5 := sixNodeFaceSpectrum alpha mu
  let w5 := sixNodeFaceRestriction alpha w
  have hmu : Function.Injective mu := hord.injective
  have hmu5 : Function.Injective mu5 :=
    sixNodeFaceSpectrum_injective hmu alpha
  have hupperIoo : d.upperRoot ∈ Ioo (mu 3) (mu 4) :=
    ⟨lt_of_le_of_ne d.upperRoot_mem.1 (Ne.symm hupper3),
      lt_of_le_of_ne d.upperRoot_mem.2 hupper4⟩
  have hrs : d.lowerRoot < d.upperRoot := by
    rw [hlower]
    exact (hord.2.1.trans hord.2.2.1).trans hupperIoo.1
  have halpha : mu alpha = d.lowerRoot := by
    simpa [alpha] using hlower.symm
  have hzero : w alpha = 0 :=
    (d.zero_iff alpha).2 (Or.inl halpha)
  have hw5pos : ∀ i : Fin 5, 0 < w5 i := by
    intro i
    apply fixedPair_weight_pos_of_ne_roots d
    · intro hi
      have hi' : mu (alpha.succAbove i) = mu 1 := by
        rw [hi, hlower]
      have hind : alpha.succAbove i = (1 : Fin 6) := hmu hi'
      exact Fin.succAbove_ne alpha i hind
    · intro hi
      rcases hord with ⟨h01, h12, h23, h34, h45⟩
      fin_cases i
      · change mu 0 = d.upperRoot at hi
        exact (ne_of_lt
          (((h01.trans h12).trans h23).trans hupperIoo.1)) hi
      · change mu 2 = d.upperRoot at hi
        exact (ne_of_lt (h23.trans hupperIoo.1)) hi
      · change mu 3 = d.upperRoot at hi
        exact hupperIoo.1.ne hi
      · change mu 4 = d.upperRoot at hi
        exact hupperIoo.2.ne' hi
      · change mu 5 = d.upperRoot at hi
        exact (hupperIoo.2.trans h45).ne' hi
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
  have hneutralFace : P.eval (eta k) * Q.eval (eta k) =
      -threeStepWeightEnergy mu w := by
    simpa [d.energy_eq] using hneutral
  have hlowerEta : d.lowerRoot < eta k := by
    rw [hlower]
    exact hord.2.1.trans hside
  have hregSlope :=
    fiveNode_positive_recoveredFixedPair_transverseJointRegular_zero_and_slope_eq
      hmu5 eta k (theta := d.upperRoot) (alpha := d.lowerRoot)
      (C0 := threeStepWeightEnergy mu w) (P := P) (Q := Q)
      hw5pos hPmonic hQmonic hCpos hfactor hrec hneutralFace
      (ne_of_lt hrs)
  have hqneg :
      (fderiv ℝ
        (fiveNodeExternalReturnedContinuedTransverseQJoint
          mu5 eta (threeStepWeightEnergy mu w) d.lowerRoot)
          (w5, 0)) (fiveNodeExternalJointDirection k) < 0 := by
    rw [hregSlope.2]
    exact
      fiveNode_positive_recoveredFixedPair_upper_transverseExternalCoefficient_neg
        hmu5 k hw5pos hmass5 hPmonic hQmonic hCpos hrs hfactor hrec
          hneutralFace hlowerEta
  have hpivot : fiveNodeCurrentRecoveryPivot mu5 w5 = d.upperRoot :=
    fiveNode_positive_recoveredFixedPair_currentRecoveryPivot_eq
      hmu5 hw5pos hPmonic hQmonic hCpos hfactor hrec
  have hnormal : sixNodeExplicitFactorNormal mu w = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      d.fixedSheet d.recovered_eq
  have hregular : SixNodeExternalReturnedMovingRootRegular
      mu eta ((w, d.lowerRoot), 0) :=
    sixNodeCompletionClusterFixedPair_movingRootRegular
      (lam := eta) (t := d.lowerRoot) eta hord hHpos d
  have hcore := sixNodeExternalReturnedCoreJointChart_zero_of_faceProduct
    eta d.lowerRoot hzero hCpos.ne' hproduct
  have hroot :=
    sixNodeExternalReturnedLowerRootJoint_zero_of_core_and_rootPair
      eta hcore d.recovered_eq hrs
  have hmove :=
    fderiv_sixNodeExternalReturnedMovingLowerNormalJoint_eq_fixed_of_base
      eta k hmu hregular hcore hroot hnormal
  have hrsAlpha : mu alpha < d.upperRoot := by
    rw [halpha]
    exact hrs
  have hregSlopeAlpha :
      FiveNodeExternalReturnedTransverseJointRegular
        (sixNodeFaceSpectrum alpha mu) eta
          (threeStepWeightEnergy mu w) (mu alpha)
            (sixNodeFaceRestriction alpha w, 0) := by
    simpa only [mu5, w5, halpha] using hregSlope.1
  have hfixed :=
    fderiv_sixNodeExternalReturnedNormalJointEval_sameLowerFace_eq
      hmu eta k hzero hw5pos hproduct hpivot hrsAlpha hnormal hregSlopeAlpha
        hregular.1
  rw [hmove]
  rw [halpha] at hfixed
  rw [hfixed]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hrs) hqneg

/-- The reflected strict upper moving-normal response at the same-root outer face `rho = mu 4`. Endpoint positions of the lower root
are again handled by the opposite-face theorem; the interior lower-root
case is the reflected five-node transverse incidence. -/
theorem
    sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_upperOuterFace
    {mu w : Fin 6 → ℝ} {P Q : ℝ[X]} {H : ℝ}
    (hord : SixNodeStrictOrder mu) (hHpos : 0 < H)
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hPmonic : P.IsMonicOfDegree 3)
    (hQmonic : Q.IsMonicOfDegree 3)
    (hQsign : SixNodeFixedSheetCubicSigns mu Q)
    (eta : ι → ℝ) (k : ι)
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -H)
    (hupper : d.upperRoot = mu 4)
    (hside : eta k < mu 3) :
    0 < (fderiv ℝ
      (sixNodeExternalReturnedMovingUpperNormalJoint mu eta)
        ((w, d.upperRoot), 0)) (sixNodeExternalJointDirection k) := by
  by_cases hlower1 : d.lowerRoot = mu 1
  · exact
      sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_lowerFace
        hord hHpos d hPmonic hQmonic hQsign eta k hneutral
          (alpha := 1) hlower1.symm hside
  by_cases hlower2 : d.lowerRoot = mu 2
  · exact
      sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_lowerFace
        hord hHpos d hPmonic hQmonic hQsign eta k hneutral
          (alpha := 2) hlower2.symm hside
  let alpha : Fin 6 := 4
  let mu5 := sixNodeFaceSpectrum alpha mu
  let w5 := sixNodeFaceRestriction alpha w
  have hmu : Function.Injective mu := hord.injective
  have hmu5 : Function.Injective mu5 :=
    sixNodeFaceSpectrum_injective hmu alpha
  have hlowerIoo : d.lowerRoot ∈ Ioo (mu 1) (mu 2) :=
    ⟨lt_of_le_of_ne d.lowerRoot_mem.1 (Ne.symm hlower1),
      lt_of_le_of_ne d.lowerRoot_mem.2 hlower2⟩
  have hrs : d.lowerRoot < d.upperRoot :=
    d.lowerRoot_mem.2.trans_lt
      (hord.2.2.1.trans_le d.upperRoot_mem.1)
  have halpha : mu alpha = d.upperRoot := by
    simpa [alpha] using hupper.symm
  have hzero : w alpha = 0 :=
    (d.zero_iff alpha).2 (Or.inr halpha)
  have hw5pos : ∀ i : Fin 5, 0 < w5 i := by
    intro i
    apply fixedPair_weight_pos_of_ne_roots d
    · intro hi
      rcases hord with ⟨h01, h12, h23, h34, h45⟩
      fin_cases i
      · change mu 0 = d.lowerRoot at hi
        exact (h01.trans hlowerIoo.1).ne hi
      · change mu 1 = d.lowerRoot at hi
        exact hlowerIoo.1.ne hi
      · change mu 2 = d.lowerRoot at hi
        exact hlowerIoo.2.ne' hi
      · change mu 3 = d.lowerRoot at hi
        exact (hlowerIoo.2.trans h23).ne' hi
      · change mu 5 = d.lowerRoot at hi
        exact (((hlowerIoo.2.trans h23).trans h34).trans h45).ne' hi
    · intro hi
      have hi' : mu (alpha.succAbove i) = mu 4 := by
        rw [hi, hupper]
      have hind : alpha.succAbove i = (4 : Fin 6) := hmu hi'
      exact Fin.succAbove_ne alpha i hind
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
  have hneutralFace : P.eval (eta k) * Q.eval (eta k) =
      -threeStepWeightEnergy mu w := by
    simpa [d.energy_eq] using hneutral
  have hetaUpper : eta k < d.upperRoot := by
    rw [hupper]
    exact hside.trans hord.2.2.2.1
  have hregSlope :=
    fiveNode_positive_recoveredFixedPair_transverseJointRegular_zero_and_slope_eq
      hmu5 eta k (theta := d.lowerRoot) (alpha := d.upperRoot)
      (C0 := threeStepWeightEnergy mu w) (P := P) (Q := Q)
      hw5pos hPmonic hQmonic hCpos hfactor hrec hneutralFace
      (ne_of_gt hrs)
  have hqneg :
      (fderiv ℝ
        (fiveNodeExternalReturnedContinuedTransverseQJoint
          mu5 eta (threeStepWeightEnergy mu w) d.upperRoot)
          (w5, 0)) (fiveNodeExternalJointDirection k) < 0 := by
    rw [hregSlope.2]
    exact
      fiveNode_positive_recoveredFixedPair_lower_transverseExternalCoefficient_neg
        hmu5 k hw5pos hmass5 hPmonic hQmonic hCpos hrs hfactor hrec
          hneutralFace hetaUpper
  have hpivot : fiveNodeCurrentRecoveryPivot mu5 w5 = d.lowerRoot :=
    fiveNode_positive_recoveredFixedPair_currentRecoveryPivot_eq
      hmu5 hw5pos hPmonic hQmonic hCpos hfactor hrec
  have hnormal : sixNodeExplicitFactorNormal mu w = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      d.fixedSheet d.recovered_eq
  have hregular : SixNodeExternalReturnedMovingRootRegular
      mu eta ((w, d.upperRoot), 0) :=
    sixNodeCompletionClusterFixedPair_movingRootRegular
      (lam := eta) (t := d.upperRoot) eta hord hHpos d
  have hcore := sixNodeExternalReturnedCoreJointChart_zero_of_faceProduct
    eta d.upperRoot hzero hCpos.ne' hproduct
  have hroot :=
    sixNodeExternalReturnedUpperRootJoint_zero_of_core_and_rootPair
      eta hcore d.recovered_eq hrs
  have hmove :=
    fderiv_sixNodeExternalReturnedMovingUpperNormalJoint_eq_fixed_of_base
      eta k hmu hregular hcore hroot hnormal
  have hrsAlpha : d.lowerRoot < mu alpha := by
    rw [halpha]
    exact hrs
  have hregSlopeAlpha :
      FiveNodeExternalReturnedTransverseJointRegular
        (sixNodeFaceSpectrum alpha mu) eta
          (threeStepWeightEnergy mu w) (mu alpha)
            (sixNodeFaceRestriction alpha w, 0) := by
    simpa only [mu5, w5, halpha] using hregSlope.1
  have hfixed :=
    fderiv_sixNodeExternalReturnedNormalJointEval_sameUpperFace_eq
      hmu eta k hzero hw5pos hproduct hpivot hrsAlpha hnormal
        hregSlopeAlpha hregular.1
  rw [hmove]
  rw [halpha] at hfixed
  rw [hfixed]
  exact mul_pos_of_neg_of_neg
    (neg_neg_of_pos (sub_pos.mpr hrs)) hqneg

namespace SixNodePseudoOrbitFactorSequenceData

variable {lam : ι → ℝ} {y : ℕ → ι → ℝ}
  {hlam : Function.Injective lam}
  {completion : ThreeStepCompletionData lam y}
  {hcard : completion.completion.card = 6}
  {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}

/-- The two same-face response hypotheses needed by the completion case
split, now constructed only for the actual labelled root sequences.  Keeping
the factor data in the input avoids the unnecessarily strong assertion for
an arbitrary unrelated endpoint sequence. -/
theorem actualOuterMovingResponses
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    (∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N rho,
      p.1.2 = orderedCompletionSpectrum hlam completion hcard 1 →
        ∀ k ∈ threeStepCompletionNeutralIndices completion,
          orderedCompletionSpectrum hlam completion hcard 2 < lam k →
            0 < (fderiv ℝ
            (sixNodeExternalReturnedMovingLowerNormalJoint
              (orderedCompletionSpectrum hlam completion hcard) lam) p)
                (sixNodeExternalJointDirection k)) ∧
    (∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N sigma,
      p.1.2 = orderedCompletionSpectrum hlam completion hcard 4 →
        ∀ k ∈ threeStepCompletionNeutralIndices completion,
          lam k < orderedCompletionSpectrum hlam completion hcard 3 →
            0 < (fderiv ℝ
            (sixNodeExternalReturnedMovingUpperNormalJoint
              (orderedCompletionSpectrum hlam completion hcard) lam) p)
                (sixNodeExternalJointDirection k)) := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hPmonic :=
    threeStepLimitPolynomial_isMonicOfDegree completion.cEven
  have hQmonic :=
    threeStepLimitPolynomial_isMonicOfDegree completion.cOdd
  have hPsign : SixNodeFixedSheetCubicSigns mu
      (threeStepLimitPolynomial completion.cEven) := by
    simpa only [mu] using
      completion.ordered_sixNode_limit_fixedSheetSigns
        hlam hblock hnonzero hcard
  have hQsignOfData : ∀ {w : Fin 6 → ℝ},
      SixNodeCompletionClusterFixedPairData mu w
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy →
      SixNodeFixedSheetCubicSigns mu
        (threeStepLimitPolynomial completion.cOdd) := by
    intro w d
    have hprod (i : Fin 6) :
        (threeStepLimitPolynomial completion.cEven).eval (mu i) *
            (threeStepLimitPolynomial completion.cOdd).eval (mu i) =
          completion.energy := by
      rw [← d.cubic_eq, ← d.next_cubic_eq, ← d.energy_eq]
      exact sixNode_product_at_nodes_of_fixedSheet d.fixedSheet i
    rcases hPsign with ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩
    have hp (i : Fin 6) : 0 <
        (threeStepLimitPolynomial completion.cEven).eval (mu i) *
          (threeStepLimitPolynomial completion.cOdd).eval (mu i) := by
      rw [hprod]
      exact completion.energy_pos
    exact ⟨neg_of_mul_pos_right (hp 0) hP0.le,
      pos_of_mul_pos_right (hp 1) hP1.le,
      pos_of_mul_pos_right (hp 2) hP2.le,
      neg_of_mul_pos_right (hp 3) hP3.le,
      neg_of_mul_pos_right (hp 4) hP4.le,
      pos_of_mul_pos_right (hp 5) hP5.le⟩
  constructor
  · intro p hp hpRoot k hk hside
    rcases hp with ⟨q, hq, rfl⟩
    rcases q with ⟨w, t⟩
    have hwCluster : MapClusterPt w atTop
        (orderedCompletionRetraction hlam completion hcard) :=
      completionWeight_cluster_of_pairedCluster
        (hlam := hlam) (completion := completion) (hcard := hcard)
          (N := N) hq
    obtain ⟨d⟩ := sixNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero completion hcard hwCluster
    have ht : t = d.lowerRoot :=
      factorData.lowerRoot_eq_clusterFixedPairData hq d
    subst t
    have hlower : d.lowerRoot = mu 1 := by
      simpa only [mu] using hpRoot
    have hneutralK : ThreeStepCompletionNeutralIndex completion k :=
      (mem_threeStepCompletionNeutralIndices_iff completion k).1 hk
    have hneutralEval :
        (threeStepLimitPolynomial completion.cEven).eval (lam k) *
            (threeStepLimitPolynomial completion.cOdd).eval (lam k) =
          -completion.energy := by
      simpa [threeStepLimitPolynomial_eval,
        ThreeStepCompletionNeutralIndex] using hneutralK
    exact
      sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_lowerOuterFace
        hord completion.energy_pos d hPmonic hQmonic (hQsignOfData d)
          lam k hneutralEval hlower
            (by simpa only [mu] using hside)
  · intro p hp hpRoot k hk hside
    rcases hp with ⟨q, hq, rfl⟩
    rcases q with ⟨w, t⟩
    have hwCluster : MapClusterPt w atTop
        (orderedCompletionRetraction hlam completion hcard) :=
      completionWeight_cluster_of_pairedCluster
        (hlam := hlam) (completion := completion) (hcard := hcard)
          (N := N) hq
    obtain ⟨d⟩ := sixNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero completion hcard hwCluster
    have ht : t = d.upperRoot :=
      factorData.upperRoot_eq_clusterFixedPairData hq d
    subst t
    have hupper : d.upperRoot = mu 4 := by
      simpa only [mu] using hpRoot
    have hneutralK : ThreeStepCompletionNeutralIndex completion k :=
      (mem_threeStepCompletionNeutralIndices_iff completion k).1 hk
    have hneutralEval :
        (threeStepLimitPolynomial completion.cEven).eval (lam k) *
            (threeStepLimitPolynomial completion.cOdd).eval (lam k) =
          -completion.energy := by
      simpa [threeStepLimitPolynomial_eval,
        ThreeStepCompletionNeutralIndex] using hneutralK
    exact
      sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_upperOuterFace
        hord completion.energy_pos d hPmonic hQmonic (hQsignOfData d)
          lam k hneutralEval hupper
            (by simpa only [mu] using hside)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject

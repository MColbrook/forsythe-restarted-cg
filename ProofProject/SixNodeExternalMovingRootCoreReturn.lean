module

public import ProofProject.SixNodeCompletionExternalMovingRootAdapter

@[expose] public section


/-!
# Zero-external moving-root return equals the exact core return

The finite-external chart is normalized by the square of the current core
energy.  At zero external mass it is therefore a positive common rescaling
of the ordinary normalized two-block return.  Recovered roots and the affine
normal are invariant under this rescaling, so the intrinsic moving-root
normal is exactly the phase-two returned normal of a pseudo-orbit block.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## Zero-extension identities -/

theorem finiteMomentGram_sixNodeExternalAmbientWeight_zero
    (r : ℕ) (lam : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ) :
    finiteMomentGram r (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w 0) =
      finiteMomentGram r lam w := by
  ext j k
  simp [finiteMomentGram, Fintype.sum_sum_type,
    sixNodeExternalAmbientSpectrum]

theorem generalMonicMomentTail_sixNodeExternalAmbientWeight_zero
    (r : ℕ) (lam : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ) :
    generalMonicMomentTail r (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w 0) =
      generalMonicMomentTail r lam w := by
  funext j
  simp [generalMonicMomentTail, Fintype.sum_sum_type,
    sixNodeExternalAmbientSpectrum]

theorem generalMonicCoefficients_sixNodeExternalAmbientWeight_zero
    (r : ℕ) (lam : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ) :
    generalMonicCoefficients r (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w 0) =
      generalMonicCoefficients r lam w := by
  unfold generalMonicCoefficients
  rw [finiteMomentGram_sixNodeExternalAmbientWeight_zero,
    generalMonicMomentTail_sixNodeExternalAmbientWeight_zero]

theorem threeStepWeightPolynomial_sixNodeExternalAmbientWeight_zero
    (lam : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ) :
    threeStepWeightPolynomial (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w 0) =
      threeStepWeightPolynomial lam w := by
  unfold threeStepWeightPolynomial
  rw [generalMonicCoefficients_sixNodeExternalAmbientWeight_zero]

theorem threeStepUnnormalizedNextWeight_sixNodeExternalAmbientWeight_zero
    (lam : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ) :
    threeStepUnnormalizedNextWeight
        (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w 0) =
      fun x => match x with
        | Sum.inl i => threeStepUnnormalizedNextWeight lam w i
        | Sum.inr _ => 0 := by
  funext x
  cases x with
  | inl i =>
      simp [threeStepUnnormalizedNextWeight,
        threeStepWeightPolynomial_sixNodeExternalAmbientWeight_zero,
        sixNodeExternalAmbientSpectrum]
  | inr k => simp [threeStepUnnormalizedNextWeight]

theorem threeStepWeightPolynomial_raw_sixNodeExternalAmbientWeight_zero
    (lam : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ) :
    threeStepWeightPolynomial (sixNodeExternalAmbientSpectrum lam eta)
        (threeStepUnnormalizedNextWeight
          (sixNodeExternalAmbientSpectrum lam eta)
          (sixNodeExternalAmbientWeight w 0)) =
      threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) := by
  rw [threeStepUnnormalizedNextWeight_sixNodeExternalAmbientWeight_zero]
  let rawExt : Sum (Fin 6) κ → ℝ := fun x ↦ match x with
    | Sum.inl i => threeStepUnnormalizedNextWeight lam w i
    | Sum.inr _ => 0
  have hgram : finiteMomentGram 3
      (sixNodeExternalAmbientSpectrum lam eta) rawExt =
        finiteMomentGram 3 lam
          (threeStepUnnormalizedNextWeight lam w) := by
    ext j k
    simp [rawExt, finiteMomentGram, Fintype.sum_sum_type,
      sixNodeExternalAmbientSpectrum]
  have htail : generalMonicMomentTail 3
      (sixNodeExternalAmbientSpectrum lam eta) rawExt =
        generalMonicMomentTail 3 lam
          (threeStepUnnormalizedNextWeight lam w) := by
    funext j
    simp [rawExt, generalMonicMomentTail, Fintype.sum_sum_type,
      sixNodeExternalAmbientSpectrum]
  unfold threeStepWeightPolynomial generalMonicCoefficients
  rw [hgram, htail]

/-- With zero external mass, the ambient returned core shape is the ordinary unnormalized two-block core return. -/
theorem sixNodeExternalReturnedCoreShape_zero_eq_unnormalizedReturnShape
    (lam : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ) :
    sixNodeExternalReturnedCoreShape lam eta w 0 =
      threeStepUnnormalizedReturnShape lam w := by
  funext i
  unfold sixNodeExternalReturnedCoreShape sixNodeExternalCoreRestriction
    threeStepUnnormalizedReturnShape
  simp only [sixNodeExternalAmbientWeight_zero_inl,
    sixNodeExternalAmbientSpectrum]
  rw [threeStepWeightPolynomial_sixNodeExternalAmbientWeight_zero,
    threeStepWeightPolynomial_raw_sixNodeExternalAmbientWeight_zero]

/-- The zero-external normalized core chart is a displayed rescaling of the
ordinary normalized exact return. -/
theorem sixNodeExternalReturnedCoreChart_zero_eq_mul_return
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetMap : (finiteMomentGram 3 lam
      (threeStepWeightMap lam w)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hJ : threeStepWeightEnergy lam
      (threeStepWeightMap lam w) ≠ 0) :
    sixNodeExternalReturnedCoreChart lam eta w 0 = fun i ↦
      (threeStepWeightEnergy lam (threeStepWeightMap lam w) /
          threeStepWeightEnergy lam w) *
        threeStepWeightReturn lam w i := by
  rw [show sixNodeExternalReturnedCoreChart lam eta w 0 =
      fun i ↦ sixNodeExternalReturnedCoreShape lam eta w 0 i /
        threeStepWeightEnergy lam w ^ 2 by rfl]
  rw [sixNodeExternalReturnedCoreShape_zero_eq_unnormalizedReturnShape]
  rw [threeStepUnnormalizedReturnShape_eq_energy_mul_return
    hH hdetMap hdetRaw hJ]
  funext i
  field_simp [hH]

/-! ## Pseudo-orbit returned-normal identities -/

namespace SixNodePseudoOrbitFactorSequenceData

/-- Zero external mass gives exactly the lower phase-two returned normal of
the independent core block.  The endpoint coordinate is immaterial. -/
theorem externalReturnedMovingLowerNormalJoint_zero_eq_returned
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (eta : κ → ℝ)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingLowerNormalJoint
        lam eta ((w n, t), 0) =
      data.lowerReturnedNormal n := by
  let u : Fin 6 → ℝ := threeStepWeightMap lam (w n)
  let v : Fin 6 → ℝ := threeStepWeightReturn lam (w n)
  let H : ℝ := threeStepWeightEnergy lam (w n)
  let J : ℝ := threeStepWeightEnergy lam u
  let c : ℝ := J / H
  have hw (i : Fin 6) : 0 < w n i := by
    simpa using (data.block n).weight_positive (0 : Fin 4) i
  have hu (i : Fin 6) : 0 < u i := by
    simpa [u, sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_positive (1 : Fin 4) i
  have hv (i : Fin 6) : 0 < v i := by
    simpa [v, threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_positive (2 : Fin 4) i
  have hHpos : 0 < H := by
    simpa [H] using
      sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  have hJpos : 0 < J := by
    simpa [J, u] using
      sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hu
  have hc : 0 < c := div_pos hJpos hHpos
  have hdetMap : (finiteMomentGram 3 lam u).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hu
  have hrawEq : threeStepUnnormalizedNextWeight lam (w n) =
      fun i ↦ H * u i := by
    have hHne : threeStepWeightEnergy lam (w n) ≠ 0 := by
      simpa [H] using hHpos.ne'
    funext i
    dsimp [H, u, threeStepUnnormalizedNextWeight, threeStepWeightMap]
    rw [← threeStepWeightPolynomial_eval]
    field_simp [hHne]
  have hrawPos (i : Fin 6) :
      0 < threeStepUnnormalizedNextWeight lam (w n) i := by
    rw [hrawEq]
    exact mul_pos hHpos (hu i)
  have hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam (w n))).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hrawPos
  have hchart :
      sixNodeExternalReturnedCoreJointChart
          lam eta ((w n, t), 0) = fun i ↦ c * v i := by
    change sixNodeExternalReturnedCoreChart lam eta (w n) 0 = _
    simpa [c, J, H, u, v] using
      sixNodeExternalReturnedCoreChart_zero_eq_mul_return
        eta hHpos.ne' hdetMap hdetRaw hJpos.ne'
  have hdetV : (finiteMomentGram 3 lam v).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hv
  have hscaledPos (i : Fin 6) : 0 < c * v i := mul_pos hc (hv i)
  have hdetScaled : (finiteMomentGram 3 lam
      (fun i ↦ c * v i)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hscaledPos
  have henergyV : threeStepWeightEnergy lam v ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hv).ne'
  have hnormalScale : sixNodeExplicitFactorNormal lam (fun i ↦ c * v i) =
      sixNodeExplicitFactorNormal lam v :=
    sixNodeExplicitFactorNormal_const_mul
      hord.injective hc.ne' hdetV hdetScaled henergyV
  have hKscale : sixNodeExplicitRecoveredQuadratic lam (fun i ↦ c * v i) =
      sixNodeExplicitRecoveredQuadratic lam v :=
    sixNodeExplicitRecoveredQuadratic_const_mul_of_positive
      hord.injective hv hc
  have hKreturn := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  have hroot :
      sixNodeExternalReturnedLowerRootJoint lam eta ((w n, t), 0) =
        rhoReturn n := by
    unfold sixNodeExternalReturnedLowerRootJoint
      sixNodeExternalReturnedQuadraticCoefficientsJoint
    rw [hchart]
    apply sixNodeLowerRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (fun i ↦ c * v i)).coeff 0 = _
      rw [hKscale, hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (fun i ↦ c * v i)).coeff 1 = _
      rw [hKscale, hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (data.rootReturn n).2.1.2.trans
        (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  have hphase2 : IsSixNodeCanonicalFactorPhase lam v
      (data.block n).phase2 := by
    simpa [v, threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase2_canonical
  have hphase3 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam v) (data.block n).phase3 := by
    simpa [v, threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase3_canonical
  have hnormal : sixNodeExplicitFactorNormal lam v =
      (data.block n).normal2 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase2 hphase3
      (data.block n).chain.2.2
  unfold sixNodeExternalReturnedMovingLowerNormalJoint
  change (sixNodeExplicitFactorNormal lam
      (sixNodeExternalReturnedCoreJointChart lam eta ((w n, t), 0))).eval
        (sixNodeExternalReturnedLowerRootJoint
          lam eta ((w n, t), 0)) = _
  rw [hroot, hchart, hnormalScale, hnormal]
  rfl

/-- Upper phase-two counterpart. -/
theorem externalReturnedMovingUpperNormalJoint_zero_eq_returned
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (eta : κ → ℝ)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (n : ℕ) (t : ℝ) :
    sixNodeExternalReturnedMovingUpperNormalJoint
        lam eta ((w n, t), 0) =
      data.upperReturnedNormal n := by
  let u : Fin 6 → ℝ := threeStepWeightMap lam (w n)
  let v : Fin 6 → ℝ := threeStepWeightReturn lam (w n)
  let H : ℝ := threeStepWeightEnergy lam (w n)
  let J : ℝ := threeStepWeightEnergy lam u
  let c : ℝ := J / H
  have hw (i : Fin 6) : 0 < w n i := by
    simpa using (data.block n).weight_positive (0 : Fin 4) i
  have hu (i : Fin 6) : 0 < u i := by
    simpa [u, sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_positive (1 : Fin 4) i
  have hv (i : Fin 6) : 0 < v i := by
    simpa [v, threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_positive (2 : Fin 4) i
  have hHpos : 0 < H := by
    simpa [H] using
      sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hw
  have hJpos : 0 < J := by
    simpa [J, u] using
      sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hu
  have hc : 0 < c := div_pos hJpos hHpos
  have hdetMap : (finiteMomentGram 3 lam u).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hu
  have hrawEq : threeStepUnnormalizedNextWeight lam (w n) =
      fun i ↦ H * u i := by
    have hHne : threeStepWeightEnergy lam (w n) ≠ 0 := by
      simpa [H] using hHpos.ne'
    funext i
    dsimp [H, u, threeStepUnnormalizedNextWeight, threeStepWeightMap]
    rw [← threeStepWeightPolynomial_eval]
    field_simp [hHne]
  have hrawPos (i : Fin 6) :
      0 < threeStepUnnormalizedNextWeight lam (w n) i := by
    rw [hrawEq]
    exact mul_pos hHpos (hu i)
  have hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam (w n))).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hrawPos
  have hchart :
      sixNodeExternalReturnedCoreJointChart
          lam eta ((w n, t), 0) = fun i ↦ c * v i := by
    change sixNodeExternalReturnedCoreChart lam eta (w n) 0 = _
    simpa [c, J, H, u, v] using
      sixNodeExternalReturnedCoreChart_zero_eq_mul_return
        eta hHpos.ne' hdetMap hdetRaw hJpos.ne'
  have hdetV : (finiteMomentGram 3 lam v).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hv
  have hscaledPos (i : Fin 6) : 0 < c * v i := mul_pos hc (hv i)
  have hdetScaled : (finiteMomentGram 3 lam
      (fun i ↦ c * v i)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hscaledPos
  have henergyV : threeStepWeightEnergy lam v ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hv).ne'
  have hnormalScale : sixNodeExplicitFactorNormal lam (fun i ↦ c * v i) =
      sixNodeExplicitFactorNormal lam v :=
    sixNodeExplicitFactorNormal_const_mul
      hord.injective hc.ne' hdetV hdetScaled henergyV
  have hKscale : sixNodeExplicitRecoveredQuadratic lam (fun i ↦ c * v i) =
      sixNodeExplicitRecoveredQuadratic lam v :=
    sixNodeExplicitRecoveredQuadratic_const_mul_of_positive
      hord.injective hv hc
  have hKreturn := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  have hroot :
      sixNodeExternalReturnedUpperRootJoint lam eta ((w n, t), 0) =
        sigmaReturn n := by
    unfold sixNodeExternalReturnedUpperRootJoint
      sixNodeExternalReturnedQuadraticCoefficientsJoint
    rw [hchart]
    apply sixNodeUpperRootOfCoefficients_eq
    · change (sixNodeExplicitRecoveredQuadratic lam
          (fun i ↦ c * v i)).coeff 0 = _
      rw [hKscale, hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_zero _ _
    · change (sixNodeExplicitRecoveredQuadratic lam
          (fun i ↦ c * v i)).coeff 1 = _
      rw [hKscale, hKreturn]
      exact sixNode_factoredMonicQuadratic_coeff_one _ _
    · exact (data.rootReturn n).2.1.2.trans
        (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  have hphase2 : IsSixNodeCanonicalFactorPhase lam v
      (data.block n).phase2 := by
    simpa [v, threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase2_canonical
  have hphase3 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam v) (data.block n).phase3 := by
    simpa [v, threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase3_canonical
  have hnormal : sixNodeExplicitFactorNormal lam v =
      (data.block n).normal2 :=
    sixNodeExplicitFactorNormal_eq hord.injective hphase2 hphase3
      (data.block n).chain.2.2
  unfold sixNodeExternalReturnedMovingUpperNormalJoint
  change (sixNodeExplicitFactorNormal lam
      (sixNodeExternalReturnedCoreJointChart lam eta ((w n, t), 0))).eval
        (sixNodeExternalReturnedUpperRootJoint
          lam eta ((w n, t), 0)) = _
  rw [hroot, hchart, hnormalScale, hnormal]
  rfl

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject

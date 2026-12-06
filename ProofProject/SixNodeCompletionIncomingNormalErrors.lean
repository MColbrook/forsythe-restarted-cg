module

public import ProofProject.SixNodeCompletionJointChartTail
public import ProofProject.SixNodeExplicitFactorCoordinatesLipschitz

@[expose] public section


/-!
# Incoming-normal errors for the six-node completion pseudo-orbit

The ordered completion retraction is not an exact orbit.  This file compares
the normal returned by the exact two-block map at time `n` with the incoming
normal independently reconstructed at time `n + 1`.  The comparison uses
only the summable weight defect and the separately summable errors of the
labelled roots; no cross-time factor identity is introduced.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

/-- The absolute change of an affine evaluation is controlled by coefficient
distance and displacement of the evaluation point. -/
theorem abs_sixNodeAffineCoefficientEval_sub_le
    (u v : Fin 2 → ℝ) (x y : ℝ) :
    |sixNodeAffineCoefficientEval x u -
        sixNodeAffineCoefficientEval y v| ≤
      (|x| + 1) * dist u v + |v 1| * |x - y| := by
  have hcoord (j : Fin 2) : |u j - v j| ≤ dist u v := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) j
  rw [sixNodeAffineCoefficientEval_apply,
    sixNodeAffineCoefficientEval_apply]
  calc
    |u 1 * x + u 0 - (v 1 * y + v 0)| =
        |(u 1 - v 1) * x + (u 0 - v 0) + v 1 * (x - y)| := by
      congr 1
      ring
    _ ≤ |(u 1 - v 1) * x + (u 0 - v 0)| +
          |v 1 * (x - y)| := abs_add_le _ _
    _ ≤ (|(u 1 - v 1) * x| + |u 0 - v 0|) +
          |v 1 * (x - y)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = (|u 1 - v 1| * |x| + |u 0 - v 0|) +
          |v 1| * |x - y| := by rw [abs_mul, abs_mul]
    _ ≤ (|x| + 1) * dist u v + |v 1| * |x - y| := by
      have hx : 0 ≤ |x| := abs_nonneg x
      have h1 := hcoord (1 : Fin 2)
      have h0 := hcoord (0 : Fin 2)
      have h1x := mul_le_mul_of_nonneg_right h1 hx
      gcongr
      nlinarith

/-- On a transition compact, the slope coefficient of the explicit affine
normal has one finite absolute bound. -/
theorem exists_abs_bound_sixNodeExplicitFactorNormal_slope_transitionCompact
    (lam : Fin 6 → ℝ) (hlam : Function.Injective lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ w ∈ threeStepWeightTransitionCompact lam delta energy,
        |sixNodeExplicitFactorNormalCoefficients lam w 1| ≤ M := by
  let K := threeStepWeightTransitionCompact lam delta energy
  have hK : IsCompact K :=
    isCompact_threeStepWeightTransitionCompact lam hdelta henergy
  have hcont : ContinuousOn
      (fun w : Fin 6 → ℝ ↦
        |sixNodeExplicitFactorNormalCoefficients lam w 1|) K := by
    intro w hw
    have hcoord :=
      (contDiffAt_sixNodeExplicitFactorCoordinates_of_mem_transitionCompact
        lam hlam hdelta henergy hw).continuousAt
    have hslope : ContinuousAt
        (fun v : Fin 6 → ℝ ↦
          sixNodeExplicitFactorNormalCoefficients lam v 1) w := by
      exact (continuous_apply (1 : Fin 2)).continuousAt.comp
        ((continuous_snd.comp continuous_snd).continuousAt.comp hcoord)
    exact hslope.abs.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro w hw
  exact (hM (mem_image_of_mem _ hw)).trans (le_max_right _ _)

namespace SixNodePseudoOrbitFactorSequenceData

/-- Signed discrepancy between the next incoming lower normal and the exact
lower normal returned by the preceding independent block. -/
def lowerIncomingNormalError
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  data.lowerIncomingNormal (n + 1) - data.lowerReturnedNormal n

/-- Upper-root analogue of `lowerIncomingNormalError`. -/
def upperIncomingNormalError
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) : ℝ :=
  data.upperIncomingNormal (n + 1) - data.upperReturnedNormal n

private theorem incoming_factorCoordinateNormal
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeFactorCoordinateNormal
        (sixNodeExplicitFactorCoordinates lam (w n)) =
      (data.block n).normal0 := by
  have hphase0 : IsSixNodeCanonicalFactorPhase lam (w n)
      (data.block n).phase0 := by
    simpa using (data.block n).phase0_canonical
  have hphase1 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (w n)) (data.block n).phase1 := by
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).phase1_canonical
  have hexplicit : sixNodeExplicitFactorNormal lam (w n) =
      (data.block n).normal0 :=
    sixNodeExplicitFactorNormal_eq hlam hphase0 hphase1
      (data.block n).chain.1
  have hdegree : (sixNodeExplicitFactorNormal lam (w n)).natDegree ≤ 1 := by
    rw [hexplicit]
    exact (data.block n).chain.1.1
  exact (sixNodeFactorCoordinateNormal_explicitFactorCoordinates hdegree).trans
    hexplicit

private theorem returned_factorCoordinateNormal
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeFactorCoordinateNormal
        (sixNodeExplicitFactorCoordinates lam
          (threeStepWeightReturn lam (w n))) =
      (data.block n).normal2 := by
  have hphase2 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightReturn lam (w n)) (data.block n).phase2 := by
    simpa [threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase2_canonical
  have hphase3 : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam (threeStepWeightReturn lam (w n)))
      (data.block n).phase3 := by
    simpa [threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
      (data.block n).phase3_canonical
  have hexplicit : sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam (w n)) = (data.block n).normal2 :=
    sixNodeExplicitFactorNormal_eq hlam hphase2 hphase3
      (data.block n).chain.2.2
  have hdegree : (sixNodeExplicitFactorNormal lam
      (threeStepWeightReturn lam (w n))).natDegree ≤ 1 := by
    rw [hexplicit]
    exact (data.block n).chain.2.2.1
  exact (sixNodeFactorCoordinateNormal_explicitFactorCoordinates hdegree).trans
    hexplicit

private theorem lowerIncomingNormal_eq_coordinateEval
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    data.lowerIncomingNormal n =
      sixNodeAffineCoefficientEval (rho n)
        (sixNodeExplicitFactorCoordinates lam (w n)).2.2 := by
  rw [lowerIncomingNormal, ← incoming_factorCoordinateNormal hlam data n]
  simp [sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients_eval,
    sixNodeAffineCoefficientEval_apply]

private theorem upperIncomingNormal_eq_coordinateEval
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    data.upperIncomingNormal n =
      sixNodeAffineCoefficientEval (sigma n)
        (sixNodeExplicitFactorCoordinates lam (w n)).2.2 := by
  rw [upperIncomingNormal, ← incoming_factorCoordinateNormal hlam data n]
  simp [sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients_eval,
    sixNodeAffineCoefficientEval_apply]

private theorem lowerReturnedNormal_eq_coordinateEval
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    data.lowerReturnedNormal n =
      sixNodeAffineCoefficientEval (rhoReturn n)
        (sixNodeExplicitFactorCoordinates lam
          (threeStepWeightReturn lam (w n))).2.2 := by
  rw [lowerReturnedNormal, ← returned_factorCoordinateNormal hlam data n]
  simp [sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients_eval,
    sixNodeAffineCoefficientEval_apply]

private theorem upperReturnedNormal_eq_coordinateEval
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    data.upperReturnedNormal n =
      sixNodeAffineCoefficientEval (sigmaReturn n)
        (sixNodeExplicitFactorCoordinates lam
          (threeStepWeightReturn lam (w n))).2.2 := by
  rw [upperReturnedNormal, ← returned_factorCoordinateNormal hlam data n]
  simp [sixNodeFactorCoordinateNormal,
    sixNodeAffinePolynomialOfCoefficients_eval,
    sixNodeAffineCoefficientEval_apply]

private theorem normalCoefficient_dist_le_factorCoordinate_dist
    (a b : SixNodeFactorCoordinateSpace) :
    dist a.2.2 b.2.2 ≤ dist a b := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(a - b).2.2‖ ≤ ‖a - b‖
  exact (norm_snd_le (a - b).2).trans (norm_snd_le (a - b))

/-- Quantitative form of the incoming-normal comparison on one common
transition compact.  A single constant controls both endpoint normals by
the weight pseudo-defect plus the corresponding labelled-root error. -/
theorem exists_bound_abs_incomingNormalErrors_of_transitionCompact
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    (hnext : ∀ n,
      w (n + 1) ∈ threeStepWeightTransitionCompact lam delta energy)
    (hreturn : ∀ n,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightTransitionCompact lam delta energy) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ n, |data.lowerIncomingNormalError n| ≤
        K * (dist (w (n + 1)) (threeStepWeightReturn lam (w n)) +
          |rho (n + 1) - rhoReturn n|)) ∧
      ∀ n, |data.upperIncomingNormalError n| ≤
        K * (dist (w (n + 1)) (threeStepWeightReturn lam (w n)) +
          |sigma (n + 1) - sigmaReturn n|) := by
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_sixNodeExplicitFactorCoordinates_transitionCompact
      lam hlam hdelta henergy
  obtain ⟨M, hM0, hM⟩ :=
    exists_abs_bound_sixNodeExplicitFactorNormal_slope_transitionCompact
      lam hlam hdelta henergy
  let R : ℝ := max (max |lam 1| |lam 2|) (max |lam 3| |lam 4|)
  have hR : 0 ≤ R := by
    exact (abs_nonneg (lam 1)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  let K : ℝ := max ((R + 1) * L) M
  have hK : 0 ≤ K := by
    exact hM0.trans (le_max_right _ _)
  have hrootAbsLower (n : ℕ) : |rho (n + 1)| ≤ R := by
    have hr := (data.root0 (n + 1)).2.1
    exact (abs_le_max_abs_abs (le_of_lt hr.1) (le_of_lt hr.2)).trans
      (le_max_left _ _)
  have hrootAbsUpper (n : ℕ) : |sigma (n + 1)| ≤ R := by
    have hs := (data.root0 (n + 1)).2.2
    exact (abs_le_max_abs_abs (le_of_lt hs.1) (le_of_lt hs.2)).trans
      (le_max_right _ _)
  refine ⟨K, hK, ?_, ?_⟩
  · intro n
    let coordNext := sixNodeExplicitFactorCoordinates lam (w (n + 1))
    let coordReturn := sixNodeExplicitFactorCoordinates lam
      (threeStepWeightReturn lam (w n))
    have hcoord : dist coordNext.2.2 coordReturn.2.2 ≤
        L * dist (w (n + 1)) (threeStepWeightReturn lam (w n)) :=
      (normalCoefficient_dist_le_factorCoordinate_dist
        coordNext coordReturn).trans
        (hLip _ (hnext n) _ (hreturn n))
    have hslope : |coordReturn.2.2 1| ≤ M := by
      simpa [coordReturn, sixNodeExplicitFactorCoordinates] using
        hM _ (hreturn n)
    rw [lowerIncomingNormalError,
      lowerIncomingNormal_eq_coordinateEval hlam data,
      lowerReturnedNormal_eq_coordinateEval hlam data]
    apply (abs_sixNodeAffineCoefficientEval_sub_le
      coordNext.2.2 coordReturn.2.2
        (rho (n + 1)) (rhoReturn n)).trans
    calc
      (|rho (n + 1)| + 1) * dist coordNext.2.2 coordReturn.2.2 +
          |coordReturn.2.2 1| * |rho (n + 1) - rhoReturn n| ≤
        (R + 1) *
            (L * dist (w (n + 1))
              (threeStepWeightReturn lam (w n))) +
          M * |rho (n + 1) - rhoReturn n| := by
        apply add_le_add
        · have hrootPlus : |rho (n + 1)| + 1 ≤ R + 1 := by
            linarith [hrootAbsLower n]
          exact mul_le_mul hrootPlus hcoord dist_nonneg (by positivity)
        · exact mul_le_mul_of_nonneg_right hslope (abs_nonneg _)
      _ ≤ K * dist (w (n + 1)) (threeStepWeightReturn lam (w n)) +
          K * |rho (n + 1) - rhoReturn n| := by
        apply add_le_add
        · calc
            (R + 1) *
                (L * dist (w (n + 1))
                  (threeStepWeightReturn lam (w n))) =
              ((R + 1) * L) *
                dist (w (n + 1))
                  (threeStepWeightReturn lam (w n)) := by ring
            _ ≤ K * dist (w (n + 1))
                (threeStepWeightReturn lam (w n)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                dist_nonneg
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
            (abs_nonneg _)
      _ = K * (dist (w (n + 1))
          (threeStepWeightReturn lam (w n)) +
            |rho (n + 1) - rhoReturn n|) := by ring
  · intro n
    let coordNext := sixNodeExplicitFactorCoordinates lam (w (n + 1))
    let coordReturn := sixNodeExplicitFactorCoordinates lam
      (threeStepWeightReturn lam (w n))
    have hcoord : dist coordNext.2.2 coordReturn.2.2 ≤
        L * dist (w (n + 1)) (threeStepWeightReturn lam (w n)) :=
      (normalCoefficient_dist_le_factorCoordinate_dist
        coordNext coordReturn).trans
        (hLip _ (hnext n) _ (hreturn n))
    have hslope : |coordReturn.2.2 1| ≤ M := by
      simpa [coordReturn, sixNodeExplicitFactorCoordinates] using
        hM _ (hreturn n)
    rw [upperIncomingNormalError,
      upperIncomingNormal_eq_coordinateEval hlam data,
      upperReturnedNormal_eq_coordinateEval hlam data]
    apply (abs_sixNodeAffineCoefficientEval_sub_le
      coordNext.2.2 coordReturn.2.2
        (sigma (n + 1)) (sigmaReturn n)).trans
    calc
      (|sigma (n + 1)| + 1) * dist coordNext.2.2 coordReturn.2.2 +
          |coordReturn.2.2 1| * |sigma (n + 1) - sigmaReturn n| ≤
        (R + 1) *
            (L * dist (w (n + 1))
              (threeStepWeightReturn lam (w n))) +
          M * |sigma (n + 1) - sigmaReturn n| := by
        apply add_le_add
        · have hrootPlus : |sigma (n + 1)| + 1 ≤ R + 1 := by
            linarith [hrootAbsUpper n]
          exact mul_le_mul hrootPlus hcoord dist_nonneg (by positivity)
        · exact mul_le_mul_of_nonneg_right hslope (abs_nonneg _)
      _ ≤ K * dist (w (n + 1)) (threeStepWeightReturn lam (w n)) +
          K * |sigma (n + 1) - sigmaReturn n| := by
        apply add_le_add
        · calc
            (R + 1) *
                (L * dist (w (n + 1))
                  (threeStepWeightReturn lam (w n))) =
              ((R + 1) * L) *
                dist (w (n + 1))
                  (threeStepWeightReturn lam (w n)) := by ring
            _ ≤ K * dist (w (n + 1))
                (threeStepWeightReturn lam (w n)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                dist_nonneg
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _)
            (abs_nonneg _)
      _ = K * (dist (w (n + 1))
          (threeStepWeightReturn lam (w n)) +
            |sigma (n + 1) - sigmaReturn n|) := by ring

/-- The absolute lower and upper normal discrepancies are summable.  This is
the pseudo-orbit replacement for the false exact-orbit identity
`normal2 n = normal0 (n + 1)`.

The only analytic inputs are a common transition compact for the next and
returned weights, the summable weight defect, and the two summable labelled
root errors. -/
theorem summable_abs_incomingNormalErrors_of_eventually_transitionCompact
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    (hnext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightTransitionCompact lam delta energy)
    (hreturn : ∀ᶠ n in atTop,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightTransitionCompact lam delta energy)
    (hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn lam (w n))))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    Summable (fun n ↦ |data.lowerIncomingNormalError n|) ∧
      Summable (fun n ↦ |data.upperIncomingNormalError n|) := by
  let coordNext : ℕ → SixNodeFactorCoordinateSpace := fun n ↦
    sixNodeExplicitFactorCoordinates lam (w (n + 1))
  let coordReturn : ℕ → SixNodeFactorCoordinateSpace := fun n ↦
    sixNodeExplicitFactorCoordinates lam
      (threeStepWeightReturn lam (w n))
  have hcoord : Summable (fun n ↦ dist (coordNext n) (coordReturn n)) :=
    summable_dist_sixNodeExplicitFactorCoordinates_pseudoorbit_of_eventually_transitionCompact
      lam hlam hdelta henergy hnext hreturn hdefect
  have hnormalCoeff : Summable (fun n ↦
      dist (coordNext n).2.2 (coordReturn n).2.2) := by
    exact Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun n ↦ normalCoefficient_dist_le_factorCoordinate_dist _ _) hcoord
  obtain ⟨M, hM0, hM⟩ :=
    exists_abs_bound_sixNodeExplicitFactorNormal_slope_transitionCompact
      lam hlam hdelta henergy
  obtain ⟨N, hN⟩ := eventually_atTop.mp hreturn
  let R : ℝ := max (max |lam 1| |lam 2|) (max |lam 3| |lam 4|)
  have hrootAbsLower (n : ℕ) : |rho (n + 1)| ≤ R := by
    have hr := (data.root0 (n + 1)).2.1
    exact (abs_le_max_abs_abs (le_of_lt hr.1) (le_of_lt hr.2)).trans
      (le_max_left _ _)
  have hrootAbsUpper (n : ℕ) : |sigma (n + 1)| ≤ R := by
    have hs := (data.root0 (n + 1)).2.2
    exact (abs_le_max_abs_abs (le_of_lt hs.1) (le_of_lt hs.2)).trans
      (le_max_right _ _)
  have hshiftCoeff : Summable (fun n ↦
      dist (coordNext (N + n)).2.2 (coordReturn (N + n)).2.2) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff N).2 hnormalCoeff
  have hshiftRho : Summable (fun n ↦
      |rho (N + n + 1) - rhoReturn (N + n)|) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (summable_nat_add_iff N).2 hrootRho
  have hshiftSigma : Summable (fun n ↦
      |sigma (N + n + 1) - sigmaReturn (N + n)|) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (summable_nat_add_iff N).2 hrootSigma
  have hlowerShift : Summable (fun n ↦
      |data.lowerIncomingNormalError (N + n)|) := by
    have hmajor : Summable (fun n ↦
        (R + 1) * dist (coordNext (N + n)).2.2
          (coordReturn (N + n)).2.2 +
        M * |rho (N + n + 1) - rhoReturn (N + n)|) :=
      (hshiftCoeff.mul_left (R + 1)).add (hshiftRho.mul_left M)
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
      (fun n ↦ ?_) hmajor
    rw [lowerIncomingNormalError,
      lowerIncomingNormal_eq_coordinateEval hlam data,
      lowerReturnedNormal_eq_coordinateEval hlam data]
    have hbound := abs_sixNodeAffineCoefficientEval_sub_le
      (coordNext (N + n)).2.2 (coordReturn (N + n)).2.2
      (rho (N + n + 1)) (rhoReturn (N + n))
    apply hbound.trans
    have hroot := hrootAbsLower (N + n)
    have hslope := hM _ (hN (N + n) (Nat.le_add_right N n))
    have hslope' : |(coordReturn (N + n)).2.2 1| ≤ M := by
      simpa [coordReturn, sixNodeExplicitFactorCoordinates] using hslope
    have hroot' : |rho (N + n + 1)| + 1 ≤ R + 1 := by
      linarith
    exact add_le_add
      (mul_le_mul_of_nonneg_right hroot' dist_nonneg)
      (mul_le_mul_of_nonneg_right hslope' (abs_nonneg _))
  have hupperShift : Summable (fun n ↦
      |data.upperIncomingNormalError (N + n)|) := by
    have hmajor : Summable (fun n ↦
        (R + 1) * dist (coordNext (N + n)).2.2
          (coordReturn (N + n)).2.2 +
        M * |sigma (N + n + 1) - sigmaReturn (N + n)|) :=
      (hshiftCoeff.mul_left (R + 1)).add (hshiftSigma.mul_left M)
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _)
      (fun n ↦ ?_) hmajor
    rw [upperIncomingNormalError,
      upperIncomingNormal_eq_coordinateEval hlam data,
      upperReturnedNormal_eq_coordinateEval hlam data]
    have hbound := abs_sixNodeAffineCoefficientEval_sub_le
      (coordNext (N + n)).2.2 (coordReturn (N + n)).2.2
      (sigma (N + n + 1)) (sigmaReturn (N + n))
    apply hbound.trans
    have hroot := hrootAbsUpper (N + n)
    have hslope := hM _ (hN (N + n) (Nat.le_add_right N n))
    have hslope' : |(coordReturn (N + n)).2.2 1| ≤ M := by
      simpa [coordReturn, sixNodeExplicitFactorCoordinates] using hslope
    have hroot' : |sigma (N + n + 1)| + 1 ≤ R + 1 := by
      linarith
    exact add_le_add
      (mul_le_mul_of_nonneg_right hroot' dist_nonneg)
      (mul_le_mul_of_nonneg_right hslope' (abs_nonneg _))
  constructor
  · apply (summable_nat_add_iff N).1
    simpa [Nat.add_comm] using hlowerShift
  · apply (summable_nat_add_iff N).1
    simpa [Nat.add_comm] using hupperShift

/-- One nonnegative summable external sequence dominates both signed normal
errors.  This is the compact interface used when the pseudo-orbit normal
recurrences are fed to a summable-error convergence theorem. -/
theorem exists_summable_external_incomingNormalError
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    (hnext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightTransitionCompact lam delta energy)
    (hreturn : ∀ᶠ n in atTop,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightTransitionCompact lam delta energy)
    (hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn lam (w n))))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|)) :
    ∃ external : ℕ → ℝ,
      (∀ n, 0 ≤ external n) ∧ Summable external ∧
      (∀ n, |data.lowerIncomingNormalError n| ≤ external n) ∧
      ∀ n, |data.upperIncomingNormalError n| ≤ external n := by
  have hs :=
    data.summable_abs_incomingNormalErrors_of_eventually_transitionCompact
      hlam hdelta henergy hnext hreturn hdefect hrootRho hrootSigma
  refine ⟨fun n ↦ |data.lowerIncomingNormalError n| +
      |data.upperIncomingNormalError n|,
    fun n ↦ add_nonneg (abs_nonneg _) (abs_nonneg _),
    hs.1.add hs.2, ?_, ?_⟩
  · intro n
    exact le_add_of_nonneg_right (abs_nonneg _)
  · intro n
    exact le_add_of_nonneg_left (abs_nonneg _)

end SixNodePseudoOrbitFactorSequenceData

/-- The completion-level assembly: after one shift, the canonical
pseudo-orbit factor data supplied by
`exists_shifted_sixNodePseudoOrbitFactorSequenceData` has summable lower and
upper returned-versus-next incoming-normal errors.

All transition-compact and ambient pseudo-defect hypotheses of the generic
theorem are discharged from `ThreeStepCompletionData`; the two labelled-root
series are retained in the conclusion because they are also used by the
subsequent root-increment comparison. -/
theorem ThreeStepCompletionData.exists_shifted_sixNodePseudoOrbitFactorSequenceData_with_summableIncomingNormalErrors
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) :
    ∃ N : ℕ, ∃ rho sigma rhoReturn sigmaReturn : ℕ → ℝ,
      ∃ factorData : SixNodePseudoOrbitFactorSequenceData
        (orderedCompletionSpectrum hlam data hcard)
        (fun n ↦ orderedCompletionRetraction hlam data hcard (N + n))
        rho sigma rhoReturn sigmaReturn,
        Summable (fun n ↦ |rho (n + 1) - rhoReturn n|) ∧
        Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|) ∧
        Summable (fun n ↦ |factorData.lowerIncomingNormalError n|) ∧
        Summable (fun n ↦ |factorData.upperIncomingNormalError n|) := by
  obtain ⟨N, rho, sigma, rhoReturn, sigmaReturn, ⟨factorData⟩,
      hrootRho, hrootSigma⟩ :=
    data.exists_shifted_sixNodePseudoOrbitFactorSequenceData
      hlam hblock hnonzero hcard
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let w : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam data hcard
  let wTail : ℕ → Fin 6 → ℝ := fun n ↦ w (N + n)
  obtain ⟨delta, energy, hdelta, henergy, htransition⟩ :=
    data.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hcurrentTail : ∀ᶠ n in atTop,
      wTail n ∈ threeStepWeightTransitionCompact mu delta energy := by
    simpa [wTail, w, mu, Nat.add_comm] using
      (tendsto_add_atTop_nat N).eventually
        (htransition.mono fun _ hn ↦ hn.1)
  have hnext : ∀ᶠ n in atTop,
      wTail (n + 1) ∈
        threeStepWeightTransitionCompact mu delta energy := by
    simpa [Nat.add_comm] using
      (tendsto_add_atTop_nat 1).eventually hcurrentTail
  have hreturn : ∀ᶠ n in atTop,
      threeStepWeightReturn mu (wTail n) ∈
        threeStepWeightTransitionCompact mu delta energy := by
    simpa [wTail, w, mu, Nat.add_comm] using
      (tendsto_add_atTop_nat N).eventually
        (htransition.mono fun _ hn ↦ hn.2)
  have hdefect : Summable (fun n ↦
      dist (w (n + 1)) (threeStepWeightReturn mu (w n))) := by
    simpa only [w, mu] using
      data.ordered_retraction_pseudodefect_summable hlam hcard
  have hdefectTail : Summable (fun n ↦
      dist (wTail (n + 1))
        (threeStepWeightReturn mu (wTail n))) := by
    have hs := (summable_nat_add_iff N).2 hdefect
    simpa [wTail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
  have hnormal :=
    factorData.summable_abs_incomingNormalErrors_of_eventually_transitionCompact
      (lam := mu) (w := wTail) (rho := rho) (sigma := sigma)
      (rhoReturn := rhoReturn) (sigmaReturn := sigmaReturn)
      (orderedCompletionSpectrum_strictMono hlam data hcard).injective
      hdelta henergy hnext hreturn hdefectTail hrootRho hrootSigma
  exact ⟨N, rho, sigma, rhoReturn, sigmaReturn, factorData,
    hrootRho, hrootSigma, hnormal.1, hnormal.2⟩

end

end ProofProject

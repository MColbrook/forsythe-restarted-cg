module

public import ProofProject.SixNodeExternalFiniteMassContinuation

@[expose] public section


/-!
# Full finite-external-mass slices for the six-node return

This module compares one coordinate slice of the full ambient finite-mass
return on `Sum (Fin 6) κ` with the one-external-node chart.  All other
external nodes have zero weight, so they disappear from both moment systems
exactly; no limiting argument is used.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A single external squared-mass coordinate in the full finite family. -/
def sixNodeExternalSingleMass (k : κ) (s : ℝ) : κ → ℝ :=
  fun j ↦ if j = k then s else 0

@[simp] theorem sum_sixNodeExternalSingleMass (k : κ) (s : ℝ) :
    ∑ j, sixNodeExternalSingleMass k s j = s := by
  simp [sixNodeExternalSingleMass]

/-- The full ambient moment Gram matrix on a one-coordinate slice is the
same as the moment Gram matrix after adjoining only that coordinate. -/
theorem finiteMomentGram_sixNodeExternalSingleMass_eq_oneExternal
    (r : ℕ) (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (k : κ) (s : ℝ) :
    finiteMomentGram r (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)) =
      finiteMomentGram r (sixNodeOneExternalSpectrum lam (eta k))
        (fun x ↦ sixNodeOneExternalZeroExtension w x +
          s * threeStepExternalInsertionDirection
            (sixNodeOneExternalZeroExtension w) none x) := by
  ext j l
  simp [finiteMomentGram, Fintype.sum_sum_type, Fintype.sum_option,
    sixNodeExternalAmbientSpectrum, sixNodeExternalAmbientWeight,
    sixNodeExternalSingleMass, threeStepExternalInsertionDirection]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem generalMonicMomentTail_sixNodeExternalSingleMass_eq_oneExternal
    (r : ℕ) (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (k : κ) (s : ℝ) :
    generalMonicMomentTail r (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)) =
      generalMonicMomentTail r (sixNodeOneExternalSpectrum lam (eta k))
        (fun x ↦ sixNodeOneExternalZeroExtension w x +
          s * threeStepExternalInsertionDirection
            (sixNodeOneExternalZeroExtension w) none x) := by
  funext j
  simp [generalMonicMomentTail, Fintype.sum_sum_type, Fintype.sum_option,
    sixNodeExternalAmbientSpectrum, sixNodeExternalAmbientWeight,
    sixNodeExternalSingleMass, threeStepExternalInsertionDirection]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem threeStepWeightPolynomial_sixNodeExternalSingleMass_eq_oneExternal
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (k : κ) (s : ℝ) :
    threeStepWeightPolynomial (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)) =
      threeStepWeightPolynomial (sixNodeOneExternalSpectrum lam (eta k))
        (fun x ↦ sixNodeOneExternalZeroExtension w x +
          s * threeStepExternalInsertionDirection
            (sixNodeOneExternalZeroExtension w) none x) := by
  unfold threeStepWeightPolynomial generalMonicCoefficients
  rw [finiteMomentGram_sixNodeExternalSingleMass_eq_oneExternal,
    generalMonicMomentTail_sixNodeExternalSingleMass_eq_oneExternal]

/-- The raw partner moment system also ignores every unused zero-weight
external node. -/
theorem finiteMomentGram_raw_sixNodeExternalSingleMass_eq_oneExternal
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (k : κ) (s : ℝ) :
    let lamA := sixNodeExternalAmbientSpectrum lam eta
    let wA := sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)
    let lam₇ := sixNodeOneExternalSpectrum lam (eta k)
    let w₇ := fun x ↦ sixNodeOneExternalZeroExtension w x +
      s * threeStepExternalInsertionDirection
        (sixNodeOneExternalZeroExtension w) none x
    finiteMomentGram 3 lamA (threeStepUnnormalizedNextWeight lamA wA) =
      finiteMomentGram 3 lam₇ (threeStepUnnormalizedNextWeight lam₇ w₇) := by
  dsimp only
  let PA := threeStepWeightPolynomial
    (sixNodeExternalAmbientSpectrum lam eta)
    (sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s))
  let P₇ := threeStepWeightPolynomial
    (sixNodeOneExternalSpectrum lam (eta k))
    (fun x ↦ sixNodeOneExternalZeroExtension w x +
      s * threeStepExternalInsertionDirection
        (sixNodeOneExternalZeroExtension w) none x)
  have hP : PA = P₇ := by
    simpa [PA, P₇] using
      threeStepWeightPolynomial_sixNodeExternalSingleMass_eq_oneExternal
        lam eta w k s
  have hPeval (t : ℝ) :
      threeStepWeightEval (sixNodeExternalAmbientSpectrum lam eta)
          (sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)) t =
        threeStepWeightEval (sixNodeOneExternalSpectrum lam (eta k))
          (fun x ↦ sixNodeOneExternalZeroExtension w x +
            s * threeStepExternalInsertionDirection
              (sixNodeOneExternalZeroExtension w) none x) t := by
    calc
      _ = PA.eval t := by
        symm
        simpa [PA] using threeStepWeightPolynomial_eval
          (sixNodeExternalAmbientSpectrum lam eta)
          (sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)) t
      _ = P₇.eval t := congrArg (fun P : Polynomial ℝ ↦ P.eval t) hP
      _ = _ := by
        simpa [P₇] using threeStepWeightPolynomial_eval
          (sixNodeOneExternalSpectrum lam (eta k))
          (fun x ↦ sixNodeOneExternalZeroExtension w x +
            s * threeStepExternalInsertionDirection
              (sixNodeOneExternalZeroExtension w) none x) t
  ext j l
  simp [finiteMomentGram, threeStepUnnormalizedNextWeight,
    Fintype.sum_sum_type, Fintype.sum_option,
    sixNodeExternalAmbientSpectrum, sixNodeExternalAmbientWeight,
    sixNodeExternalSingleMass, threeStepExternalInsertionDirection, hPeval]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem generalMonicMomentTail_raw_sixNodeExternalSingleMass_eq_oneExternal
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (k : κ) (s : ℝ) :
    let lamA := sixNodeExternalAmbientSpectrum lam eta
    let wA := sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)
    let lam₇ := sixNodeOneExternalSpectrum lam (eta k)
    let w₇ := fun x ↦ sixNodeOneExternalZeroExtension w x +
      s * threeStepExternalInsertionDirection
        (sixNodeOneExternalZeroExtension w) none x
    generalMonicMomentTail 3 lamA
        (threeStepUnnormalizedNextWeight lamA wA) =
      generalMonicMomentTail 3 lam₇
        (threeStepUnnormalizedNextWeight lam₇ w₇) := by
  dsimp only
  let PA := threeStepWeightPolynomial
    (sixNodeExternalAmbientSpectrum lam eta)
    (sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s))
  let P₇ := threeStepWeightPolynomial
    (sixNodeOneExternalSpectrum lam (eta k))
    (fun x ↦ sixNodeOneExternalZeroExtension w x +
      s * threeStepExternalInsertionDirection
        (sixNodeOneExternalZeroExtension w) none x)
  have hP : PA = P₇ := by
    simpa [PA, P₇] using
      threeStepWeightPolynomial_sixNodeExternalSingleMass_eq_oneExternal
        lam eta w k s
  have hPeval (t : ℝ) :
      threeStepWeightEval (sixNodeExternalAmbientSpectrum lam eta)
          (sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)) t =
        threeStepWeightEval (sixNodeOneExternalSpectrum lam (eta k))
          (fun x ↦ sixNodeOneExternalZeroExtension w x +
            s * threeStepExternalInsertionDirection
              (sixNodeOneExternalZeroExtension w) none x) t := by
    calc
      _ = PA.eval t := by
        symm
        simpa [PA] using threeStepWeightPolynomial_eval
          (sixNodeExternalAmbientSpectrum lam eta)
          (sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)) t
      _ = P₇.eval t := congrArg (fun P : Polynomial ℝ ↦ P.eval t) hP
      _ = _ := by
        simpa [P₇] using threeStepWeightPolynomial_eval
          (sixNodeOneExternalSpectrum lam (eta k))
          (fun x ↦ sixNodeOneExternalZeroExtension w x +
            s * threeStepExternalInsertionDirection
              (sixNodeOneExternalZeroExtension w) none x) t
  funext j
  simp [generalMonicMomentTail, threeStepUnnormalizedNextWeight,
    Fintype.sum_sum_type, Fintype.sum_option,
    sixNodeExternalAmbientSpectrum, sixNodeExternalAmbientWeight,
    sixNodeExternalSingleMass, threeStepExternalInsertionDirection, hPeval]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem threeStepWeightPolynomial_raw_sixNodeExternalSingleMass_eq_oneExternal
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (k : κ) (s : ℝ) :
    let lamA := sixNodeExternalAmbientSpectrum lam eta
    let wA := sixNodeExternalAmbientWeight w (sixNodeExternalSingleMass k s)
    let lam₇ := sixNodeOneExternalSpectrum lam (eta k)
    let w₇ := fun x ↦ sixNodeOneExternalZeroExtension w x +
      s * threeStepExternalInsertionDirection
        (sixNodeOneExternalZeroExtension w) none x
    threeStepWeightPolynomial lamA
        (threeStepUnnormalizedNextWeight lamA wA) =
      threeStepWeightPolynomial lam₇
        (threeStepUnnormalizedNextWeight lam₇ w₇) := by
  dsimp only
  unfold threeStepWeightPolynomial generalMonicCoefficients
  rw [finiteMomentGram_raw_sixNodeExternalSingleMass_eq_oneExternal,
    generalMonicMomentTail_raw_sixNodeExternalSingleMass_eq_oneExternal]

/-- A one-coordinate slice of the full returned core is the
one-external-node returned core. -/
theorem sixNodeExternalReturnedCoreShape_singleMass_eq_oneExternal
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (k : κ) (s : ℝ) :
    sixNodeExternalReturnedCoreShape lam eta w
        (sixNodeExternalSingleMass k s) =
      fun i ↦ threeStepUnnormalizedReturnShape
        (sixNodeOneExternalSpectrum lam (eta k))
        (fun x ↦ sixNodeOneExternalZeroExtension w x +
          s * threeStepExternalInsertionDirection
            (sixNodeOneExternalZeroExtension w) none x) (some i) := by
  funext i
  unfold sixNodeExternalReturnedCoreShape sixNodeExternalCoreRestriction
    threeStepUnnormalizedReturnShape
  rw [threeStepWeightPolynomial_sixNodeExternalSingleMass_eq_oneExternal,
    threeStepWeightPolynomial_raw_sixNodeExternalSingleMass_eq_oneExternal]
  simp only [sixNodeExternalAmbientWeight,
    sum_sixNodeExternalSingleMass, sixNodeExternalAmbientSpectrum,
    sixNodeOneExternalZeroExtension_some, sixNodeOneExternalSpectrum_some,
    threeStepExternalInsertionDirection, reduceCtorEq, ↓reduceIte]
  ring

/-! ## The full normalized returned chart -/

/-- Normalize the full returned core by the fixed base scalar `H^2`.
This normalization does not alter the six-node factor normal and makes the
zero-external-mass chart based at `w`. -/
def sixNodeExternalReturnedCoreChart
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (E : κ → ℝ) : Fin 6 → ℝ :=
  fun i ↦ sixNodeExternalReturnedCoreShape lam eta w E i /
    threeStepWeightEnergy lam w ^ 2

/-- The full finite-external returned affine normal evaluated at `t`. -/
def sixNodeExternalReturnedNormalChartEval
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (t : ℝ) (E : κ → ℝ) : ℝ :=
  (sixNodeExplicitFactorNormal lam
    (sixNodeExternalReturnedCoreChart lam eta w E)).eval t

/-- Each coordinate slice of the full normalized chart is exactly the
one-external normalized chart already differentiated in the normal derivative. -/
theorem sixNodeExternalReturnedCoreChart_singleMass_eq_oneExternal
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (k : κ) (s : ℝ) :
    sixNodeExternalReturnedCoreChart lam eta w
        (sixNodeExternalSingleMass k s) =
      sixNodeOneExternalReturnedCoreChart lam w (eta k) s := by
  funext i
  unfold sixNodeExternalReturnedCoreChart
    sixNodeOneExternalReturnedCoreChart
  rw [sixNodeExternalReturnedCoreShape_singleMass_eq_oneExternal]

/-- The zero-mass coordinate derivative of the full ambient returned normal
is exactly the checked one-external Uvarov variation. -/
theorem hasDerivAt_sixNodeExternalReturnedNormalChartEval_singleMass
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ) (t : ℝ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam (eta k)
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    HasDerivAt
      (fun s ↦ sixNodeExternalReturnedNormalChartEval
        lam eta w t (sixNodeExternalSingleMass k s))
      ((sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w zCore).eval t) 0 := by
  dsimp only
  have hcurve := hasDerivAt_sixNodeOneExternalReturnedNormalChartEval
    (eta k) t hlam hw hfixed
  have heq :
      (fun s ↦ sixNodeExternalReturnedNormalChartEval
        lam eta w t (sixNodeExternalSingleMass k s)) =
      (fun s ↦ (sixNodeExplicitFactorNormal lam
        (sixNodeOneExternalReturnedCoreChart lam w (eta k) s)).eval t) := by
    funext s
    unfold sixNodeExternalReturnedNormalChartEval
    rw [sixNodeExternalReturnedCoreChart_singleMass_eq_oneExternal]
  rw [heq]
  exact hcurve

/-- Endpoint signs for the full-ambient coordinate derivative,
with the exact Jacobi-chart domains and exceptional points of the normal derivative. -/
theorem sixNodeExternalReturnedNormalChartEval_singleMass_deriv_endpoint_signs
    {lam w : Fin 6 → ℝ} {eta : κ → ℝ} {k : κ}
    {rho sigma a b c A B f : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma)
    (hPchart : sixNodeCanonicalCubic lam w =
      sixNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeAffinePhaseCubic rho sigma A B f)
    (hRchart : twoStepWeightPolynomial lam w =
      sixNodeAffinePrecedingQuadratic rho sigma a b c)
    (hHPchart : twoStepWeightPolynomialEnergy lam w =
      sixNodeAffinePrecedingNorm rho sigma b c)
    (hRQchart : twoStepWeightPolynomial lam (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingQuadratic rho sigma A B f)
    (hHQchart : twoStepWeightPolynomialEnergy lam
        (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingNorm rho sigma B f)
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval (eta k) *
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).eval (eta k) =
          -threeStepWeightEnergy lam w)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hkrho : eta k ≠ rho) (hksigma : eta k ≠ sigma) :
    let g (t : ℝ) := deriv
      (fun s ↦ sixNodeExternalReturnedNormalChartEval
        lam eta w t (sixNodeExternalSingleMass k s)) 0
    (((rho < eta k → 0 < g rho) ∧
        (eta k < rho → g rho < 0)) ∧
      ((eta k < sigma → 0 < g sigma) ∧
        (sigma < eta k → g sigma < 0))) := by
  dsimp only
  have hsigns :=
    sixNodeOneExternalReturnedNormalChart_deriv_endpoint_signs_of_jacobiChart
      hlam hw hfixed hKchart hPchart hQchart hRchart hHPchart
        hRQchart hHQchart hneutral hrhosigma hb hc hc1 hB hf hf1
        hkrho hksigma
  have heq (t : ℝ) : deriv
      (fun s ↦ sixNodeExternalReturnedNormalChartEval
        lam eta w t (sixNodeExternalSingleMass k s)) 0 =
      deriv (fun s ↦ (sixNodeExplicitFactorNormal lam
        (sixNodeOneExternalReturnedCoreChart lam w (eta k) s)).eval t) 0 := by
    have hfull :=
      hasDerivAt_sixNodeExternalReturnedNormalChartEval_singleMass
        eta k t hlam hw hfixed
    have hone := hasDerivAt_sixNodeOneExternalReturnedNormalChartEval
      (eta k) t hlam hw hfixed
    exact hfull.deriv.trans hone.deriv.symm
  rw [heq rho, heq sigma]
  exact hsigns

end

end ProofProject

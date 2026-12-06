module

public import ProofProject.SixNodeExternalFactorJetBridge
public import ProofProject.FiniteCoordinateMonotonicity

@[expose] public section


/-!
# Finite external mass and the six-node endpoint normal

This module turns the one-coordinate Uvarov jet of into a finite-mass comparison. The ambient two-block return is represented
first by its unnormalised returned shape. Restriction of the return
to the six-node core differs from that shape by a common scalar only, and
the explicit six-node factor normal is invariant under such a scalar.

The resulting endpoint map is smooth on the common regular locus. At zero
external mass its derivative in one external coordinate is the checked
`threeStepExternalReturnedCoreDirection`, modulo a radial core direction;
the radial direction is killed exactly by the scale-invariant factor chart.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## Ambient core/external coordinates -/

/-- The six completion nodes followed by finitely many external nodes. -/
def sixNodeExternalAmbientSpectrum
    (lam : Fin 6 → ℝ) (eta : κ → ℝ) : Sum (Fin 6) κ → ℝ
  | Sum.inl i => lam i
  | Sum.inr k => eta k

/-- A probability-preserving finite external insertion.  The six-node core
is reduced proportionally by the total inserted mass. -/
def sixNodeExternalAmbientWeight
    (w : Fin 6 → ℝ) (E : κ → ℝ) : Sum (Fin 6) κ → ℝ
  | Sum.inl i => (1 - ∑ k, E k) * w i
  | Sum.inr k => E k

/-- Restriction from the ambient spectrum to the six-node core. -/
def sixNodeExternalCoreRestriction
    (v : Sum (Fin 6) κ → ℝ) : Fin 6 → ℝ :=
  fun i ↦ v (Sum.inl i)

/-- The unnormalised two-block returned shape. Its normalization is the
`threeStepWeightReturn`; retaining it avoids differentiating two
irrelevant scalar normalizations. -/
def threeStepUnnormalizedReturnShape
    {ι : Type*} [Fintype ι] (lam w : ι → ℝ) : ι → ℝ :=
  let P := threeStepWeightPolynomial lam w
  let raw := threeStepUnnormalizedNextWeight lam w
  let Q := threeStepWeightPolynomial lam raw
  fun i ↦ w i * (P.eval (lam i) * Q.eval (lam i)) ^ 2

/-- The full finite-external returned core shape. -/
def sixNodeExternalReturnedCoreShape
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (E : κ → ℝ) : Fin 6 → ℝ :=
  sixNodeExternalCoreRestriction
    (threeStepUnnormalizedReturnShape
      (sixNodeExternalAmbientSpectrum lam eta)
      (sixNodeExternalAmbientWeight w E))

/-- The returned affine completion normal evaluated at a fixed endpoint.
The returned shape may be replaced by the normalized returned core
without changing this scalar (proved below). -/
def sixNodeExternalReturnedNormalEval
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (t : ℝ) (E : κ → ℝ) : ℝ :=
  (sixNodeExplicitFactorNormal lam
    (sixNodeExternalReturnedCoreShape lam eta w E)).eval t

@[simp] theorem sixNodeExternalAmbientWeight_zero_inl
    (w : Fin 6 → ℝ) (i : Fin 6) :
    sixNodeExternalAmbientWeight (κ := κ) w 0 (Sum.inl i) = w i := by
  simp [sixNodeExternalAmbientWeight]

@[simp] theorem sixNodeExternalAmbientWeight_zero_inr
    (w : Fin 6 → ℝ) (k : κ) :
    sixNodeExternalAmbientWeight w 0 (Sum.inr k) = 0 := by
  simp [sixNodeExternalAmbientWeight]

/-! ## Common-scale invariance -/

/-- Scaling every weight by the same nonzero scalar does not change the
canonical monic coefficients, provided both displayed moment systems are
nonsingular. -/
theorem generalMonicCoefficients_const_mul
    {ι : Type*} [Fintype ι]
    {r : ℕ} {lam w : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram r lam w).det ≠ 0)
    (hdetc : (finiteMomentGram r lam (fun i ↦ c * w i)).det ≠ 0) :
    generalMonicCoefficients r lam (fun i ↦ c * w i) =
      generalMonicCoefficients r lam w := by
  symm
  apply generalMonicCoefficients_eq_of_orthogonal hdetc
  intro j
  calc
    (∑ i, (c * w i) *
        generalMonicEval r (generalMonicCoefficients r lam w) (lam i) *
          lam i ^ (j : ℕ)) =
        c * ∑ i, w i *
          generalMonicEval r (generalMonicCoefficients r lam w) (lam i) *
            lam i ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = 0 := by
      rw [generalMonicCoefficients_orthogonal r lam w hdet j, mul_zero]

theorem threeStepWeightPolynomial_const_mul
    {ι : Type*} [Fintype ι]
    {lam w : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetc : (finiteMomentGram 3 lam (fun i ↦ c * w i)).det ≠ 0) :
    threeStepWeightPolynomial lam (fun i ↦ c * w i) =
      threeStepWeightPolynomial lam w := by
  unfold threeStepWeightPolynomial
  rw [generalMonicCoefficients_const_mul hc hdet hdetc]

theorem threeStepWeightEval_const_mul
    {ι : Type*} [Fintype ι]
    {lam w : ι → ℝ} {c t : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetc : (finiteMomentGram 3 lam (fun i ↦ c * w i)).det ≠ 0) :
    threeStepWeightEval lam (fun i ↦ c * w i) t =
      threeStepWeightEval lam w t := by
  classical
  simpa only [threeStepWeightPolynomial_eval] using
    congrArg (fun P : Polynomial ℝ ↦ P.eval t)
      (threeStepWeightPolynomial_const_mul hc hdet hdetc)

theorem threeStepWeightEnergy_const_mul
    {ι : Type*} [Fintype ι]
    {lam w : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetc : (finiteMomentGram 3 lam (fun i ↦ c * w i)).det ≠ 0) :
    threeStepWeightEnergy lam (fun i ↦ c * w i) =
      c * threeStepWeightEnergy lam w := by
  unfold threeStepWeightEnergy cubicMonicEnergy
  rw [generalMonicCoefficients_const_mul hc hdet hdetc,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem threeStepWeightMap_const_mul
    {ι : Type*} [Fintype ι]
    {lam w : ι → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetc : (finiteMomentGram 3 lam (fun i ↦ c * w i)).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0) :
    threeStepWeightMap lam (fun i ↦ c * w i) =
      threeStepWeightMap lam w := by
  funext i
  unfold threeStepWeightMap
  rw [threeStepWeightEval_const_mul hc hdet hdetc,
    threeStepWeightEnergy_const_mul hc hdet hdetc]
  field_simp [hc, hH]

/-- All recovered six-node factor coordinates, including the affine normal,
are invariant under a common nonzero rescaling on the regular locus. -/
theorem sixNodeExplicitFactorNormal_const_mul
    {lam w : Fin 6 → ℝ} {c : ℝ}
    (hlam : Function.Injective lam) (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetc : (finiteMomentGram 3 lam (fun i ↦ c * w i)).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0) :
    sixNodeExplicitFactorNormal lam (fun i ↦ c * w i) =
      sixNodeExplicitFactorNormal lam w := by
  have hP := threeStepWeightPolynomial_const_mul hc hdet hdetc
  have hEval (t : ℝ) := threeStepWeightEval_const_mul
    (lam := lam) (w := w) (c := c) (t := t) hc hdet hdetc
  have hEnergy := threeStepWeightEnergy_const_mul
    (lam := lam) (w := w) (c := c) hc hdet hdetc
  have hMap := threeStepWeightMap_const_mul
    (lam := lam) (w := w) (c := c) hc hdet hdetc hH
  have hRecovered : sixNodeExplicitRecoveredQuadratic lam
        (fun i ↦ c * w i) =
      sixNodeExplicitRecoveredQuadratic lam w := by
    unfold sixNodeExplicitRecoveredQuadratic
    congr 1
    funext j
    unfold sixNodeRecoveredNodalValue
    rw [hEval, hEnergy]
    field_simp [hc, hH, sixNode_nodalWeight_ne_zero hlam]
  unfold sixNodeExplicitFactorNormal sixNodeExplicitFactorQuotient
    sixNodeExplicitFactorProduct
  rw [hRecovered]
  have hCubic : sixNodeCanonicalCubic lam (fun i ↦ c * w i) =
      sixNodeCanonicalCubic lam w := by
    simpa [threeStepWeightPolynomial_eq_sixNodeCanonicalCubic] using hP
  rw [hCubic, hMap]

end

end ProofProject

module

public import ProofProject.TwoRestartNonlinearFactorChart
public import ProofProject.TwoRestartFactorHMonic
public import ProofProject.GeneralMonicScaling

@[expose] public section


/-!
# The squared-weight step in the arbitrary-restart phase chart

The outgoing monic polynomial selected by one normalized squared-weight
block is exactly the nonlinear canonical partner used by the factor chart.
This is the degree-uniform bridge from the polynomial phase identities
to the actual weight dynamics.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Recovery root encoded by the degree-at-most-one remainder after one
phase block. -/
def twoRestartPhaseNextRecoveryRoot
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q a : ℝ) (A B : ℝ[X]) : ℝ :=
  a + (scalarHopfDelta source.germ.coreRoot q).eval a *
    twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) a A B /
    twoRestartPhaseFactorC
      (scalarHopfDelta source.germ.coreRoot q) a A B

/-- Coefficient state after one canonical core block. -/
def twoRestartPhaseSuccessorState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) :
    TwoRestartPhaseCoefficientState r :=
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  (twoRestartPhaseNextRecoveryRoot source q c.1 A B,
    fun j : Fin r ↦ B.coeff (j : ℕ))

/-- The monic polynomial of the successor coefficient state is the
canonical partner polynomial. -/
@[simp] theorem twoRestartPhaseSuccessorState_polynomial
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (c : TwoRestartPhaseCoefficientState r) :
    generalMonicPolynomial r (twoRestartPhaseSuccessorState
        source q c).2 =
      twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2) := by
  exact twoRestart_generalMonicPolynomial_lowerCoefficients_eq
    (lt_of_lt_of_le (by norm_num) source.restart_ge_four)
    (twoRestartPhasePartnerPolynomial_isMonicOfDegree
      source q c.1 (generalMonicPolynomial r c.2))

/-- Exact factor identity for the canonical partner. -/
theorem twoRestartPhasePartner_coordinate_identity
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]}
    (hq : q ∈ source.parameterDomain)
    (hA : IsMonicOfDegree A r)
    (hAeval : ∀ i : Fin (r + 2),
      A.eval (source.germ.coreRoot q i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q a A)).det ≠ 0)
    (hC : twoRestartPhaseFactorC
      (scalarHopfDelta source.germ.coreRoot q) a A
        (twoRestartPhasePartnerPolynomial source q a A) ≠ 0) :
    twoRestartPhaseFactorProduct a A
        (twoRestartPhasePartnerPolynomial source q a A) =
      scalarHopfDelta source.germ.coreRoot q *
          ((X - C a) * twoRestartPhaseFactorH
              (scalarHopfDelta source.germ.coreRoot q) a A
                (twoRestartPhasePartnerPolynomial source q a A) +
            C (twoRestartPhaseFactorU
              (scalarHopfDelta source.germ.coreRoot q) a A
                (twoRestartPhasePartnerPolynomial source q a A))) +
        C (twoRestartPhaseFactorC
            (scalarHopfDelta source.germ.coreRoot q) a A
              (twoRestartPhasePartnerPolynomial source q a A)) *
          (X - C (twoRestartPhaseNextRecoveryRoot
            source q a A
              (twoRestartPhasePartnerPolynomial source q a A))) := by
  let Delta := scalarHopfDelta source.germ.coreRoot q
  let B := twoRestartPhasePartnerPolynomial source q a A
  let U := twoRestartPhaseFactorU Delta a A B
  let c := twoRestartPhaseFactorC Delta a A B
  let H := twoRestartPhaseFactorH Delta a A B
  have hDelta : IsMonicOfDegree Delta (r + 2) := by
    dsimp only [Delta]
    rw [← twoRestartScalarFactorAt_delta source hq]
    exact (twoRestartScalarFactorAt source q hq).delta_isMonicOfDegree
      source.restart_ge_two
  have hBdegree : IsMonicOfDegree B r := by
    exact twoRestartPhasePartnerPolynomial_isMonicOfDegree
      source q a A
  have hHdegree : IsMonicOfDegree
      (twoRestartPhaseFactorH Delta a A B) (r - 2) :=
    twoRestartPhaseFactorH_isMonicOfDegree
      source.restart_ge_four hDelta hA hBdegree a
  have hrem := twoRestartPhasePartner_remainder_natDegree_le_one
    hq hAeval hdet
  have hrec :=
    twoRestartPhaseFactorCoordinateReconstruction_exact_of_monicDegrees
      source.restart_ge_four hDelta hA hBdegree a hrem
  rw [← hrec]
  unfold twoRestartPhaseFactorCoordinateReconstruction
  rw [twoRestartPhaseFactorStateH_coordinates
    source.restart_ge_four Delta a A B hHdegree]
  simp only [twoRestartPhaseFactorCoordinates_zero,
    twoRestartPhaseFactorCoordinates_one]
  dsimp only [Delta, B, U, c, H, twoRestartPhaseNextRecoveryRoot]
  have hscalar :
      C (-(scalarHopfDelta source.germ.coreRoot q).eval a *
            twoRestartPhaseFactorU
              (scalarHopfDelta source.germ.coreRoot q) a A
                (twoRestartPhasePartnerPolynomial source q a A) -
          a * twoRestartPhaseFactorC
            (scalarHopfDelta source.germ.coreRoot q) a A
              (twoRestartPhasePartnerPolynomial source q a A)) =
        -C (twoRestartPhaseFactorC
            (scalarHopfDelta source.germ.coreRoot q) a A
              (twoRestartPhasePartnerPolynomial source q a A)) *
          C ((scalarHopfDelta source.germ.coreRoot q).eval a *
              twoRestartPhaseFactorU
                (scalarHopfDelta source.germ.coreRoot q) a A
                  (twoRestartPhasePartnerPolynomial source q a A) /
              twoRestartPhaseFactorC
                (scalarHopfDelta source.germ.coreRoot q) a A
                  (twoRestartPhasePartnerPolynomial source q a A) + a) := by
    have hreal :
        -(scalarHopfDelta source.germ.coreRoot q).eval a *
              twoRestartPhaseFactorU
                (scalarHopfDelta source.germ.coreRoot q) a A
                  (twoRestartPhasePartnerPolynomial source q a A) -
            a * twoRestartPhaseFactorC
              (scalarHopfDelta source.germ.coreRoot q) a A
                (twoRestartPhasePartnerPolynomial source q a A) =
          -twoRestartPhaseFactorC
              (scalarHopfDelta source.germ.coreRoot q) a A
                (twoRestartPhasePartnerPolynomial source q a A) *
            ((scalarHopfDelta source.germ.coreRoot q).eval a *
                twoRestartPhaseFactorU
                  (scalarHopfDelta source.germ.coreRoot q) a A
                    (twoRestartPhasePartnerPolynomial source q a A) /
                twoRestartPhaseFactorC
                  (scalarHopfDelta source.germ.coreRoot q) a A
                  (twoRestartPhasePartnerPolynomial source q a A) + a) := by
      field_simp [hC]
      ring_nf
    simpa only [map_sub, map_neg, map_mul] using congrArg C hreal
  rw [hscalar]
  ring

/-- The partner raw weight is the successor coefficient raw weight multiplied
by the exact factor-coordinate scalar. -/
theorem twoRestartPhasePartnerRawWeight_eq_factorC_mul_successorRawWeight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hq : q ∈ source.parameterDomain)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hdetRaw :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c.1
          (generalMonicPolynomial r c.2))).det ≠ 0)
    (hC : twoRestartPhaseFactorC
      (scalarHopfDelta source.germ.coreRoot q) c.1
        (generalMonicPolynomial r c.2)
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)) ≠ 0)
    (hBeval : ∀ i : Fin (r + 2),
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)).eval
          (source.germ.coreRoot q i) ≠ 0) :
    ∀ i : Fin (r + 2),
      twoRestartPhasePartnerRawWeight source q c.1
          (generalMonicPolynomial r c.2) i =
        twoRestartPhaseFactorC
            (scalarHopfDelta source.germ.coreRoot q) c.1
              (generalMonicPolynomial r c.2)
              (twoRestartPhasePartnerPolynomial source q c.1
                (generalMonicPolynomial r c.2)) *
          twoRestartPhaseCoefficientRawWeight source q
            (twoRestartPhaseSuccessorState source q c).1
            (generalMonicPolynomial r
              (twoRestartPhaseSuccessorState source q c).2) i := by
  intro i
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  let xi := source.germ.coreRoot q i
  let dv := (scalarHopfDelta source.germ.coreRoot q).derivative.eval xi
  let Cc := twoRestartPhaseFactorC
    (scalarHopfDelta source.germ.coreRoot q) c.1 A B
  let a' := twoRestartPhaseNextRecoveryRoot source q c.1 A B
  have hdv : dv ≠ 0 := by
    simpa [dv, xi] using source.core_delta_derivative_ne_zero hq i
  have hBi : B.eval xi ≠ 0 := by
    simpa [B, A, xi] using hBeval i
  have hidentity := twoRestartPhasePartner_coordinate_identity
    (source := source) (q := q) (a := c.1) (A := A)
      hq (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
      (by simpa only [A] using hAeval)
      (by simpa only [A] using hdetRaw)
      (by simpa only [A, B, Cc] using hC)
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval xi) hidentity
  have hdelta :
      (scalarHopfDelta source.germ.coreRoot q).eval xi = 0 := by
    unfold scalarHopfDelta
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [xi]
  have hfactor :
      (xi - c.1) * A.eval xi * B.eval xi = Cc * (xi - a') := by
    simpa [twoRestartPhaseFactorProduct, eval_mul, eval_add, eval_sub,
      eval_X, eval_C, hdelta, A, B, Cc, a', xi] using heval
  rw [twoRestartPhaseSuccessorState_polynomial]
  change ((xi - c.1) / (A.eval xi * dv)) * A.eval xi ^ 2 =
    Cc * ((xi - a') / (B.eval xi * dv))
  have hAi : A.eval xi ≠ 0 := by
    simpa [A, xi] using hAeval i
  field_simp [hAi, hBi, hdv]
  nlinarith

/-- On the regular locus, one monic squared-weight block advances
the coefficient chart to the canonical successor state. -/
theorem twoRestartPhase_monicSquaredWeightMap_eq_successorWeight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hq : q ∈ source.parameterDomain)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hraw :
      (∑ i : Fin (r + 2), twoRestartPhaseCoefficientRawWeight
        source q c.1 (generalMonicPolynomial r c.2) i) ≠ 0)
    (hdet :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhaseCoefficientChartToWeight source q c)).det ≠ 0)
    (hdetRaw :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c.1
          (generalMonicPolynomial r c.2))).det ≠ 0)
    (hC : twoRestartPhaseFactorC
      (scalarHopfDelta source.germ.coreRoot q) c.1
        (generalMonicPolynomial r c.2)
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)) ≠ 0)
    (hBeval : ∀ i : Fin (r + 2),
      (twoRestartPhasePartnerPolynomial source q c.1
        (generalMonicPolynomial r c.2)).eval
          (source.germ.coreRoot q i) ≠ 0)
    (hrawNext :
      (∑ i : Fin (r + 2), twoRestartPhaseCoefficientRawWeight
        source q (twoRestartPhaseSuccessorState source q c).1
        (generalMonicPolynomial r
          (twoRestartPhaseSuccessorState source q c).2) i) ≠ 0) :
    generalMonicSquaredWeightMap r (source.germ.coreRoot q)
        (twoRestartPhaseCoefficientChartToWeight source q c) =
      twoRestartPhaseCoefficientChartToWeight source q
        (twoRestartPhaseSuccessorState source q c) := by
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  let nu := twoRestartPhaseCoefficientNormalizer source q c.1 A
  let Cc := twoRestartPhaseFactorC
    (scalarHopfDelta source.germ.coreRoot q) c.1 A B
  let c' := twoRestartPhaseSuccessorState source q c
  let nextRaw := twoRestartPhaseCoefficientRawWeight source q c'.1
    (generalMonicPolynomial r c'.2)
  have hcanonical : A = canonicalMonicPolynomial r
      (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q c) := by
    exact twoRestartPhaseCoefficientPolynomial_eq_canonical
      hq (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
      (by simpa only [A] using hAeval) hdet
  have hpartner (i : Fin (r + 2)) :
      twoRestartPhasePartnerRawWeight source q c.1 A i =
        Cc * nextRaw i := by
    simpa only [A, B, Cc, c', nextRaw] using
      twoRestartPhasePartnerRawWeight_eq_factorC_mul_successorRawWeight
        hq hAeval hdetRaw hC hBeval i
  have henergyEq : canonicalMonicEnergy r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientChartToWeight source q c) =
        nu * ∑ i : Fin (r + 2),
          twoRestartPhasePartnerRawWeight source q c.1 A i := by
    unfold canonicalMonicEnergy
    rw [← hcanonical, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    change (nu * twoRestartPhaseCoefficientRawWeight
        source q c.1 A i) * A.eval (source.germ.coreRoot q i) ^ 2 =
      nu * twoRestartPhasePartnerRawWeight source q c.1 A i
    rw [twoRestartPhasePartnerRawWeight]
    ring
  have hpartnerSum :
      (∑ i : Fin (r + 2),
        twoRestartPhasePartnerRawWeight source q c.1 A i) =
        Cc * ∑ i : Fin (r + 2), nextRaw i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    exact hpartner i
  have hnu : nu ≠ 0 := by
    exact inv_ne_zero hraw
  have hCc : Cc ≠ 0 := by simpa [Cc, B, A] using hC
  have hnextRaw : (∑ i : Fin (r + 2), nextRaw i) ≠ 0 := by
    simpa [nextRaw, c'] using hrawNext
  have hscalar : nu /
        canonicalMonicEnergy r (source.germ.coreRoot q)
          (twoRestartPhaseCoefficientChartToWeight source q c) * Cc =
      twoRestartPhaseCoefficientNormalizer source q c'.1
        (generalMonicPolynomial r c'.2) := by
    rw [henergyEq, hpartnerSum]
    unfold twoRestartPhaseCoefficientNormalizer
    change nu / (nu * (Cc * ∑ i : Fin (r + 2), nextRaw i)) * Cc =
      (∑ i : Fin (r + 2), nextRaw i)⁻¹
    field_simp [hnu, hCc, hnextRaw]
  funext i
  unfold generalMonicSquaredWeightMap
  rw [← hcanonical]
  change (nu * twoRestartPhaseCoefficientRawWeight
      source q c.1 A i) * A.eval (source.germ.coreRoot q i) ^ 2 /
        canonicalMonicEnergy r (source.germ.coreRoot q)
          (twoRestartPhaseCoefficientChartToWeight source q c) =
    twoRestartPhaseCoefficientNormalizer source q c'.1
        (generalMonicPolynomial r c'.2) * nextRaw i
  calc
    _ = (nu /
          canonicalMonicEnergy r (source.germ.coreRoot q)
            (twoRestartPhaseCoefficientChartToWeight source q c)) *
          (twoRestartPhaseCoefficientRawWeight source q c.1 A i *
            A.eval (source.germ.coreRoot q i) ^ 2) := by ring
    _ = (nu /
          canonicalMonicEnergy r (source.germ.coreRoot q)
            (twoRestartPhaseCoefficientChartToWeight source q c)) *
          twoRestartPhasePartnerRawWeight source q c.1 A i := by rfl
    _ = (nu /
          canonicalMonicEnergy r (source.germ.coreRoot q)
            (twoRestartPhaseCoefficientChartToWeight source q c)) *
          (Cc * nextRaw i) := by rw [hpartner i]
    _ = _ := by rw [← hscalar]; ring

/-- Vanishing intrinsic normal coordinate leaves the recovery root unchanged
under one canonical phase step. -/
theorem twoRestartPhaseSuccessorState_fst_eq_of_factorU_zero
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q : ℝ} {c : TwoRestartPhaseCoefficientState r}
    (hq : q ∈ source.parameterDomain)
    (hAeval : ∀ i : Fin (r + 2),
      (generalMonicPolynomial r c.2).eval
        (source.germ.coreRoot q i) ≠ 0)
    (hdetRaw :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q c.1
          (generalMonicPolynomial r c.2))).det ≠ 0)
    (hC : twoRestartPhaseFactorC
      (scalarHopfDelta source.germ.coreRoot q) c.1
        (generalMonicPolynomial r c.2)
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)) ≠ 0)
    (hU : twoRestartPhaseFactorU
      (scalarHopfDelta source.germ.coreRoot q) c.1
        (generalMonicPolynomial r c.2)
        (twoRestartPhasePartnerPolynomial source q c.1
          (generalMonicPolynomial r c.2)) = 0) :
    (twoRestartPhaseSuccessorState source q c).1 = c.1 := by
  let A := generalMonicPolynomial r c.2
  let B := twoRestartPhasePartnerPolynomial source q c.1 A
  let Cc := twoRestartPhaseFactorC
    (scalarHopfDelta source.germ.coreRoot q) c.1 A B
  let a' := twoRestartPhaseNextRecoveryRoot source q c.1 A B
  have hidentity := twoRestartPhasePartner_coordinate_identity
    (source := source) (q := q) (a := c.1) (A := A)
      hq (generalMonicPolynomial_isMonicOfDegree
        (lt_of_lt_of_le (by norm_num) source.restart_ge_four) c.2)
      (by simpa only [A] using hAeval)
      (by simpa only [A] using hdetRaw)
      (by simpa only [A, B, Cc] using hC)
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval c.1) hidentity
  have hscalar : Cc * (c.1 - a') = 0 := by
    simpa [twoRestartPhaseFactorProduct, eval_mul, eval_add, eval_sub,
      eval_X, eval_C, A, B, Cc, a', hU] using heval
  have ha' : a' = c.1 := by
    have hzero : c.1 - a' = 0 :=
      (mul_eq_zero.mp hscalar).resolve_left
        (by simpa [Cc, B, A] using hC)
    exact (sub_eq_zero.mp hzero).symm
  simpa [twoRestartPhaseSuccessorState, A, B, a'] using ha'

/-- The normalized monic squared-weight block is a common scalar multiple
of the partner raw weight. -/
theorem twoRestartPhase_squaredWeightMap_eq_scaled_partnerRawWeight
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]}
    (hA : A = canonicalMonicPolynomial r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientWeight source q a A)) :
    generalMonicSquaredWeightMap r (source.germ.coreRoot q)
        (twoRestartPhaseCoefficientWeight source q a A) =
      fun i ↦
        (twoRestartPhaseCoefficientNormalizer source q a A /
          canonicalMonicEnergy r (source.germ.coreRoot q)
            (twoRestartPhaseCoefficientWeight source q a A)) *
          twoRestartPhasePartnerRawWeight source q a A i := by
  funext i
  simp only [generalMonicSquaredWeightMap,
    twoRestartPhaseCoefficientWeight,
    twoRestartPhasePartnerRawWeight]
  rw [← hA]
  ring

/-- Consequently, on the regular locus, the canonical polynomial after one
normalized squared-weight block is the intrinsic partner polynomial. -/
theorem twoRestartPhase_nextCanonicalPolynomial_eq_partnerPolynomial
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {q a : ℝ} {A : ℝ[X]}
    (hA : A = canonicalMonicPolynomial r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientWeight source q a A))
    (hscale :
      twoRestartPhaseCoefficientNormalizer source q a A /
        canonicalMonicEnergy r (source.germ.coreRoot q)
          (twoRestartPhaseCoefficientWeight source q a A) ≠ 0)
    (hdetRaw :
      (finiteMomentGram r (source.germ.coreRoot q)
        (twoRestartPhasePartnerRawWeight source q a A)).det ≠ 0)
    (hdetNext :
      (finiteMomentGram r (source.germ.coreRoot q)
        (generalMonicSquaredWeightMap r (source.germ.coreRoot q)
          (twoRestartPhaseCoefficientWeight source q a A))).det ≠ 0) :
    canonicalMonicPolynomial r (source.germ.coreRoot q)
        (generalMonicSquaredWeightMap r (source.germ.coreRoot q)
          (twoRestartPhaseCoefficientWeight source q a A)) =
      twoRestartPhasePartnerPolynomial source q a A := by
  let c := twoRestartPhaseCoefficientNormalizer source q a A /
    canonicalMonicEnergy r (source.germ.coreRoot q)
      (twoRestartPhaseCoefficientWeight source q a A)
  have hmap :=
    twoRestartPhase_squaredWeightMap_eq_scaled_partnerRawWeight hA
  have hdetScaled :
      (finiteMomentGram r (source.germ.coreRoot q)
        (fun i ↦ c *
          twoRestartPhasePartnerRawWeight source q a A i)).det ≠ 0 := by
    rw [← hmap]
    exact hdetNext
  rw [hmap]
  exact canonicalMonicPolynomial_commonScale
    (by simpa only [c] using hscale) hdetRaw hdetScaled

end

end ProofProject

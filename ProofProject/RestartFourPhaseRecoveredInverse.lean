module

public import ProofProject.DegreeFourSixNodeRecoveredCoordinates

@[expose] public section


/-!
# Explicit inverse to the restart-four coefficient chart

The six-node fourth and fifth moments recover the scalar factor in the affine nodal identity. On the coefficient chart they recover exactly its normalizer and
its input recovery root. Thus the inverse chart is given by finite sums and
one scalar division; no second inverse-function theorem is needed.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- Pointwise cancellation in the affine nodal identity, expressed with the intrinsic nodal
weight. -/
theorem restartFourPhaseCoefficientWeight_mul_eval_eq_normalizer_nodal
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hAeval : ∀ i : Fin 6, A.eval (restartFourCoreRoot d q i) ≠ 0)
    (i : Fin 6) :
    restartFourPhaseCoefficientWeight d q a A i *
        A.eval (restartFourCoreRoot d q i) =
      restartFourPhaseCoefficientNormalizer d q a A *
        sixNodeNodalWeight (restartFourCoreRoot d q) i *
          (restartFourCoreRoot d q i - a) := by
  have hnodal :
      sixNodeNodalWeight (restartFourCoreRoot d q) i =
        ((restartFourDelta d q).derivative.eval
          (restartFourCoreRoot d q i))⁻¹ := by
    simpa [sixNodeNodalWeight, restartFourDelta, Lagrange.nodal] using
      (Lagrange.nodalWeight_eq_eval_derivative_nodal
        (s := (Finset.univ : Finset (Fin 6)))
        (v := restartFourCoreRoot d q) (Finset.mem_univ i))
  rw [restartFourPhaseCoefficientWeight,
    restartFourPhaseCoefficientRawWeight, hnodal]
  simp only [div_eq_mul_inv, mul_inv_rev]
  let nu := restartFourPhaseCoefficientNormalizer d q a A
  let xi := restartFourCoreRoot d q i
  let av := A.eval xi
  let dv := (restartFourDelta d q).derivative.eval xi
  have hav : av ≠ 0 := by simpa [av, xi] using hAeval i
  change nu * ((xi - a) * (dv⁻¹ * av⁻¹)) * av =
    nu * dv⁻¹ * (xi - a)
  calc
    nu * ((xi - a) * (dv⁻¹ * av⁻¹)) * av =
        nu * dv⁻¹ * (xi - a) * (av⁻¹ * av) := by ring
    _ = nu * dv⁻¹ * (xi - a) := by rw [inv_mul_cancel₀ hav, mul_one]

/-- The fourth recovered moment is exactly the coefficient-chart
normalizer. -/
theorem restartFourPhaseCoefficientWeight_recoveredScale
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hA : IsMonicOfDegree A 4)
    (hAeval : ∀ i : Fin 6, A.eval (restartFourCoreRoot d q i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a A)).det ≠ 0) :
    degreeFourRecoveredScale (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a A) =
      restartFourPhaseCoefficientNormalizer d q a A := by
  have hcanonical := restartFourPhasePolynomial_eq_canonicalMonicPolynomial
    hcore hA hAeval hdet
  have hzero := lagrange_six_moment_zero hcore (j := 4) (by norm_num)
  have hfive := lagrange_six_moment_five hcore
  rw [degreeFourRecoveredScale, degreeFourRecoveredPolynomial,
    ← hcanonical]
  calc
    (∑ i : Fin 6,
        restartFourPhaseCoefficientWeight d q a A i *
          A.eval (restartFourCoreRoot d q i) *
            restartFourCoreRoot d q i ^ 4) =
        ∑ i : Fin 6,
          restartFourPhaseCoefficientNormalizer d q a A *
            sixNodeNodalWeight (restartFourCoreRoot d q) i *
              (restartFourCoreRoot d q i - a) *
                restartFourCoreRoot d q i ^ 4 := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [restartFourPhaseCoefficientWeight_mul_eval_eq_normalizer_nodal
        hAeval i]
    _ = restartFourPhaseCoefficientNormalizer d q a A *
          (∑ i : Fin 6,
            sixNodeNodalWeight (restartFourCoreRoot d q) i *
              restartFourCoreRoot d q i ^ 5) -
        restartFourPhaseCoefficientNormalizer d q a A * a *
          (∑ i : Fin 6,
            sixNodeNodalWeight (restartFourCoreRoot d q) i *
              restartFourCoreRoot d q i ^ 4) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = restartFourPhaseCoefficientNormalizer d q a A := by
      rw [hfive, hzero]
      ring

/-- The fifth recovered moment, after removing the universal sixth nodal
moment, is minus the normalizer times the recovery root. -/
theorem restartFourPhaseCoefficientWeight_recoveredConstant
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hA : IsMonicOfDegree A 4)
    (hAeval : ∀ i : Fin 6, A.eval (restartFourCoreRoot d q i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a A)).det ≠ 0) :
    degreeFourRecoveredConstant (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a A) =
      -restartFourPhaseCoefficientNormalizer d q a A * a := by
  have hcanonical := restartFourPhasePolynomial_eq_canonicalMonicPolynomial
    hcore hA hAeval hdet
  have hscale := restartFourPhaseCoefficientWeight_recoveredScale
    hcore hA hAeval hdet
  have hfive := lagrange_six_moment_five hcore
  have hfifthMoment :
      (∑ i : Fin 6,
        restartFourPhaseCoefficientWeight d q a A i *
          (degreeFourRecoveredPolynomial (restartFourCoreRoot d q)
            (restartFourPhaseCoefficientWeight d q a A)).eval
              (restartFourCoreRoot d q i) *
            restartFourCoreRoot d q i ^ 5) =
        restartFourPhaseCoefficientNormalizer d q a A *
          (∑ i : Fin 6,
            sixNodeNodalWeight (restartFourCoreRoot d q) i *
              restartFourCoreRoot d q i ^ 6) -
        restartFourPhaseCoefficientNormalizer d q a A * a := by
    rw [degreeFourRecoveredPolynomial, ← hcanonical]
    calc
      (∑ i : Fin 6,
          restartFourPhaseCoefficientWeight d q a A i *
            A.eval (restartFourCoreRoot d q i) *
              restartFourCoreRoot d q i ^ 5) =
          ∑ i : Fin 6,
            restartFourPhaseCoefficientNormalizer d q a A *
              sixNodeNodalWeight (restartFourCoreRoot d q) i *
                (restartFourCoreRoot d q i - a) *
                  restartFourCoreRoot d q i ^ 5 := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [restartFourPhaseCoefficientWeight_mul_eval_eq_normalizer_nodal
          hAeval i]
      _ = restartFourPhaseCoefficientNormalizer d q a A *
            (∑ i : Fin 6,
              sixNodeNodalWeight (restartFourCoreRoot d q) i *
                restartFourCoreRoot d q i ^ 6) -
          restartFourPhaseCoefficientNormalizer d q a A * a *
            (∑ i : Fin 6,
              sixNodeNodalWeight (restartFourCoreRoot d q) i *
                restartFourCoreRoot d q i ^ 5) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ = restartFourPhaseCoefficientNormalizer d q a A *
            (∑ i : Fin 6,
              sixNodeNodalWeight (restartFourCoreRoot d q) i *
                restartFourCoreRoot d q i ^ 6) -
          restartFourPhaseCoefficientNormalizer d q a A * a := by
        rw [hfive]
        ring
  rw [degreeFourRecoveredConstant, hfifthMoment, hscale]
  ring

/-- The explicit finite-sum inverse recovers the input root of the affine nodal identity. -/
theorem restartFourPhaseCoefficientWeight_recoveredRoot
    {d : RestartFourAlgebraicData} {q a : ℝ} {A : ℝ[X]}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hA : IsMonicOfDegree A 4)
    (hAeval : ∀ i : Fin 6, A.eval (restartFourCoreRoot d q i) ≠ 0)
    (hdet :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a A)).det ≠ 0)
    (hnormalizer : restartFourPhaseCoefficientNormalizer d q a A ≠ 0) :
    degreeFourRecoveredRoot (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a A) = a := by
  rw [degreeFourRecoveredRoot,
    restartFourPhaseCoefficientWeight_recoveredConstant
      hcore hA hAeval hdet,
    restartFourPhaseCoefficientWeight_recoveredScale
      hcore hA hAeval hdet]
  field_simp [hnormalizer]

end

end ProofProject

module

public import ProofProject.SixNodeOneFaceRankTwoRegularSquare

@[expose] public section


/-!
# Unconditional one-face pair-submersion providers on rank-two strata

This packages the existing algebraic coefficient-rank computation into the
exact normalized moving-normal vectors consumed by one-face square division.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Factorisation-normal rank two supplies the concrete normalized
one-face moving-normal pair. -/
theorem
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hNrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap
            (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam base)))) = 2) :
    Nonempty (SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) := by
  have hcoeff : Function.Surjective
      (sixNodeOneFaceFactorNormalCoefficientTangentMap
        lam base alpha) :=
    sixNodeOneFaceFactorNormalCoefficientTangentMap_surjective_of_factorizationNormalRankTwo
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
        hNrank
  have heval : Function.Surjective
      (sixNodeOneFaceFactorNormalEvaluationTangentMap
        lam base alpha rho sigma) :=
    sixNodeOneFaceFactorNormalEvaluationTangentMap_surjective hrs.ne hcoeff
  exact nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_surjective
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed hK hrs
      heval

/-- Coprime one-face specialization. -/
theorem
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_coprime
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    Nonempty (SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) := by
  apply
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_factorizationNormalRankTwo
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
        hK hrs
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
    (sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)) hcoprime

/-- Simple-common-root one-face specialization. -/
theorem
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_linearGcd
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    {rho sigma : ℝ} {G A B : Polynomial ℝ}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hG : Polynomial.IsMonicOfDegree G 1)
    (hA : Polynomial.IsMonicOfDegree A 2)
    (hB : Polynomial.IsMonicOfDegree B 2)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    Nonempty (SixNodeOneFaceMovingNormalPairSubmersionData
      lam base alpha pivot) := by
  apply
    nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_factorizationNormalRankTwo
      hlam hap hbaseAlpha hsum hdet henergy hdetNext henergyNext hfixed
        hK hrs
  exact finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
    (sixNodeCanonicalCubic_isMonicOfDegree lam base)
      hG hA hB hPA hQB hcoprime

end

end ProofProject

module

public import RestartedCG.GenericCoprimeProductChartStatement
public import ProofProject.SpectralAnalyticPolynomialFamilies

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- Factor a jointly analytic family of monic products near an arbitrary
ordered coprime pair. The factor families are jointly analytic and locally
unique with the stated base values. -/
def BareMonicProductSplit : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : ℕ) (P Q : ℝ[X]) (F : E → ℝ[X]) (p : E),
    0 < s → IsMonicOfDegree P s → IsMonicOfDegree Q s → IsCoprime P Q →
    F p = P * Q → SpectralPolynomialCoeffAnalyticAt F p →
    (∀ᶠ x in 𝓝 p, IsMonicOfDegree (F x) (2*s)) →
    ∃ D DPlus : E → ℝ[X],
      D p = P ∧ DPlus p = Q ∧
      SpectralPolynomialCoeffAnalyticAt D p ∧ SpectralPolynomialCoeffAnalyticAt DPlus p ∧
      (∀ x, IsMonicOfDegree (D x) s ∧ IsMonicOfDegree (DPlus x) s) ∧
      (∀ᶠ x in 𝓝 p, D x * DPlus x = F x) ∧
      ∀ (L R : E → ℝ[X]), L p = P → R p = Q →
        SpectralPolynomialCoeffAnalyticAt L p → SpectralPolynomialCoeffAnalyticAt R p →
        (∀ᶠ x in 𝓝 p, IsMonicOfDegree (L x) s ∧ IsMonicOfDegree (R x) s ∧ L x * R x = F x) →
        ∀ᶠ x in 𝓝 p, L x = D x ∧ R x = DPlus x

end RestartedCG

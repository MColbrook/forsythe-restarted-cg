module

public import ProofProject.RealHopfExponentialBranch
public import ProofProject.HopfShootingBlockInvertibility

@[expose] public section


/-!
# Transversality from a simple real Hopf crossing

After differentiating a varying real Hopf pair, the parameter column is a
Hopf-plane vector plus an irrelevant vector in `range (R-I)`. Together with
the period column, a nonzero real-part crossing gives the two independent
directions in the quotient by that range. This module gives the remaining
linear algebra without introducing left eigenvectors.
-/

namespace ProofProject

noncomputable section

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- A coefficient form of the assertion that the Hopf plane meets the range
of `R-I` only at zero and that `u,v` are independent. -/
def HopfPlaneCoefficientsSeparateRange
    (R : E →L[ℝ] E) (u v : E) : Prop :=
  ∀ a b : ℝ,
    a • u + b • v ∈ LinearMap.range (R - 1).toLinearMap →
      a = 0 ∧ b = 0

/-- The geometric range-disjointness and coefficient uniqueness hypotheses
imply their combined coefficient form. -/
theorem hopfPlaneCoefficientsSeparateRange_of_disjoint
    (R : E →L[ℝ] E) (u v : E)
    (hdisjoint : ∀ z : E,
      z ∈ Submodule.span ℝ ({u, v} : Set E) →
      z ∈ LinearMap.range (R - 1).toLinearMap → z = 0)
    (hcoeff : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    HopfPlaneCoefficientsSeparateRange R u v := by
  intro a b hab
  apply hcoeff a b
  apply hdisjoint (a • u + b • v)
  · exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  · exact hab

/-- If the parameter column has the differentiated Hopf-pair form modulo
`range (R-I)`, and the period column is the rotational Hopf direction, then
a nonzero real-part crossing makes the two columns transverse.  Notice that
the frequency derivative is unrestricted and disappears automatically. -/
theorem hopfParameterColumnsTransverse_of_realCrossing
    (R : E →L[ℝ] E) (K : (ℝ × ℝ) →L[ℝ] E)
    (u v drift : E) (T dsigma domega omega : ℝ)
    (hKparameter :
      K (1, 0) =
        (T * dsigma) • v + (T * domega) • u - (R - 1) drift)
    (hKperiod : K (0, 1) = omega • u)
    (hplane : HopfPlaneCoefficientsSeparateRange R u v)
    (hT : T ≠ 0) (hdsigma : dsigma ≠ 0) (homega : omega ≠ 0) :
    HopfParameterColumnsTransverse R K := by
  intro p hp
  have hpDecomp : p = p.1 • (1, 0) + p.2 • (0, 1) := by
    ext <;> simp
  have hKp :
      K p =
        p.1 • ((T * dsigma) • v + (T * domega) • u - (R - 1) drift) +
          p.2 • (omega • u) := by
    calc
      K p = K (p.1 • (1, 0) + p.2 • (0, 1)) := congrArg K hpDecomp
      _ = _ := by
        rw [map_add, map_smul, map_smul, hKparameter, hKperiod]
  obtain ⟨z, hz⟩ := hp
  change (R - 1) z = K p at hz
  have hhopfRange :
      (p.1 * T * domega + p.2 * omega) • u +
          (p.1 * T * dsigma) • v ∈
        LinearMap.range (R - 1).toLinearMap := by
    refine ⟨z + p.1 • drift, ?_⟩
    change (R - 1) (z + p.1 • drift) = _
    rw [map_add, map_smul, hz, hKp]
    module
  obtain ⟨hu, hv⟩ := hplane
    (p.1 * T * domega + p.2 * omega)
    (p.1 * T * dsigma) hhopfRange
  have hponeT : p.1 * T = 0 :=
    (mul_eq_zero.mp hv).resolve_right hdsigma
  have hpone : p.1 = 0 :=
    (mul_eq_zero.mp hponeT).resolve_right hT
  have hptwoOmega : p.2 * omega = 0 := by
    simpa only [hpone, zero_mul, zero_add] using hu
  have hptwo : p.2 = 0 :=
    (mul_eq_zero.mp hptwoOmega).resolve_right homega
  exact Prod.ext hpone hptwo

end

end ProofProject

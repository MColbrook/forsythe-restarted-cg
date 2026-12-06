module

public import ProofProject.SixNodeSpectralReflection
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section


/-! # Reflection of recovered phases and their exact factor normals -/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 5000000

theorem sixNodeNodalPolynomial_reflect (lam : Fin 6 → ℝ) :
    sixNodeNodalPolynomial (sixNodeReflectSpectrum lam) =
      (sixNodeNodalPolynomial lam).comp (-X) := by
  simp [sixNodeNodalPolynomial, Lagrange.nodal, Fin.prod_univ_six,
    sixNodeReflectSpectrum, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  ring

theorem sixNodeNodalWeight_reflect (lam : Fin 6 → ℝ) (i : Fin 6) :
    sixNodeNodalWeight (sixNodeReflectSpectrum lam) i = -sixNodeNodalWeight lam i.rev := by
  unfold sixNodeNodalWeight
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i),
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i.rev)]
  change ((sixNodeNodalPolynomial (sixNodeReflectSpectrum lam)).derivative.eval
    (sixNodeReflectSpectrum lam i))⁻¹ = -((sixNodeNodalPolynomial lam).derivative.eval (lam i.rev))⁻¹
  rw [sixNodeNodalPolynomial_reflect, Polynomial.derivative_comp]
  simp [sixNodeReflectSpectrum]

theorem polynomial_natDegree_comp_neg_X (P : ℝ[X]) : (P.comp (-X)).natDegree = P.natDegree :=
  Polynomial.natDegree_eq_of_degree_eq Polynomial.degree_comp_neg_X

theorem polynomial_cubic_reflect_monic {P : ℝ[X]} (hP : P.IsMonicOfDegree 3) :
    (-(P.comp (-X))).IsMonicOfDegree 3 := by
  refine ⟨by rw [Polynomial.natDegree_neg, polynomial_natDegree_comp_neg_X, hP.natDegree_eq], ?_⟩
  simpa [hP.natDegree_eq, pow_succ] using hP.monic.neg_one_pow_natDegree_mul_comp_neg_X

theorem polynomial_quadratic_reflect_monic {K : ℝ[X]} (hK : K.IsMonicOfDegree 2) :
    (K.comp (-X)).IsMonicOfDegree 2 := by
  refine ⟨by rw [polynomial_natDegree_comp_neg_X, hK.natDegree_eq], ?_⟩
  simpa [hK.natDegree_eq] using hK.monic.neg_one_pow_natDegree_mul_comp_neg_X

def SixNodeFactorPhase.reflect {lam : Fin 6 → ℝ} (p : SixNodeFactorPhase lam) :
    SixNodeFactorPhase (sixNodeReflectSpectrum lam) where
  weight := sixNodeReverseWeight p.weight
  cubic := -(p.cubic.comp (-X))
  secondKind := p.secondKind.comp (-X)
  energy := p.energy
  cubic_monic := polynomial_cubic_reflect_monic p.cubic_monic
  secondKind_monic := polynomial_quadratic_reflect_monic p.secondKind_monic
  energy_ne := p.energy_ne
  recovery := by
    intro i
    rw [sixNodeNodalWeight_reflect]
    simpa [sixNodeReverseWeight, sixNodeReflectSpectrum] using
      congrArg Neg.neg (p.recovery i.rev)

theorem IsSixNodeCanonicalFactorPhase.reflect
    {lam w : Fin 6 → ℝ} {p : SixNodeFactorPhase lam}
    (h : IsSixNodeCanonicalFactorPhase lam w p)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    IsSixNodeCanonicalFactorPhase (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) p.reflect := by
  constructor
  · change sixNodeReverseWeight p.weight = _
    rw [h.weight_eq]
  · change -(p.cubic.comp (-X)) = _
    rw [h.cubic_eq, sixNodeCanonicalCubic_sixNodeReflect hdet]
  · change p.energy = _
    rw [h.energy_eq, threeStepWeightEnergy_sixNodeReflect hdet]

theorem IsSixNodeFactorNormalStep.reflect
    {lam : Fin 6 → ℝ} {p q : SixNodeFactorPhase lam} {U : ℝ[X]}
    (h : IsSixNodeFactorNormalStep p q U) :
    IsSixNodeFactorNormalStep p.reflect q.reflect (U.comp (-X)) := by
  refine ⟨by simpa only [polynomial_natDegree_comp_neg_X] using h.1, ?_⟩
  have heq := congrArg (fun f : ℝ[X] ↦ f.comp (-X)) h.2
  change p.secondKind.comp (-X) * -p.cubic.comp (-X) * -q.cubic.comp (-X) =
    sixNodeNodalPolynomial (sixNodeReflectSpectrum lam) *
      (p.secondKind.comp (-X) + U.comp (-X)) + C q.energy * q.secondKind.comp (-X)
  rw [sixNodeNodalPolynomial_reflect]
  simpa only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp,
    mul_neg, neg_mul, neg_neg] using heq

theorem sixNodeExplicitRecoveredQuadratic_sixNodeReflect
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    sixNodeExplicitRecoveredQuadratic (sixNodeReflectSpectrum lam) (sixNodeReverseWeight w) =
      (sixNodeExplicitRecoveredQuadratic lam w).comp (-X) := by
  obtain ⟨p, hp⟩ := exists_sixNodeCanonicalFactorPhase_of_regular hlam hdet henergy
  rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind
    (sixNodeReflectSpectrum_injective hlam) (hp.reflect hdet),
    sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hp]
  rfl

end

end ProofProject

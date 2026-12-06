module

public import RestartedCG.QuarticExampleResonantStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

/-- Real structure, spectral projections and normalized eigenvectors for
the linearization in S.6.8. -/
structure PrescribedAugmentedFourierData (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  d : RestartFourAlgebraicData
  certificate : IsRestartFourAlgebraicHopfCertificate d
  J : E →L[ℂ] E
  Jprime : E →L[ℂ] E
  P : Fin 7 → E →L[ℂ] E
  conjugate : E → E
  conjugate_invol : Function.Involutive conjugate
  conjugate_sub : ∀ x y, conjugate (x - y) = conjugate x - conjugate y
  conjugate_smul : ∀ (c : ℂ) x, conjugate (c • x) = star c • conjugate x
  conjugate_J : ∀ x, conjugate (J x) = J (conjugate x)
  conjugate_norm : ∀ x, ‖conjugate x‖ = ‖x‖
  projector_sum : (∑ i, P i) = ContinuousLinearMap.id ℂ E
  J_projector : ∀ i, J.comp (P i) = fourierSpectrumValue d.omegaStar i • P i
  projector_J : ∀ i, (P i).comp J = fourierSpectrumValue d.omegaStar i • P i
  projector_norm : ∀ i, ‖P i‖ ≤ supplementDyadic 18100000
  v : E
  ell : E →L[ℂ] ℂ
  a : E →L[ℂ] ℂ
  J_v : J v = fourierSpectrumValue d.omegaStar 2 • v
  ell_J : ∀ x, ell (J x) = fourierSpectrumValue d.omegaStar 2 * ell x
  ell_v : ell v = 1
  projector_centre : ∀ x, P 2 x = ell x • v
  a_v : a v = 1
  a_norm : ‖a‖ ≤ 1
  crossing : (ell (Jprime v)).re = prescribedFourierCrossingSpeed d

noncomputable def augmentedFourierZ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : PrescribedAugmentedFourierData E) (k : ℤ) : E →L[ℂ] E :=
  fourierModeValue c.d.omegaStar k • ContinuousLinearMap.id ℂ E - c.J

/-- Application of the augmented linearization on each Fourier mode. -/
noncomputable def augmentedFourierApply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : PrescribedAugmentedFourierData E) (h : ℤ → E) (μ ν : ℝ) (k : ℤ) : E :=
  let first := (μ : ℂ) • c.Jprime c.v - (Complex.I * (ν : ℂ)) • c.v
  augmentedFourierZ c k (h k) -
    if k = 1 then first else if k = -1 then c.conjugate first else 0

/-- The first Fourier coefficient normalization and the two resonant
equations determine a unique solution of the full real Fourier system. -/
def PrescribedAugmentedFourierInverse : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : PrescribedAugmentedFourierData E) (y : ℤ → E),
    (∀ k, y (-k) = c.conjugate (y k)) →
    ∃! result : (ℤ → E) × ℝ × ℝ,
      (∀ k, result.1 (-k) = c.conjugate (result.1 k)) ∧
      c.a (result.1 1) = 0 ∧
      (∀ k, augmentedFourierApply c result.1 result.2.1 result.2.2 k = y k)

end ForsytheCG

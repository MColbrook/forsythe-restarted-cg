module

public import Mathlib

@[expose] public section


namespace ForsytheCG

open Polynomial

/-- The polynomial spectral projections and inverse on the outer spectral
subspace. All three operators commute with the original operator. -/
structure PolynomialSpectralSplit {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (L : A) (p q : K[X]) where
  stable : A
  unstable : A
  backward : A
  sum_eq_one : stable + unstable = 1
  stable_idem : stable * stable = stable
  unstable_idem : unstable * unstable = unstable
  stable_unstable : stable * unstable = 0
  commute_stable : Commute L stable
  commute_unstable : Commute L unstable
  commute_backward : Commute L backward
  stable_annihilator : aeval L p * stable = 0
  unstable_annihilator : aeval L q * unstable = 0
  backward_right : L * backward = unstable
  backward_range : unstable * backward = backward

/-- Coprime factors of an annihilating polynomial split the space, and
the factor coprime to the monomial X supplies an inverse on its range. -/
def PolynomialSpectralSplitting.{u,v} : Prop :=
  ∀ (K : Type u) [Field K] (A : Type v) [Ring A] [Algebra K A],
    ∀ (L : A) (p q : K[X]), IsCoprime p q → IsCoprime X q →
      aeval L (p * q) = 0 → Nonempty (PolynomialSpectralSplit L p q)

end ForsytheCG

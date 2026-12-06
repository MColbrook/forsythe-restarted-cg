module

public import RestartedCG.SupplementDyadicStatement

@[expose] public section


namespace ForsytheCG

/-- The constant in the inverse estimate is below the stated bound in (S.6.4), with the bounds on
the eigenvector and Jacobian derivative used in (S.6.12). -/
def PrescribedFourierOperatorBound : Prop :=
  ∀ (A J : ℝ), 0 ≤ A → 0 ≤ J →
    A ≤ supplementDyadic 30000 →
    J ≤ supplementDyadic 3000010 * (1 + supplementDyadic 21200000) →
    100 * (1 + A) * supplementDyadic 18100000 ^ 2 * (1 + J) < supplementDyadic 70000000

end ForsytheCG

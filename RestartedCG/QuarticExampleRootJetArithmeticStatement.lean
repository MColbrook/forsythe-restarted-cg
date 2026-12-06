module

public import RestartedCG.SupplementDyadicStatement

@[expose] public section


namespace ForsytheCG

def rootJetPositiveMajorant2 (u₁ : ℝ) : ℝ := u₁ ^ 2 + 2 * u₁

def rootJetPositiveMajorant3 (u₁ u₂ : ℝ) : ℝ :=
  u₁ ^ 3 + 3 * u₁ * u₂ + 3 * (u₁ ^ 2 + u₂)

def rootJetPositiveMajorant4 (u₁ u₂ u₃ : ℝ) : ℝ :=
  u₁ ^ 4 + 6 * u₁ ^ 2 * u₂ + 3 * u₂ ^ 2 + 4 * u₁ * u₃ +
    4 * (u₁ ^ 3 + 3 * u₁ * u₂ + u₃)

def rootJetPositiveMajorant5 (u₁ u₂ u₃ u₄ : ℝ) : ℝ :=
  u₁ ^ 5 + 10 * u₁ ^ 3 * u₂ + 15 * u₁ * u₂ ^ 2 + 10 * u₁ ^ 2 * u₃ +
    10 * u₂ * u₃ + 5 * u₁ * u₄ +
    5 * (u₁ ^ 4 + 6 * u₁ ^ 2 * u₂ + 3 * u₂ ^ 2 + 4 * u₁ * u₃ + u₄)

/-- The finite scalar estimates in (S.4.10), conditional only on the
absolute-value recurrences obtained from (S.4.9). -/
def PrescribedRootJetArithmetic : Prop :=
  ∀ u₁ u₂ u₃ u₄ u₅ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ u₃ → 0 ≤ u₄ →
    u₁ ≤ supplementDyadic 58 →
    u₂ ≤ supplementDyadic 58 * rootJetPositiveMajorant2 u₁ →
    u₃ ≤ supplementDyadic 58 * rootJetPositiveMajorant3 u₁ u₂ →
    u₄ ≤ supplementDyadic 58 * rootJetPositiveMajorant4 u₁ u₂ u₃ →
    u₅ ≤ supplementDyadic 58 * rootJetPositiveMajorant5 u₁ u₂ u₃ u₄ →
    u₂ < supplementDyadic 175 ∧ u₃ < supplementDyadic 294 ∧
    u₄ < supplementDyadic 420 ∧ u₅ < supplementDyadic 550

end ForsytheCG
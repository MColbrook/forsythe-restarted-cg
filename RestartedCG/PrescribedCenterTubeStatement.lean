module

public import RestartedCG.QuarticExampleScaledSourceStatement
public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


namespace ForsytheCG

/-- The actual state and time margins ensure that the Newton and
Floquet domains fit inside the stated scaled box. -/
def PrescribedCenterTube : Prop :=
  ∀ (a : ℝ) (V : Fin 4 → ℝ) (E : Fin 2 → ℝ),
    let z₀ : Fin 7 → ℝ := ![a,V 0,V 1,V 2,V 3,E 0,E 1]
    |a| ≤ 1 → ‖V‖+|E 0|+|E 1| < supplementDyadic 500001 →
    (∀ (u : Fin 7 → ℝ), ‖u-z₀‖ ≤ supplementDyadic (-100) →
      |u 0-a| ≤ supplementDyadic (-24) ∧
      ‖(![u 1,u 2,u 3,u 4] : Fin 4 → ℝ)-V‖ ≤ 1 ∧
      (∀ g : Fin 2, |u (prescribedChartExterior g)-E g| ≤ supplementDyadic (-20)) ∧
      ‖u‖ ≤ supplementDyadic 500002) ∧
    supplementDyadic (-350000000)*supplementDyadic 30002 ≤ supplementDyadic (-100) ∧
    supplementDyadic (-499969998)+supplementDyadic 80000000*supplementDyadic (-81000000)
      ≤ supplementDyadic (-100) ∧
    (∀ k : ℕ, 0 < ((prescribedStart+k : ℕ) : ℝ)⁻¹ ∧
      ((prescribedStart+k : ℕ) : ℝ)⁻¹ ≤ supplementDyadic (-2000000) ∧
      (Real.sqrt ((prescribedStart+k : ℕ) : ℝ))⁻¹ ≤ supplementDyadic (-81000000))

end ForsytheCG

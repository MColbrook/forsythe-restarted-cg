module

public import ProofProject.Definitions

@[expose] public section


/-!
# The restart-four scalar leading field

The weighted rescaling uses logarithmic external-amplitude coordinates.  In
the scalar chart the state order is `(a,u,B_C,B_0,B_1,phi_-,phi_+)`.  The two
quadratic pure-normal coefficients do not affect either the critical
equilibrium or its linearization, so they are parameters of this definition.
-/

namespace ProofProject

noncomputable section

/-- The fixed-sheet tangent coordinate at the critical equilibrium. -/
def restartFourCriticalB
    (d : RestartFourAlgebraicData) (q : ℝ) (j : Fin 3) : ℝ :=
  -∑ g : Fin 2, d.amplitude q g * d.tangent q (d.alpha q) g j

/-- Critical equilibrium in scalar leading-field coordinates. -/
def restartFourLeadingEquilibrium
    (d : RestartFourAlgebraicData) (q : ℝ) : Fin 7 → ℝ :=
  ![d.alpha q, 0,
    restartFourCriticalB d q 0,
    restartFourCriticalB d q 1,
    restartFourCriticalB d q 2,
    0, 0]

/-- The scalar leading field from the two-restart expansion, in logarithmic external
coordinates. `beta` and `qTwo` are the quadratic intrinsic-normal
coefficients furnished by the exact two-block Taylor expansion. -/
def restartFourLeadingField
    (d : RestartFourAlgebraicData)
    (beta : ℝ → ℝ) (qTwo : ℝ → Fin 3 → ℝ)
    (q : ℝ) (z : Fin 7 → ℝ) : Fin 7 → ℝ :=
  let a := z 0
  let u := z 1
  let B : Fin 3 → ℝ := ![z 2, z 3, z 4]
  let phi : Fin 2 → ℝ := ![z 5, z 6]
  ![restartFourKappa d q a * u,
    u + beta a * u ^ 2 +
      ∑ g : Fin 2, d.amplitude q g * Real.exp (phi g) *
        restartFourNormalCoeff d q a g,
    B 0 + qTwo a 0 * u ^ 2 +
      ∑ g : Fin 2, d.amplitude q g * Real.exp (phi g) *
        d.tangent q a g 0,
    B 1 + qTwo a 1 * u ^ 2 +
      ∑ g : Fin 2, d.amplitude q g * Real.exp (phi g) *
        d.tangent q a g 1,
    B 2 + qTwo a 2 * u ^ 2 +
      ∑ g : Fin 2, d.amplitude q g * Real.exp (phi g) *
        d.tangent q a g 2,
    2 + restartFourEll d q a 0 * u + restartFourDApply d q 0 B,
    2 + restartFourEll d q a 1 * u + restartFourDApply d q 1 B]

private theorem restartFourDApply_criticalB
    (d : RestartFourAlgebraicData) (q : ℝ) (h : Fin 2) :
    restartFourDApply d q h (restartFourCriticalB d q) =
      -∑ g : Fin 2, d.amplitude q g *
        restartFourTangentRate d q (d.alpha q) h g := by
  fin_cases h <;>
    simp [restartFourDApply, restartFourCriticalB,
      restartFourTangentRate, Fin.sum_univ_two] <;>
    ring

/-- The specified critical equations are exactly the equilibrium equations of
the scalar leading field. -/
theorem restartFourLeadingField_equilibrium
    {d : RestartFourAlgebraicData}
    {beta : ℝ → ℝ} {qTwo : ℝ → Fin 3 → ℝ}
    {q : ℝ}
    (hcritical : RestartFourCriticalEquations d q (d.alpha q)
      (d.amplitude q)) :
    restartFourLeadingField d beta qTwo q
        (restartFourLeadingEquilibrium d q) = 0 := by
  rcases hcritical with ⟨hnormal, htangent⟩
  funext i
  fin_cases i
  · simp [restartFourLeadingField, restartFourLeadingEquilibrium]
  · simpa [restartFourLeadingField, restartFourLeadingEquilibrium,
      Fin.sum_univ_two] using hnormal
  · simp [restartFourLeadingField, restartFourLeadingEquilibrium,
      restartFourCriticalB, Fin.sum_univ_two]
  · simp [restartFourLeadingField, restartFourLeadingEquilibrium,
      restartFourCriticalB, Fin.sum_univ_two]
  · simp [restartFourLeadingField, restartFourLeadingEquilibrium,
      restartFourCriticalB, Fin.sum_univ_two]
  · have ht := htangent 0
    simp [restartFourLeadingField, restartFourLeadingEquilibrium,
      restartFourDApply, restartFourCriticalB,
      restartFourTangentRate, Fin.sum_univ_two] at ht ⊢
    ring_nf at ht ⊢
    linarith
  · have ht := htangent 1
    simp [restartFourLeadingField, restartFourLeadingEquilibrium,
      restartFourDApply, restartFourCriticalB,
      restartFourTangentRate, Fin.sum_univ_two] at ht ⊢
    ring_nf at ht ⊢
    linarith

end

end ProofProject

module

public import RestartedCG.QuarticExampleScalarHopfEigenEquationsStatement

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 800000 in
theorem prescribedScalarHopfEigenEquations : PrescribedScalarHopfEigenEquations := by
  intro d q lam x
  dsimp only
  intro hx0 hEig
  let u := x.ofLp 1
  let B (j : Fin 3) := x.ofLp (Fin.castAdd 2 (Fin.natAdd 2 j))
  let φ (g : Fin 2) := x.ofLp (Fin.natAdd 5 g)
  let a := d.alpha q
  let X := restartFourExternalRoot d q
  let Δ := restartFourDelta d q
  let T (j : Fin 3) (g : Fin 2) : ℂ :=
    ((d.amplitude q g * d.tangent q a g j : ℝ) : ℂ)
  let Q (j : Fin 3) : ℂ := (prescribedHopfQLinear d q j : ℂ)
  let E (h : Fin 2) : ℂ := (restartFourEll d q a h : ℂ)
  let k : ℂ := (restartFourKappa d q a : ℂ)
  let C₀ : ℂ := ((-2 / restartFourC : ℝ) : ℂ)
  have hMat := congrArg (fun v : PrescribedComplexState ↦ v.ofLp) hEig
  change ((restartFourScalarJacobian d q).map Complex.ofRealHom).mulVec x.ofLp =
    fun i : Fin 7 ↦ lam * x.ofLp i at hMat
  have hRow (i : Fin 7) :
      (∑ j : Fin 7, ((restartFourScalarJacobian d q i j : ℝ) : ℂ) * x.ofLp j) =
        lam * x.ofLp i := congrFun hMat i
  have hU : k * u = lam := by
    have h := hRow 0
    simpa [restartFourScalarJacobian, Fin.sum_univ_succ, hx0, k, u, a]
      using h
  have hB (j : Fin 3) : (lam - 1) * B j = Q j + ∑ g : Fin 2, T j g * φ g := by
    fin_cases j
    · have h := hRow 2
      change (lam - 1) * x.ofLp 2 = _
      simp [restartFourScalarJacobian, Fin.sum_univ_succ, hx0,
        Q, T, φ, a, prescribedHopfQLinear] at h ⊢
      linear_combination -h
    · have h := hRow 3
      change (lam - 1) * x.ofLp 3 = _
      simp [restartFourScalarJacobian, Fin.sum_univ_succ, hx0,
        Q, T, φ, a, prescribedHopfQLinear] at h ⊢
      linear_combination -h
    · have h := hRow 4
      change (lam - 1) * x.ofLp 4 = _
      simp [restartFourScalarJacobian, Fin.sum_univ_succ, hx0,
        Q, T, φ, a, prescribedHopfQLinear] at h ⊢
      linear_combination -h
  have hφ (h : Fin 2) : lam * φ h = E h * u +
      C₀ * (((Δ.eval (X h) : ℝ) : ℂ) * (B 2 * (X h : ℂ) + B 1) + 2 * B 0) := by
    fin_cases h
    · have hv := hRow 5
      change lam * x.ofLp 5 = _
      simp [restartFourScalarJacobian, Fin.sum_univ_succ,
        E, u, B, a, X, Δ, C₀] at hv ⊢
      linear_combination -hv
    · have hv := hRow 6
      change lam * x.ofLp 6 = _
      simp [restartFourScalarJacobian, Fin.sum_univ_succ,
        E, u, B, a, X, Δ, C₀] at hv ⊢
      linear_combination -hv
  refine ⟨hU, hB, hφ, ?_⟩
  funext h
  have hRate (g : Fin 2) :
      ((prescribedHopfMassMatrix d q h g : ℝ) : ℂ) =
        C₀ * (((Δ.eval (X h) : ℝ) : ℂ) * (T 2 g * (X h : ℂ) + T 1 g) + 2 * T 0 g) := by
    simp [prescribedHopfMassMatrix, restartFourTangentRate, restartFourDApply, X, Δ, C₀, T, a]
    ring
  have hOne : (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec φ = φ := Matrix.one_mulVec _
  have hTrace :
      ((prescribedHopfMassMatrix d q).map Complex.ofRealHom).mulVec φ h =
        ∑ g : Fin 2, (C₀ * (((Δ.eval (X h) : ℝ) : ℂ) *
          (T 2 g * (X h : ℂ) + T 1 g) + 2 * T 0 g)) * φ g := by
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply, hRate]
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, hOne, Pi.smul_apply, smul_eq_mul, hTrace]
  simp only [Fin.sum_univ_two]
  have h₀ := hB 0
  have h₁ := hB 1
  have h₂ := hB 2
  simp only [Fin.sum_univ_two] at h₀ h₁ h₂
  change (lam * (lam - 1)) * φ h - _ = (lam - 1) * E h * u +
    C₀ * (((Δ.eval (X h) : ℝ) : ℂ) * (Q 2 * (X h : ℂ) + Q 1) + 2 * Q 0)
  linear_combination (lam - 1) * hφ h + C₀ *
    (((Δ.eval (X h) : ℝ) : ℂ) * ((X h : ℂ) * h₂ + h₁) + 2 * h₀)

end ForsytheCG

#print axioms ForsytheCG.prescribedScalarHopfEigenEquations

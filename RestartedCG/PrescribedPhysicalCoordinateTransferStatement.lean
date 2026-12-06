module

public import RestartedCG.PrescribedEuclideanFieldStatement
public import RestartedCG.PrescribedFloquetVariationStatement
public import RestartedCG.QuarticExampleContractionsStatement

@[expose] public section


namespace ForsytheCG

open ProofProject

/-- The passage from the Euclidean Sobolev state to the raw maximum-norm
state preserves the physical time, the visible coordinate, and the
variational comparison. -/
def PrescribedPhysicalCoordinateTransfer : Prop :=
  let E := Fin 7 → ℝ
  let W := EuclideanSpace ℝ (Fin 7)
  ∀ (d : RestartFourAlgebraicData) (γₑ : ℝ → W)
    (center : ℝ → E) (center' : ℝ → E) (μ ν Ω T : ℝ),
    let qStar := d.qStar
    let q := qStar+μ
    let γ := fun t ↦ prescribedStateEquiv.symm (γₑ t)
    let G₀ := fun x ↦ prescribedLeadingWeightField d (q,x)
    let Gₑ := fun x ↦ prescribedEuclideanWeightField d (q,x)
    let J₀ := fderiv ℝ (fun x ↦ prescribedLeadingWeightField d (qStar,x)) (center qStar)
    let r := supplementDyadic (-359999999)
    let rState := supplementDyadic (-499969998)
    let D := supplementDyadic 3000000
    let U := Set.Icc (qStar-r) (qStar+r)
    |μ| ≤ r → |ν| ≤ r → Ω = d.omegaStar+ν → 0 < Ω → T = 2*Real.pi/Ω → T < 2 →
    Function.Periodic γₑ T → (∀ t, HasDerivAt γₑ (Gₑ (γₑ t)) t) →
    (∀ t, ‖γₑ t-prescribedStateEquiv (center q)‖ ≤ rState) →
    (2*Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2*Real.pi), (γₑ (T*θ/(2*Real.pi))).ofLp 0*Real.cos θ) = prescribedAmplitude →
    (∀ p ∈ U, HasDerivAt center (center' p) p ∧ ‖center' p‖ ≤ supplementDyadic 21200000) →
    (∀ p ∈ U, ∀ u : E, ‖u‖ ≤ rState →
      ContDiffAt ℝ 3 (prescribedLeadingWeightField d) (p,center p+u) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ‖iteratedFDeriv ℝ k (prescribedLeadingWeightField d) (p,center p+u)‖ ≤ supplementDyadic 2100000)) →
    |T*d.omegaStar-2*Real.pi| ≤ 1/2048 ∧
    Function.Periodic γ T ∧ (∀ t, HasDerivAt γ (G₀ (γ t)) t) ∧
    (∀ t, ‖γ t-center q‖ ≤ rState) ∧
    (2*Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2*Real.pi), γ (T*θ/(2*Real.pi)) 0*Real.cos θ) = prescribedAmplitude ∧
    ∀ t, ‖fderiv ℝ G₀ (γ t)-J₀‖ ≤ supplementDyadic (-300000000)

end ForsytheCG

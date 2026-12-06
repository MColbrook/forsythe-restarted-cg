module

public import RestartedCG.QuarticExampleNormalizedTimeJetStatement
public import Mathlib.Analysis.Calculus.TaylorIntegral

@[expose] public section


open MeasureTheory
open scoped ContDiff

namespace ForsytheCG

open ProofProject

abbrev PrescribedTimeState := ℝ × (Fin 7 → ℝ)
abbrev PrescribedRawResult := ℝ × (Fin 7 → ℝ)

noncomputable def prescribedTimeTaylorCoefficient (d : RestartFourAlgebraicData)
    (k : ℕ) (x : PrescribedTimeState) : PrescribedRawResult :=
  prescribedTimeMagnitude ^ k •
    (((Nat.factorial k : ℝ)⁻¹) • iteratedFDeriv ℝ k
      (prescribedConjugatedReturn d ∘ prescribedNormalizedTimeArgument)
      (0, x) (fun _ ↦ (1, 0)))

/-- Order-`n+1` coefficient in the integral Taylor formula along the physical
time ray. The normalization is applied inside the Fréchet derivatives. -/
noncomputable def prescribedTimeTaylorRemainder (d : RestartFourAlgebraicData)
    (n : ℕ) (t : ℝ) (x : PrescribedTimeState) : PrescribedRawResult :=
  prescribedTimeMagnitude ^ (n + 1) •
    ∫ s in (0 : ℝ)..1,
      ((Nat.factorial n : ℝ)⁻¹ * (1 - s) ^ n) •
        iteratedFDeriv ℝ (n + 1)
          (prescribedConjugatedReturn d ∘ prescribedNormalizedTimeArgument)
          (s * (prescribedTimeMagnitude * t), x) (fun _ ↦ (1, 0))

/-- Taylor's formula for the actual unscaled return on the time ray, with a differentiated
integral remainder for each order used in (S.4.7). This is the estimate before dividing the
individual rows by their weights. -/
def PrescribedTimeTaylorRemainderBound : Prop :=
  ∀ (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ),
    let d := restartFourDataOf α c v qStar omega
    IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (t : ℝ) (z : Fin 7 → ℝ),
    |z 0 - α q| ≤ supplementDyadic (-24) →
    ‖z‖ ≤ prescribedTimeMagnitude → |t| ≤ supplementDyadic (-2000000) →
    ∀ n ≤ 3,
    prescribedConjugatedReturn d (q, prescribedWeightScale t z) =
      (∑ k ∈ Finset.range (n + 1), t ^ k •
        prescribedTimeTaylorCoefficient d k (q, z)) +
      t ^ (n + 1) • prescribedTimeTaylorRemainder d n t (q, z) ∧
    DifferentiableAt ℝ (prescribedTimeTaylorRemainder d n t) (q, z) ∧
    ‖prescribedTimeTaylorRemainder d n t (q, z)‖ < supplementDyadic 2950000 ∧
    ‖fderiv ℝ (prescribedTimeTaylorRemainder d n t) (q, z)‖ < supplementDyadic 2950000

end ForsytheCG

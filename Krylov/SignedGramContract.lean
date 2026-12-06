module
public import ProofProject.GeneralCoefficientStep
public import Mathlib
@[expose] public section
namespace KrylovTheorems
open Polynomial ProofProject
def SignedPhaseGram : Prop :=
  ∀ (s : ℕ) (x : Fin (s+2) → ℝ), Function.Injective x →
    ∀ a c : ℝ,c≠0 → ∀ P Q : ℝ[X],P.Monic → P.natDegree=s →
      (∀ i,P.eval (x i)*Q.eval (x i)=c) → P.eval a≠0 →
      (finiteMomentGram s x (fun i => (x i-a)*Q.eval (x i)/
        (Lagrange.nodal Finset.univ x).derivative.eval (x i))).det≠0
end KrylovTheorems

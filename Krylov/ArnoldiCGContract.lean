module
public import Krylov.HermitianContract
@[expose] public section
noncomputable section
namespace ForsytheKrylov.ArnoldiCGContract
open Polynomial HermitianContract
open scoped BigOperators

/-- Monic Arnoldi in the real coordinates of the active Hermitian
eigenspaces, before shifting the diagonal entries. -/
def orbit {n : ℕ} (s : ℕ) (nodes : Fin n → ℝ) (v : ℕ → Vec n) (P : ℕ → ℝ[X]) : Prop :=
  ∀ k, let w := fun i => (v k i)^2
    (∑ i,w i)=1 ∧ (P k).Monic ∧ (P k).natDegree=s ∧
    (∀ Q : ℝ[X],Q.Monic → Q.natDegree=s → energy nodes w (P k) ≤ energy nodes w Q) ∧
    0<energy nodes w (P k) ∧
    ∀ i,v (k+1) i=(P k).eval (nodes i)*v k i/Real.sqrt (energy nodes w (P k))

/-- Shift to a positive diagonal operator. For each prescribed real
right-hand side there is exactly one CG trajectory with this initial
residual. Its restart polynomial and the sign of its direction are explicit. -/
def OrbitCorrespondence : Prop :=
  ∀ (n s : ℕ) (nodes : Fin n → ℝ) (σ : ℝ) (v : ℕ → Vec n) (P : ℕ → ℝ[X]),
    1 ≤ s → (∀ i, 0 < σ + nodes i) → orbit s nodes v P →
    let B := Matrix.diagonal (fun i => σ+nodes i)
    (∀ k,0<(-1:ℝ)^s*(P k).eval (-σ)) ∧
    ∀ b : Vec n,∃ u : ℕ → Vec n,
      run s B b (u 0) u (errorLength B b) ∧ res B b (u 0)=v 0 ∧
      (∀ k,res B b (u k)≠0) ∧ (∀ k,directions B b u k=((-1:ℝ)^(k*s)) • v k) ∧
      (∀ k i,res B b (u (k+1)) i=(P k).eval (nodes i)/(P k).eval (-σ)*res B b (u k) i) ∧
      ∀ z : ℕ → Vec n,run s B b (z 0) z (errorLength B b) → res B b (z 0)=v 0 → z=u
end ForsytheKrylov.ArnoldiCGContract

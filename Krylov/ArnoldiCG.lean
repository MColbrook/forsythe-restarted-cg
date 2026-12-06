module
public import Krylov.ArnoldiCGContract
public import Krylov.ArnoldiSpectral

@[expose] public section
noncomputable section
namespace ForsytheKrylov.ArnoldiCG
open Arnoldi HermitianContract
open scoped BigOperators

theorem orbitCorrespondence : ArnoldiCGContract.OrbitCorrespondence := by
  intro n s nodes σ v P hs hpos horbit B
  have original : MonicRun s nodes v P :=
    ⟨fun k => (horbit k).1,fun k => ⟨(horbit k).2.1,(horbit k).2.2.1,(horbit k).2.2.2.1⟩,
      fun k => (horbit k).2.2.2.2.1,fun k => (horbit k).2.2.2.2.2⟩
  have moved := original.shift σ
  have zval (k) : (transform σ 1 (P k)).eval 0=(P k).eval (-σ) := by
    simpa using transform_eval σ 1 (-σ) (P k)
  constructor
  · intro k
    rw [←zval]
    exact sign_zero hs (moved.minimum k) hpos (fun i => sq_nonneg _) (moved.positive k)
  · intro b
    obtain ⟨u,run,init,inf,phase,pol⟩ := positive_orbit hs hpos moved b
    refine ⟨u,run,init,inf,phase,?_,?_⟩
    · intro k i
      have pv : (transform σ 1 (P k)).eval (σ+nodes i)=(P k).eval (nodes i) := by
        simpa using transform_eval σ 1 (nodes i) (P k)
      change ProofProject.residual (Matrix.diagonal (fun j => σ+nodes j)) b (u (k+1)) i =
        (P k).eval (nodes i)/(P k).eval (-σ) *
          ProofProject.residual (Matrix.diagonal (fun j => σ+nodes j)) b (u k) i
      simpa only [pv,zval] using pol k i
    · intro z zr zi
      funext k
      induction k with
      | zero =>
        have eq : res B b (z 0) = res B b (u 0) := zi.trans init.symm
        exact Matrix.mulVec_injective_of_isUnit
          (ProofProject.posDef_diagonal_of_pos hpos).isUnit (sub_right_inj.mp eq)
      | succ k ih =>
        have un := run.2 k (inf k)
        have non : res B b (z k)≠0 := ih.symm ▸ inf k
        have zn := zr.2 k non
        rw [ih] at zn
        exact un.2.2 _ zn.1 zn.2.1

#print axioms orbitCorrespondence
end ForsytheKrylov.ArnoldiCG

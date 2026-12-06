module
public import Krylov.HermitianContract
public import Krylov.HermitianDimension
public import Krylov.HermitianConjugacy
public import Krylov.HermitianResidual
public import Krylov.HermitianLimits
import ProofProject.RestartTwoConvergence
import ProofProject.RestartThreeConvergence

@[expose] public section
noncomputable section
open ProofProject
open scoped MatrixOrder BigOperators

namespace ForsytheKrylov.Hermitian

theorem positiveWitness : HermitianContract.PositiveWitness := by
  intro s n hs hn
  obtain ⟨A, b, x₀, x, hd, hA, hcg, hnever, hfail⟩ := cg_counterexample_of_dimension hs hn
  refine ⟨A, hd, hA, ?_⟩
  intro euclidean
  cases euclidean with
  | false => exact ⟨b, x₀, x, hcg, hnever, hfail⟩
  | true => exact mr_witness_of_cg hA s b x₀ x hcg hnever hfail

theorem squareRootChange : HermitianContract.SquareRootChange := by
  intro n s A hA b x₀ x
  exact ⟨squareRoot_objective hA b, squareRoot_trajectory hA s b x₀ x,
    fun k ↦ squareRoot_residual hA b (x k)⟩

theorem smallPositive : HermitianContract.SmallPositive := by
  intro s n hs hn A hA euclidean b x₀ x hr
  have hc : ForsytheConvergenceAt s := by
    rcases hs with rfl | rfl
    · exact restartTwo_forsytheConvergence
    · exact restartThree_forsytheConvergence
  cases euclidean with
  | false => exact hc n hn A b x₀ x hA hr
  | true => exact mr_convergence_of_cg hc hn hA b x₀ x hr

theorem gradeTermination : HermitianContract.GradeTermination := by
  intro ι _ s x w p S hw h0 hS hs hp
  exact terminates_of_grade_le hw S h0 hS hs hp

theorem quadraticBound : HermitianContract.QuadraticBound := by
  intro ι _ s x w p a b hs ha hab hx hw hw1 hp
  exact quadratic_contraction hs ha hab hx hw hw1 hp

theorem productMoments : HermitianContract.Moments := by
  intro ι _ s x w p q hw hp hq hP
  exact variance_identity hw hp hq hP

theorem positiveEnergyLimit : HermitianContract.EnergyLimit := by
  intro ι _ s x w p hw hw1 hp
  dsimp only
  intro hpos hstep
  exact energy_limit hw hw1 hp hpos hstep

theorem limitingGrade : HermitianContract.LimitingGrade := by
  intro ι _ s x w p ν seq c S hc hlow hm hlim h0 hS
  exact limiting_grade hc hlow hm hlim S h0 hS

theorem residualPolynomialLimits : HermitianContract.ResidualPolynomialLimits := by
  intro ι _ s x w p hx hx0 hw hw1 hm
  dsimp only
  intro hp hs
  obtain ⟨h,C,Pe,Po,hh,hmono,hht,hC,he,ho,hle,hlo,hd,htail,hq⟩ :=
    polynomial_limits hx hx0 hw hw1 hm hp hs
  have hu : h ≤ 1 := le_of_tendsto hht <| Filter.Eventually.of_forall fun k ↦ by
    have alone := (hm k).2 1 ⟨by simp, by simp⟩
    simpa [energy, HermitianContract.energy, hw1] using alone
  refine ⟨h,C,Pe,Po,hh,hu,fun h2 ↦ strict_energy_limit h2 hx0 hw hw1 hm hht,
    hmono,hht,hC,he,ho,hle,hlo,hd,htail,?_⟩
  intro W seq hseq hW
  exact support_of_limits hx0 hw hw1 hm hp hs (by simp [he.1,ho.1])
    ((Polynomial.natDegree_mul_le.trans (Nat.add_le_add he.2 ho.2)).trans_eq (by omega))
    hht hq W seq hseq hW

end ForsytheKrylov.Hermitian

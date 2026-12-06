module
public import Krylov.WideRootArithmetic
public import ProofProject.RestartFourRootBranchConstruction
public import ProofProject.FiveNodeRootGaps

/-! Exact root isolation over the wider parameter interval of (S.3.3a).
The ordered-factorization criterion is from ProofProject.RestartFourRootBranchConstruction.
The separation of the boxes gives a uniform lower bound on each root derivative. -/
@[expose] public section
noncomputable section
namespace ForsytheKrylov.WideRootIsolation
open Polynomial ForsytheCG ProofProject Finset

private theorem fromSigns (P : ℝ[X]) (lo hi : Fin 8 → ℝ)
    (hm : P.Monic) (hd : P.natDegree = 8)
    (hbox : ∀ i, lo i < hi i) (hsep : ∀ i j, i < j → hi i + 1/3 < lo j)
    (hs : ∀ i, P.eval (lo i) * P.eval (hi i) < 0) : WideRootContract.Sheet P lo hi := by
  classical
  have hex (i : Fin 8) : ∃ x ∈ Set.Ioo (lo i) (hi i), P.eval x = 0 := by
    rcases mul_neg_iff.mp (hs i) with h|h
    · exact polynomial_exists_root_Ioo_of_eval_pos_neg (hbox i) h.1 h.2
    · exact polynomial_exists_root_Ioo_of_eval_neg_pos (hbox i) h.1 h.2
  choose r hr hroot using hex
  have hgap {i j : Fin 8} (hij : i < j) : r i + 1/3 < r j := by
    linarith only [(hr i).2, (hr j).1, hsep i j hij]
  have hmono : StrictMono r := fun i j hij ↦ by linarith only [hgap hij]
  have hfactor := (isOrderedEightRootFactorization_of_monic_of_roots hm hd hmono hroot).2
  refine ⟨hs,r,hmono,hfactor,?_⟩
  intro i
  refine ⟨hr i,hroot i,?_,?_⟩
  · let S := (univ : Finset (Fin 8)).erase i
    have hfac : P = (X - C (r i)) * ∏ j ∈ S, (X - C (r j)) := by
      rw [hfactor,Finset.mul_prod_erase univ (fun j ↦ (X - C (r j) : ℝ[X])) (mem_univ i)]
    have hprod : P.derivative.eval (r i) = ∏ j ∈ S, (r i-r j) := by
      rw [hfac, derivative_mul]
      simp [eval_prod]
    have hdist (j) (hj : j ∈ S) : (1/3:ℝ) ≤ |r i-r j| := by
      have hji : j ≠ i := (mem_erase.mp hj).1
      rcases lt_or_gt_of_ne hji with h | h
      · have hbound := hgap h
        exact (by linarith : (1/3:ℝ) ≤ r i-r j).trans (le_abs_self _)
      · have hbound := hgap h
        exact (by linarith : (1/3:ℝ) ≤ -(r i-r j)).trans (neg_le_abs _)
    have hc : S.card = 7 := by simp [S]
    calc
      (1/4:ℝ)^7 < (1/3:ℝ)^7 := by norm_num
      _ = ∏ _j ∈ S, (1/3:ℝ) := by simp [hc]
      _ ≤ ∏ j ∈ S, |r i-r j| := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) hdist
      _ = |P.derivative.eval (r i)| := by rw [hprod,Finset.abs_prod]
  · intro x hx hx0
    rw [hfactor, eval_prod] at hx0
    simp only [eval_sub,eval_X,eval_C] at hx0
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hx0
    have hxj := sub_eq_zero.mp hj
    subst x
    rcases lt_trichotomy j i with h|h|h
    · exact False.elim (by linarith only [hsep j i h,(hr j).2,hx.1])
    · exact congrArg r h
    · exact False.elim (by linarith only [hsep i j h,(hr j).1,hx.2])

theorem wideRootIsolation : WideRootContract.WideRootIsolation := by
  refine ⟨?_,WideRootArithmetic.coreGeometry,WideRootArithmetic.selectedGeometry⟩
  intro q hq
  constructor
  · exact fromSigns _ _ _ (restartFourFminus_isMonicOfDegree q).monic
      (restartFourFminus_isMonicOfDegree q).natDegree_eq
      WideRootArithmetic.minusGeometry.1 WideRootArithmetic.minusGeometry.2
      (WideRootArithmetic.minusSigns q hq)
  · exact fromSigns _ _ _ (restartFourFplus_isMonicOfDegree q).monic
      (restartFourFplus_isMonicOfDegree q).natDegree_eq
      WideRootArithmetic.plusGeometry.1 WideRootArithmetic.plusGeometry.2
      (WideRootArithmetic.plusSigns q hq)

#print axioms wideRootIsolation
end ForsytheKrylov.WideRootIsolation

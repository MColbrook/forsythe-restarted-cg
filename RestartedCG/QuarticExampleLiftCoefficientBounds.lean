module

public import RestartedCG.QuarticExampleLiftCoefficientBoundsStatement
public import RestartedCG.QuarticExampleLiftDerivative

@[expose] public section


open Polynomial
open scoped BigOperators Topology

namespace ForsytheCG

open ProofProject

noncomputable def otherPRoot (j : Fin 4) (k : Fin 3) : ℝ :=
  match j.val, k.val with
  | 0, 0 => restartFourPRoot ⟨1, by decide⟩
  | 0, 1 => restartFourPRoot ⟨2, by decide⟩
  | 0, _ => restartFourPRoot ⟨3, by decide⟩
  | 1, 0 => restartFourPRoot ⟨0, by decide⟩
  | 1, 1 => restartFourPRoot ⟨2, by decide⟩
  | 1, _ => restartFourPRoot ⟨3, by decide⟩
  | 2, 0 => restartFourPRoot ⟨0, by decide⟩
  | 2, 1 => restartFourPRoot ⟨1, by decide⟩
  | 2, _ => restartFourPRoot ⟨3, by decide⟩
  | _, 0 => restartFourPRoot ⟨0, by decide⟩
  | _, 1 => restartFourPRoot ⟨1, by decide⟩
  | _, _ => restartFourPRoot ⟨2, by decide⟩

noncomputable def liftBasisCoefficient (j k : Fin 4) : ℝ :=
  let a := otherPRoot j ⟨0, by decide⟩
  let b := otherPRoot j ⟨1, by decide⟩
  let c := otherPRoot j ⟨2, by decide⟩
  let r := restartFourPRoot j
  let n := match k.val with
    | 0 => -a * b * c
    | 1 => a * b + a * c + b * c
    | 2 => -(a + b + c)
    | _ => 1
  n / ((r - a) * (r - b) * (r - c))

noncomputable def liftBasis (j : Fin 4) : ℝ[X] :=
  ∑ k : Fin 4, C (liftBasisCoefficient j k) * X ^ (k : ℕ)

private theorem liftBasis_evaluation (i j : Fin 4) :
    (liftBasis i).eval (restartFourPRoot j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [liftBasis, liftBasisCoefficient, otherPRoot, restartFourPRoot, Fin.sum_univ_succ]

private theorem liftBasis_coefficient_bound (i j : Fin 4) :
    |liftBasisCoefficient i j| ≤ 4 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [liftBasisCoefficient, otherPRoot, restartFourPRoot]

private theorem liftBasis_coefficient (i j : Fin 4) :
    (liftBasis i).coeff (j : ℕ) = liftBasisCoefficient i j := by
  classical
  simp [liftBasis, coeff_C_mul, coeff_X_pow, Fin.val_inj]

private theorem liftBasis_degree (i : Fin 4) : (liftBasis i).natDegree ≤ 3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  unfold liftBasis
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have h : (j : ℕ) ≠ n := by omega
  simp [coeff_C_mul, coeff_X_pow, Ne.symm h]

private theorem pRoot_injective : Function.Injective restartFourPRoot := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [restartFourPRoot] at hij

private theorem lift_interpolation (p : ℝ[X]) (hp : p.natDegree ≤ 3) :
    p = ∑ i : Fin 4, C (p.eval (restartFourPRoot i)) * liftBasis i := by
  classical
  let P := ∑ i : Fin 4, C (p.eval (restartFourPRoot i)) * liftBasis i
  have hDeg : P.natDegree ≤ 3 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine le_trans natDegree_mul_le ?_
    simpa only [natDegree_C, zero_add] using liftBasis_degree i
  have hEval (i : Fin 4) : P.eval (restartFourPRoot i) = p.eval (restartFourPRoot i) := by
    simp [P, eval_finsetSum, eval_mul, eval_C, liftBasis_evaluation, mul_ite, eq_comm]
  have hEq : p = P := by
    by_contra h
    have hz : p - P ≠ 0 := sub_ne_zero.mpr h
    let S := Finset.univ.image restartFourPRoot
    have hCard : S.card = 4 := by
      rw [Finset.card_image_of_injective _ pRoot_injective]
      simp
    have hSub : S ⊆ (p - P).roots.toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      apply Multiset.mem_toFinset.mpr
      exact (mem_roots hz).mpr (by
        unfold IsRoot
        rw [eval_sub, hEval, sub_self])
    have hCount := calc
      4 = S.card := hCard.symm
      _ ≤ (p - P).roots.toFinset.card := Finset.card_le_card hSub
      _ ≤ (p - P).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - P).natDegree := card_roots' _
      _ ≤ 3 := (natDegree_sub_le _ _).trans (max_le hp hDeg)
    omega
  exact hEq

private theorem lift_coefficient_interpolation (p : ℝ[X]) (hp : p.natDegree ≤ 3) (j : Fin 4) :
    p.coeff (j : ℕ) =
      ∑ i : Fin 4, p.eval (restartFourPRoot i) * liftBasisCoefficient i j := by
  have h := congrArg (fun r : ℝ[X] ↦ r.coeff (j : ℕ)) (lift_interpolation p hp)
  simpa only [finsetSum_coeff, coeff_C_mul, liftBasis_coefficient] using h

/-- The incoming polynomial lift, expressed at the four fixed P roots.
The perturbation coordinates are U, H₀, H₁ and C in that order. -/
noncomputable def prescribedIncomingLift (d : RestartFourAlgebraicData)
    (q a u h₀ h₁ c : ℝ) : ℝ[X] :=
  ∑ i : Fin 4, C (prescribedLiftNodalValue d q a u h₀ h₁ c i) * liftBasis i

theorem prescribedIncomingLift_eval_analyticAt (d : RestartFourAlgebraicData)
    (a u h₀ h₁ c x : ℝ → ℝ) (q : ℝ) (hx : AnalyticAt ℝ x q)
    (hNodes : ∀ i : Fin 4, AnalyticAt ℝ
      (fun r ↦ prescribedLiftNodalValue d r (a r) (u r) (h₀ r) (h₁ r) (c r) i) q) :
    AnalyticAt ℝ
      (fun r ↦ (prescribedIncomingLift d r (a r) (u r) (h₀ r) (h₁ r) (c r)).eval (x r)) q := by
  have hBasis (i : Fin 4) : AnalyticAt ℝ (fun r ↦ (liftBasis i).eval (x r)) q := by
    simp only [liftBasis, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ analyticAt_const.mul (hx.pow _)
  simp only [prescribedIncomingLift, eval_finsetSum, eval_mul, eval_C]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hNodes i).mul (hBasis i)

theorem prescribedIncomingLift_degree (d : RestartFourAlgebraicData) (q a u h₀ h₁ c : ℝ) :
    (prescribedIncomingLift d q a u h₀ h₁ c).natDegree ≤ 3 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine le_trans natDegree_mul_le ?_
  simpa only [natDegree_C, zero_add] using liftBasis_degree i

theorem prescribedIncomingLift_apply (d : RestartFourAlgebraicData) (q a u h₀ h₁ c : ℝ)
    (i : Fin 4) : (prescribedIncomingLift d q a u h₀ h₁ c).eval (restartFourPRoot i) =
      prescribedLiftNodalValue d q a u h₀ h₁ c i := by
  classical
  simp [prescribedIncomingLift, eval_finsetSum, eval_mul, eval_C, liftBasis_evaluation, mul_ite,
    eq_comm]

theorem prescribedIncomingLift_unique (d : RestartFourAlgebraicData) (q a u h₀ h₁ c : ℝ)
    (p : ℝ[X]) (hp : p.natDegree ≤ 3)
    (he : ∀ i : Fin 4, p.eval (restartFourPRoot i) = prescribedLiftNodalValue d q a u h₀ h₁ c i) :
    p = prescribedIncomingLift d q a u h₀ h₁ c := by
  simpa only [he, prescribedIncomingLift] using lift_interpolation p hp

theorem prescribedLiftCoefficientBoundsTight : PrescribedLiftCoefficientBoundsTight := by
  classical
  intro p M hp hM hRoots j
  rw [lift_coefficient_interpolation p hp j]
  calc
    _ ≤ ∑ i : Fin 4, |p.eval (restartFourPRoot i) * liftBasisCoefficient i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, M * 4 := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hRoots i) (liftBasis_coefficient_bound i j) (abs_nonneg _) hM
    _ = _ := by
      norm_num [Fin.sum_univ_succ]
      ring

theorem prescribedLiftCoefficientBounds : PrescribedLiftCoefficientBounds := by
  intro p M hp hM hi j
  apply (prescribedLiftCoefficientBoundsTight p M hp hM hi j).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) hM

theorem prescribedDifferentiatedIncomingLift : PrescribedDifferentiatedIncomingLift := by
  classical
  intro d hd q hq a ha u h₀ h₁ c B p hB hu hp j
  have hEval (i : Fin 4) := prescribedLiftNodalDerivative d hd q hq a ha u h₀ h₁ c B hB hu i
  choose w hW hBound using fun i : Fin 4 ↦
    show ∃ w : ℝ, HasDerivAt (fun b ↦ prescribedLiftNodalValue d q b u h₀ h₁ c i) w a ∧
      |w| ≤ (2 : ℝ) ^ 30 * B from ⟨_, (hEval i).1, (hEval i).2⟩
  have hDeriv : HasDerivAt
      (fun b ↦ ∑ i : Fin 4, prescribedLiftNodalValue d q b u h₀ h₁ c i * liftBasisCoefficient i j)
      (∑ i : Fin 4, w i * liftBasisCoefficient i j) a :=
    HasDerivAt.fun_sum fun i _ ↦ (hW i).mul_const (liftBasisCoefficient i j)
  have hEq : (fun b ↦ ∑ i : Fin 4, prescribedLiftNodalValue d q b u h₀ h₁ c i *
      liftBasisCoefficient i j) =ᶠ[nhds a] (fun b ↦ (p b).coeff (j : ℕ)) := by
    filter_upwards [hp] with b ⟨hDeg, hRoots⟩
    rw [lift_coefficient_interpolation (p b) hDeg j]
    simp only [hRoots]
  refine ⟨_, hDeriv.congr_of_eventuallyEq hEq.symm, ?_⟩
  calc
    _ ≤ ∑ i : Fin 4, |w i * liftBasisCoefficient i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, (2 : ℝ) ^ 30 * B * 4 := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hBound i) (liftBasis_coefficient_bound i j) (abs_nonneg _) (by positivity)
    _ = _ := by norm_num [Fin.sum_univ_succ]; ring

end ForsytheCG

#print axioms ForsytheCG.prescribedLiftCoefficientBounds
#print axioms ForsytheCG.prescribedLiftCoefficientBoundsTight
#print axioms ForsytheCG.prescribedDifferentiatedIncomingLift
#print axioms ForsytheCG.prescribedIncomingLift_unique
#print axioms ForsytheCG.prescribedIncomingLift_eval_analyticAt

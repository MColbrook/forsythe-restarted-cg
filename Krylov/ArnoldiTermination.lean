module
public import Krylov.ArnoldiTerminationContract
public import Krylov.ArnoldiSign

@[expose] public section
noncomputable section
open Polynomial
open scoped BigOperators
namespace ForsytheKrylov.ArnoldiTermination
open HermitianContract

private theorem unit_nonzero {n : ℕ} {u : Vec n} (h : ∑ i, u i^2=1) : u≠0 := by
  rintro rfl; simp at h

theorem dichotomy : ArnoldiTerminationContract.Dichotomy := by
  intro n s x v P hs hr
  by_cases done : v 1=0
  · exact Or.inl done
  right
  let H k := energy x (fun i => v k i^2) (P k)
  have Hn (k) : 0≤H k := Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have opt k (h : v k≠0) : Arnoldi.monicMinimum s x (fun i => v k i^2) (P k) :=
    ⟨(hr.2 k h).1,(hr.2 k h).2.1,(hr.2 k h).2.2.1⟩
  have step k (h : v k≠0) i : v (k+1) i=(P k).eval (x i)*v k i/Real.sqrt (H k) :=
    (hr.2 k h).2.2.2 i
  have start : v 0≠0 := unit_nonzero hr.1
  have init : 0<H 0 := (Hn 0).lt_of_ne' (by
    intro eq; apply done; funext i; simpa [eq] using step 0 start i)
  have all (k) : (∑ i, v k i^2)=1 ∧ 0<H k := by
    induction k with
    | zero => exact ⟨hr.1,init⟩
    | succ k ih =>
      have nz := unit_nonzero ih.1
      have sq i : v (k+1) i^2 = v k i^2*(P k).eval (x i)^2/H k := by
        rw [step k nz,div_pow,Real.sq_sqrt (Hn k),mul_pow,mul_comm]
      have unit : (∑ i,v (k+1) i^2)=1 := by
        simp only [sq,←Finset.sum_div]; exact div_self ih.2.ne'
      refine ⟨unit,(Hn _).lt_of_ne' ?_⟩
      intro hz
      have nn (i : Fin n) : 0≤v (k+1) i^2*(P (k+1)).eval (x i)^2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have term := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp hz
      have pk := opt k nz
      have q := opt (k+1) (unit_nonzero unit)
      have d : (P (k+1) - P k).degree < s := by
        have hp : (P k).IsMonicOfDegree s := ⟨pk.2.1,pk.1⟩
        have hq : (P (k+1)).IsMonicOfDegree s := ⟨q.2.1,q.1⟩
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hq.natDegree_sub_lt (by omega) hp)
      have cross i : v k i^2 * (P k).eval (x i) * (P (k+1)).eval (x i) = 0 := by
        have zero := term i (Finset.mem_univ i)
        rw [sq,div_mul_eq_mul_div] at zero
        have t := (div_eq_zero_iff.mp zero).resolve_right ih.2.ne'
        rcases mul_eq_zero.mp t with t|t
        · rcases mul_eq_zero.mp t with t|t
          · simp [t]
          · have z := (pow_eq_zero_iff (by decide : 2≠0)).mp t; simp [z]
        · have z := (pow_eq_zero_iff (by decide : 2≠0)).mp t; simp [z]
      have orth := Arnoldi.monic_orth pk _ d
      simp only [eval_sub,mul_sub,cross,zero_sub,Finset.sum_neg_distrib,neg_eq_zero] at orth
      apply ih.2.ne'
      change (∑ i,v k i^2*(P k).eval (x i)^2)=0
      simpa only [pow_two,mul_assoc] using orth
  intro k
  have h := opt k (unit_nonzero (all k).1)
  exact ⟨(all k).1,h.1,h.2.1,h.2.2,(all k).2,step k (unit_nonzero (all k).1)⟩

#print axioms dichotomy
end ForsytheKrylov.ArnoldiTermination

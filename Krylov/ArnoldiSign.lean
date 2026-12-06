module
public import Krylov.ArnoldiAffine
public import Krylov.HermitianResidual

/-! # The sign of the positive-spectrum Arnoldi polynomial at zero -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology
namespace ForsytheKrylov.Arnoldi
open Hermitian (energy)
variable {ι : Type*} [Fintype ι]

def monicMinimum (s : ℕ) (x w : ι → ℝ) (P : ℝ[X]) : Prop :=
  P.Monic ∧ P.natDegree = s ∧ ∀ Q : ℝ[X], Q.Monic → Q.natDegree = s →
    energy x w P ≤ energy x w Q

theorem monic_orth {s : ℕ} {x w : ι → ℝ} {P : ℝ[X]} (hm : monicMinimum s x w P)
    (Q : ℝ[X]) (hd : Q.degree < s) : ∑ i, w i*P.eval (x i)*Q.eval (x i) = 0 := by
  let m := ∑ i, w i*P.eval (x i)*Q.eval (x i)
  have hh (t : ℝ) : 0 ≤ energy x w Q*(t*t)+(2*m)*t+0 := by
    have hq : (C t*Q).degree < P.degree := by
      rw [degree_eq_natDegree hm.1.ne_zero,hm.2.1]
      by_cases ht : t=0
      · simp [ht]
      · rwa [degree_C_mul ht]
    have hmon : (P+C t*Q).Monic := by rw [Monic,add_comm,leadingCoeff_add_of_degree_lt hq]; exact hm.1
    have hdeg : (P+C t*Q).natDegree=s := by rw [natDegree_add_eq_left_of_degree_lt hq,hm.2.1]
    have h := hm.2.2 _ hmon hdeg
    have hexp : energy x w (P+C t*Q) = energy x w P + energy x w Q*(t*t)+(2*m)*t := by
      simp only [energy,m,eval_add,eval_mul,eval_C,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hexp] at h; linarith
  have h := discrim_le_zero hh
  simp only [discrim,mul_zero,sub_zero] at h
  change m=0; nlinarith [sq_nonneg m]

theorem left_nonzero {s : ℕ} {x w : ι → ℝ} {P : ℝ[X]} (hm : monicMinimum s x w P)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i) (hmass : 0 < energy x w P)
    (t : ℝ) (ht : t ≤ 0) : P.eval t ≠ 0 := by
  intro he
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr he : X-C t ∣ P)
  have hqn : Q ≠ 0 := by rintro rfl; simp at hQ; exact hm.1.ne_zero hQ
  have hdeg : Q.degree < s := by
    have h := congrArg natDegree hQ
    rw [natDegree_mul (X_sub_C_ne_zero _) hqn,natDegree_X_sub_C,hm.2.1] at h
    rw [degree_eq_natDegree hqn]
    exact_mod_cast (show Q.natDegree < s by omega)
  have horth := monic_orth hm Q hdeg
  have heval i : P.eval (x i) = (x i-t)*Q.eval (x i) := by simp [hQ]
  have hnon i : 0 ≤ w i*P.eval (x i)*Q.eval (x i) := by
    rw [heval,show w i*((x i-t)*Q.eval (x i))*Q.eval (x i) =
        w i*(x i-t)*(Q.eval (x i))^2 by ring]
    exact mul_nonneg (mul_nonneg (hw i) (sub_nonneg.mpr (ht.trans (hx i).le))) (sq_nonneg _)
  have hz i := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnon j)).mp horth i (Finset.mem_univ _)
  have he0 : energy x w P = 0 := by
    apply Finset.sum_eq_zero; intro i _
    rcases mul_eq_zero.mp (hz i) with h | h
    · rcases mul_eq_zero.mp h with h | h <;> simp [h]
    · simp [heval,h]
  exact hmass.ne' he0

/-- The actual monic minimum on positive nodes has sign (-1)^s at zero.
The proof excludes nonpositive roots and applies the intermediate value
theorem to the reflected monic polynomial. -/
theorem sign_zero {s : ℕ} {x w : ι → ℝ} {P : ℝ[X]} (hs : 1 ≤ s)
    (hm : monicMinimum s x w P) (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 ≤ w i)
    (hpos : 0 < energy x w P) : 0 < (-1:ℝ)^s*P.eval 0 := by
  let Q := P.scaleRoots (-1)
  have hmon : Q.Monic := (monic_scaleRoots_iff _).mpr hm.1
  have hdeg : Q.natDegree=s := (natDegree_scaleRoots ..).trans hm.2.1
  have htop := Q.tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [degree_eq_natDegree hmon.ne_zero,hdeg]; exact_mod_cast (by omega : 0 < s))
    (by rw [hmon.leadingCoeff]; norm_num)
  have hv t : Q.eval t = (-1:ℝ)^s*P.eval (-t) := by
    simpa [Q,hm.2.1] using scaleRoots_eval_mul P (-t) (-1)
  suffices ht : 0 < Q.eval 0 by simpa only [hv,neg_zero] using ht
  by_contra! hn
  obtain ⟨t,ht,hP⟩ := ((eventually_ge_atTop (0:ℝ)).and (htop.eventually_gt_atTop 0)).exists
  obtain ⟨v,hv',hz⟩ := (intermediate_value_Icc ht Q.continuous.continuousOn)
    (show 0 ∈ Set.Icc (Q.eval 0) (Q.eval t) from ⟨hn,hP.le⟩)
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))
    (left_nonzero hm hx hw hpos (-v) (neg_nonpos.mpr hv'.1))) ((hv v).symm.trans hz)

end ForsytheKrylov.Arnoldi

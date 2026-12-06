module

public import RestartedCG.FiveNodeProductFactorStatement

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

theorem fiveNodeProductFactor : FiveNodeProductFactor := by
  classical
  intro J Pe Po h hJ hPe hPo hVal
  let Q := Pe * Po - C h
  let D := Lagrange.nodal J id
  have hP : IsMonicOfDegree (Pe * Po) 6 := hPe.mul hPo
  have hQ : IsMonicOfDegree Q 6 := by
    apply (isMonicOfDegree_iff _ _).mpr
    constructor
    · change (Pe * Po - C h).natDegree ≤ 6
      rw [natDegree_sub_C]
      exact hP.natDegree_eq.le
    · change (Pe * Po - C h).coeff 6 = 1
      rw [coeff_sub, coeff_C_of_ne_zero (by decide : (6 : ℕ) ≠ 0), sub_zero]
      exact ((isMonicOfDegree_iff _ _).mp hP).2
  have hDvd : D ∣ Q := by
    change Lagrange.nodal J id ∣ Q
    rw [Lagrange.nodal_eq]
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact pairwise_coprime_X_sub_C (s := id) Function.injective_id hab
    · intro x hx
      apply dvd_iff_isRoot.mpr
      change (Pe * Po - C h).eval x = 0
      simp only [eval_sub, eval_mul, eval_C, hVal x hx, sub_self]
  obtain ⟨R, hR⟩ := hDvd
  have hD : IsMonicOfDegree D 5 := ⟨Lagrange.natDegree_nodal.trans hJ, Lagrange.nodal_monic⟩
  have hR' : IsMonicOfDegree R 1 := hD.of_mul_left (hR ▸ hQ)
  refine ⟨-R.coeff 0, ?_⟩
  calc
    Q = D * R := hR
    _ = D * (X - C (-R.coeff 0)) := by rw [hR'.monic.eq_X_add_C hR'.natDegree_eq]; simp

end RestartedCG

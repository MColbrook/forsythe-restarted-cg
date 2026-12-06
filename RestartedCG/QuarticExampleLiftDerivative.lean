module

public import RestartedCG.QuarticExampleLiftDerivativeStatement
public import RestartedCG.QuarticExampleLiftRootBounds

@[expose] public section


open Polynomial
open scoped BigOperators

namespace ForsytheCG

open ProofProject

theorem prescribedLiftNodalDerivative : PrescribedLiftNodalDerivative := by
  classical
  intro d hd q hq a ha u h₀ h₁ c B hB hu i
  dsimp only
  let Δ := restartFourDelta d q
  let r := restartFourPRoot i
  let Qr := (restartFourQ q).eval r
  obtain ⟨hr, hGap, hQ⟩ := prescribedLiftRootSeparation q hq a ha i
  have hNe : r - a ≠ 0 := by
    intro h
    change 1 / 2 < |r - a| at hGap
    norm_num [h] at hGap
  have hA : |a| ≤ 1 := by
    rcases ha with ⟨hal, hau⟩
    norm_num [restartFourAlphaInterval] at hal hau
    exact abs_le.mpr ⟨by linarith only [hal], by linarith only [hau]⟩
  constructor
  · have hNum := (Δ.hasDerivAt a).const_sub (Δ.eval r)
    have hDen := (hasDerivAt_id a).const_sub r
    have hd := hNum.div hDen hNe
    have hl := ((hd.mul_const u).const_add (Δ.eval r * (h₀ + h₁ * r) + c)).div_const Qr
    simpa [prescribedLiftNodalValue, Δ, r, Qr, id_eq, Pi.div_apply,
      sub_sub_eq_add_sub, add_sub_assoc] using hl
  have hcore := hd
  obtain ⟨_, _, _, _, _, hAll, _⟩ := hcore
  obtain ⟨_, _, _, _, _, _, _, hCore, _⟩ := hAll q hq
  have hξ (j : Fin 6) : |restartFourCoreRoot d q j| ≤ 5 :=
    abs_le.mpr ⟨by linarith only [(hCore j).2.2.1], (hCore j).2.2.2.le⟩
  have hFactor (x : ℝ) (hx : |x| ≤ 5) (j : Fin 6) :
      |x - restartFourCoreRoot d q j| ≤ 10 := (abs_sub _ _).trans (by linarith only [hξ j, hx])
  have hΔ (x : ℝ) (hx : |x| ≤ 5) : |Δ.eval x| ≤ (2 : ℝ) ^ 20 := by
    change |(restartFourDelta d q).eval x| ≤ _
    rw [restartFourDelta, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hFactor x hx j)).trans
      (by norm_num)
  have hΔ' : |Δ.derivative.eval a| ≤ (2 : ℝ) ^ 20 := by
    change |(restartFourDelta d q).derivative.eval a| ≤ _
    rw [restartFourDelta, derivative_prod_finset, eval_finsetSum]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod,
      eval_sub, eval_X, eval_C]
    have hSum : |∑ i : Fin 6, ∏ j ∈ Finset.univ.erase i, (a - restartFourCoreRoot d q j)| ≤
        ∑ i : Fin 6, (10 : ℝ) ^ 5 := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.abs_prod]
      apply (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hFactor a (hA.trans (by norm_num)) j)).trans
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    exact hSum.trans (by norm_num)
  have hSub : |r - a| ≤ 5 := (abs_sub _ _).trans (by linarith only [hr, hA])
  have hResid : |-(Δ.derivative.eval a) * (r - a) + (Δ.eval r - Δ.eval a)| ≤ (2 : ℝ) ^ 23 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg]
    apply (add_le_add (mul_le_mul hΔ' hSub (abs_nonneg _) (by positivity))
      ((abs_sub _ _).trans (add_le_add (hΔ r (hr.trans (by norm_num))) (hΔ a (hA.trans (by norm_num)))))).trans
    norm_num
  have hRatio : |(-(Δ.derivative.eval a) * (r - a) + (Δ.eval r - Δ.eval a)) / (r - a) ^ 2| ≤
      (2 : ℝ) ^ 25 := by
    rw [abs_div, abs_pow]
    apply (div_le_iff₀ (sq_pos_of_ne_zero (abs_ne_zero.mpr hNe))).2
    exact hResid.trans (by nlinarith only [hGap, sq_nonneg (|r - a| - 1 / 2)])
  have hFinal : 0 < |Qr| := zero_lt_one.trans hQ
  rw [abs_div, abs_mul]
  apply (div_le_iff₀ hFinal).2
  exact (mul_le_mul hRatio hu (abs_nonneg _) (by positivity)).trans
    (by nlinarith only [hB, hQ, mul_nonneg hB (sub_nonneg.mpr hQ.le)])

end ForsytheCG

#print axioms ForsytheCG.prescribedLiftNodalDerivative

module

public import RestartedCG.QuarticReducedStatement
public import RestartedCG.HopfReduction

@[expose] public section


/-! The quartic input, root and weight bounds, and crossing formula are due to Colbrook,
Stepaniants and Townsend. The Lean source revision is
`8d1b0c0545a77b40245e84705aa7d273e6c81e62`. -/

namespace RestartedCG

open ProofProject Polynomial Matrix

theorem quarticReducedCharpoly : quarticReducedCharpolyStatement := by
  intro d q hd hq
  rcases hd with ⟨_, _, _, _, _, hall, _, _, _, _, _, _, _, _, _, _⟩
  rcases hall q hq with
    ⟨_, _, _, _, hcrit, _, _, hweights, _, _, _, _, _, _, _, _, _⟩
  have hdelta : (restartFourDelta d q).eval (d.alpha q) ≠ 0 := by
    rw [restartFourDelta, eval_prod, Finset.prod_ne_zero_iff]
    intro i _
    simp only [eval_sub, eval_X, eval_C]
    apply sub_ne_zero.mpr
    intro hi
    have hw := (hweights i).1
    simp [restartFourWeightP, ← hi] at hw
    norm_num at hw
  have hk : restartFourKappa d q (d.alpha q) ≠ 0 := by
    unfold restartFourKappa
    exact div_ne_zero (mul_ne_zero (by norm_num) hdelta) (by norm_num [restartFourC])
  simp only [quarticReducedLinearization]
  rw [hopfReducedCharpoly _ hk]
  · rfl
  · simpa only [Fin.sum_univ_two, Matrix.of_apply] using hcrit.1
  · simpa only [Fin.sum_univ_two, Matrix.of_apply] using hcrit.2 0
  · simpa only [Fin.sum_univ_two, Matrix.of_apply] using hcrit.2 1

theorem quarticReducedAtHopf : quarticReducedAtHopfStatement := by
  intro d hd
  have h := hd
  rcases h with ⟨_, _, _, _, _, _, hq, _, _, _, htrace, hconstant,
    homegaLower, homegaUpper, hcrossing, _⟩
  refine ⟨?_, homegaLower, homegaUpper, hcrossing⟩
  rw [quarticReducedCharpoly d d.qStar hd hq]
  dsimp only
  rw [htrace, hconstant]
  simp only [map_neg, map_mul, map_add, map_one, map_ofNat, map_pow]
  ring

end RestartedCG

#print axioms RestartedCG.quarticReducedCharpoly
#print axioms RestartedCG.quarticReducedAtHopf

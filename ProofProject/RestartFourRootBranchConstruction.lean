module

public import ProofProject.RestartFourRootCollarCertificates
public import ProofProject.RestartFourPolynomialInfrastructure

@[expose] public section


/-!
# Exact restart-four root branches

The kernel-checked collars are converted here into analytic, strictly ordered
root functions.  No further numerical computation is used.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

theorem restartFourMinusRootBranch_spec
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    restartFourMinusRootBranch q i ∈ restartFourMinusRootCollar i ∧
      restartFourMinusParameterMap (restartFourMinusRootBranch q i) = q := by
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  rcases restartFourMinusRootCollarData i with h | h
  · simpa [restartFourMinusRootBranch, restartFourMinusRootCollar] using
      uniqueInverseIn_spec (h.existsUnique_preimage hq')
  · simpa [restartFourMinusRootBranch, restartFourMinusRootCollar] using
      uniqueInverseIn_spec (h.existsUnique_preimage hq')

theorem restartFourPlusRootBranch_spec
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    restartFourPlusRootBranch q i ∈ restartFourPlusRootCollar i ∧
      restartFourPlusParameterMap (restartFourPlusRootBranch q i) = q := by
  have hq' : q ∈ Icc
      (-1851888497035 / 1000000000000 : ℝ)
      (-1851888497033 / 1000000000000 : ℝ) := by
    simpa [restartFourQInterval] using hq
  rcases restartFourPlusRootCollarData i with h | h
  · simpa [restartFourPlusRootBranch, restartFourPlusRootCollar] using
      uniqueInverseIn_spec (h.existsUnique_preimage hq')
  · simpa [restartFourPlusRootBranch, restartFourPlusRootCollar] using
      uniqueInverseIn_spec (h.existsUnique_preimage hq')

theorem restartFourMinusRootBranch_analyticOnNhd (i : Fin 8) :
    AnalyticOnNhd ℝ (fun q ↦ restartFourMinusRootBranch q i)
      restartFourQInterval := by
  rcases restartFourMinusRootCollarData i with h | h
  · simpa [restartFourMinusRootBranch, restartFourMinusRootCollar,
      restartFourQInterval] using h.analyticOnNhd_uniqueInverseIn
  · simpa [restartFourMinusRootBranch, restartFourMinusRootCollar,
      restartFourQInterval] using h.analyticOnNhd_uniqueInverseIn

theorem restartFourPlusRootBranch_analyticOnNhd (i : Fin 8) :
    AnalyticOnNhd ℝ (fun q ↦ restartFourPlusRootBranch q i)
      restartFourQInterval := by
  rcases restartFourPlusRootCollarData i with h | h
  · simpa [restartFourPlusRootBranch, restartFourPlusRootCollar,
      restartFourQInterval] using h.analyticOnNhd_uniqueInverseIn
  · simpa [restartFourPlusRootBranch, restartFourPlusRootCollar,
      restartFourQInterval] using h.analyticOnNhd_uniqueInverseIn

theorem restartFourMinusRootBranch_analyticOnNhd_pi :
    AnalyticOnNhd ℝ restartFourMinusRootBranch restartFourQInterval := by
  exact AnalyticOnNhd.pi restartFourMinusRootBranch_analyticOnNhd

theorem restartFourPlusRootBranch_analyticOnNhd_pi :
    AnalyticOnNhd ℝ restartFourPlusRootBranch restartFourQInterval := by
  exact AnalyticOnNhd.pi restartFourPlusRootBranch_analyticOnNhd

private theorem restartFourMinusRootCollar_separated_from_q (i : Fin 8) :
    restartFourMinusRootUpper i <
        (-1851888497035 / 1000000000000 : ℝ) ∨
      (-1851888497033 / 1000000000000 : ℝ) <
        restartFourMinusRootLower i := by
  fin_cases i <;>
    norm_num [restartFourMinusRootLower, restartFourMinusRootUpper]

private theorem restartFourPlusRootCollar_separated_from_q (i : Fin 8) :
    restartFourPlusRootUpper i <
        (-1851888497035 / 1000000000000 : ℝ) ∨
      (-1851888497033 / 1000000000000 : ℝ) <
        restartFourPlusRootLower i := by
  fin_cases i <;>
    norm_num [restartFourPlusRootLower, restartFourPlusRootUpper]

private theorem restartFourMinusRootCollar_ne_q
    {q t : ℝ} (hq : q ∈ restartFourQInterval) {i : Fin 8}
    (ht : t ∈ restartFourMinusRootCollar i) : t ≠ q := by
  rcases restartFourMinusRootCollar_separated_from_q i with h | h
  · exact (ht.2.trans (h.trans_le hq.1)).ne
  · exact (hq.2.trans_lt (h.trans ht.1)).ne'

private theorem restartFourPlusRootCollar_ne_q
    {q t : ℝ} (hq : q ∈ restartFourQInterval) {i : Fin 8}
    (ht : t ∈ restartFourPlusRootCollar i) : t ≠ q := by
  rcases restartFourPlusRootCollar_separated_from_q i with h | h
  · exact (ht.2.trans (h.trans_le hq.1)).ne
  · exact (hq.2.trans_lt (h.trans ht.1)).ne'

theorem restartFourR_eval_minusRootBranch_ne_zero
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    restartFourR.eval (restartFourMinusRootBranch q i) ≠ 0 := by
  have hspec := restartFourMinusRootBranch_spec hq i
  intro hzero
  apply restartFourMinusRootCollar_ne_q hq hspec.1
  calc
    restartFourMinusRootBranch q i =
        restartFourMinusParameterMap (restartFourMinusRootBranch q i) := by
          simp [restartFourMinusParameterMap, hzero]
    _ = q := hspec.2

theorem restartFourR_eval_plusRootBranch_ne_zero
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    restartFourR.eval (restartFourPlusRootBranch q i) ≠ 0 := by
  have hspec := restartFourPlusRootBranch_spec hq i
  intro hzero
  apply restartFourPlusRootCollar_ne_q hq hspec.1
  calc
    restartFourPlusRootBranch q i =
        restartFourPlusParameterMap (restartFourPlusRootBranch q i) := by
          simp [restartFourPlusParameterMap, hzero]
    _ = q := hspec.2

theorem restartFourFminus_eval_minusRootBranch
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    (restartFourFminus q).eval (restartFourMinusRootBranch q i) = 0 := by
  rw [restartFourFminus_eval_eq_R_mul_parameterDiff
    (restartFourR_eval_minusRootBranch_ne_zero hq i)]
  rw [(restartFourMinusRootBranch_spec hq i).2, sub_self, mul_zero]

theorem restartFourFplus_eval_plusRootBranch
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    (restartFourFplus q).eval (restartFourPlusRootBranch q i) = 0 := by
  rw [restartFourFplus_eval_eq_R_mul_parameterDiff
    (restartFourR_eval_plusRootBranch_ne_zero hq i)]
  rw [(restartFourPlusRootBranch_spec hq i).2, sub_self, mul_zero]

private theorem restartFourMinusRootCollars_adjacent (i : Fin 7) :
    restartFourMinusRootUpper i.castSucc <
      restartFourMinusRootLower i.succ := by
  fin_cases i
  · change (-1023335837365707 / 268435456000000 : ℝ) <
      -312697324200309 / 134217728000000
    norm_num
  · change (-1250789296801233 / 536870912000000 : ℝ) <
      -1989573272101353 / 1073741824000000
    norm_num
  · change (-3979146544195697 / 2147483648000000 : ℝ) <
      -182245351494021 / 536870912000000
    norm_num
  · change (-1457962811952159 / 4294967296000000 : ℝ) <
      45058325692297 / 67108864000000
    norm_num
  · change (72093321107677 / 107374182400000 : ℝ) <
      1618150555071521 / 1073741824000000
    norm_num
  · change (404537638767881 / 268435456000000 : ℝ) <
      2351815971925777 / 1073741824000000
    norm_num
  · change (940726388770311 / 429496729600000 : ℝ) <
      297105496968041927 / 68719476736000000
    norm_num

private theorem restartFourPlusRootCollars_adjacent (i : Fin 7) :
    restartFourPlusRootUpper i.castSucc <
      restartFourPlusRootLower i.succ := by
  fin_cases i
  · change (-52394061135446959 / 13743895347200000 : ℝ) <
      -5005911073587099 / 2147483648000000
    norm_num
  · change (-2502955536793543 / 1073741824000000 : ℝ) <
      -3974657903163 / 2147483648000
    norm_num
  · change (-248416118944189 / 134217728000000 : ℝ) <
      -36740865558643 / 107374182400000
    norm_num
  · change (-367408655586421 / 1073741824000000 : ℝ) <
      181291781819299 / 268435456000000
    norm_num
  · change (145033425455441 / 214748364800000 : ℝ) <
      201854570613319 / 134217728000000
    norm_num
  · change (322967312981311 / 214748364800000 : ℝ) <
      4705817969910359 / 2147483648000000
    norm_num
  · change (117645449247759 / 53687091200000 : ℝ) <
      594208473991972513 / 137438953472000000
    norm_num

theorem restartFourMinusRootBranch_strictMono
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    StrictMono (restartFourMinusRootBranch q) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have hi := (restartFourMinusRootBranch_spec hq i.castSucc).1
  have hj := (restartFourMinusRootBranch_spec hq i.succ).1
  exact hi.2.trans ((restartFourMinusRootCollars_adjacent i).trans hj.1)

theorem restartFourPlusRootBranch_strictMono
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    StrictMono (restartFourPlusRootBranch q) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have hi := (restartFourPlusRootBranch_spec hq i.castSucc).1
  have hj := (restartFourPlusRootBranch_spec hq i.succ).1
  exact hi.2.trans ((restartFourPlusRootCollars_adjacent i).trans hj.1)

theorem restartFourFminus_orderedRootFactorization
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    IsOrderedEightRootFactorization (restartFourFminus q)
      (restartFourMinusRootBranch q) := by
  exact isOrderedEightRootFactorization_of_monic_of_roots
    (restartFourFminus_isMonicOfDegree q).monic
    (restartFourFminus_isMonicOfDegree q).natDegree_eq
    (restartFourMinusRootBranch_strictMono hq)
    (restartFourFminus_eval_minusRootBranch hq)

theorem restartFourFplus_orderedRootFactorization
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    IsOrderedEightRootFactorization (restartFourFplus q)
      (restartFourPlusRootBranch q) := by
  exact isOrderedEightRootFactorization_of_monic_of_roots
    (restartFourFplus_isMonicOfDegree q).monic
    (restartFourFplus_isMonicOfDegree q).natDegree_eq
    (restartFourPlusRootBranch_strictMono hq)
    (restartFourFplus_eval_plusRootBranch hq)

end

end ProofProject

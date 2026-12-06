module

public import RestartedCG.QuarticExampleCoreLiftBoxesStatement
public import ProofProject.RestartFourRootBranchConstruction

@[expose] public section


open Polynomial
open scoped BigOperators

namespace ForsytheCG

open ProofProject

private noncomputable def coreLo : Fin 6 → ℝ := ![-4, -5/2, -1/2, 1/2, 2, 4]
private noncomputable def coreHi : Fin 6 → ℝ := ![-3, -2, 0, 1, 5/2, 5]
private noncomputable def criticalGap : Fin 6 → ℝ := ![5, 3, 1, 1, 3, 5]

private noncomputable def pRootGap (i : Fin 4) : Fin 6 → ℝ :=
  match i.val with
  | 0 => ![1, 2, 4, 5, 7, 9]
  | 1 => ![4, 3, 1, 2, 3, 6]
  | 2 => ![6, 5, 3, 2, 1, 4]
  | _ => ![7, 5, 3, 2, 1, 3]

theorem prescribedCoreLiftBoxes : PrescribedCoreLiftBoxes := by
  intro α c v qStar omega
  dsimp only
  intro q hq a ha
  let d := restartFourDataOf α c v qStar omega
  have hCore (j : Fin 6) :
      coreLo j ≤ restartFourCoreRoot d q j ∧ restartFourCoreRoot d q j ≤ coreHi j := by
    have h := (restartFourMinusRootBranch_spec hq (restartFourCoreIndex j)).1
    change coreLo j ≤ restartFourMinusRootBranch q (restartFourCoreIndex j) ∧
      restartFourMinusRootBranch q (restartFourCoreIndex j) ≤ coreHi j
    have hlo : coreLo j ≤ restartFourMinusRootLower (restartFourCoreIndex j) := by
      fin_cases j
      · norm_num [coreLo, restartFourCoreIndex, restartFourMinusRootLower]
      · norm_num [coreLo, restartFourCoreIndex, restartFourMinusRootLower]
      · change (-1 : ℝ) / 2 ≤ restartFourMinusRootLower ⟨3, by decide⟩
        norm_num [restartFourMinusRootLower]
      · change (1 / 2 : ℝ) ≤ restartFourMinusRootLower ⟨4, by decide⟩
        norm_num [restartFourMinusRootLower]
      · change (2 : ℝ) ≤ restartFourMinusRootLower ⟨6, by decide⟩
        norm_num [restartFourMinusRootLower]
      · change (4 : ℝ) ≤ restartFourMinusRootLower ⟨7, by decide⟩
        norm_num [restartFourMinusRootLower]
    have hhi : restartFourMinusRootUpper (restartFourCoreIndex j) ≤ coreHi j := by
      fin_cases j
      · norm_num [coreHi, restartFourCoreIndex, restartFourMinusRootUpper]
      · norm_num [coreHi, restartFourCoreIndex, restartFourMinusRootUpper]
      · change restartFourMinusRootUpper ⟨3, by decide⟩ ≤ 0
        norm_num [restartFourMinusRootUpper]
      · change restartFourMinusRootUpper ⟨4, by decide⟩ ≤ 1
        norm_num [restartFourMinusRootUpper]
      · change restartFourMinusRootUpper ⟨6, by decide⟩ ≤ 5 / 2
        norm_num [restartFourMinusRootUpper]
      · change restartFourMinusRootUpper ⟨7, by decide⟩ ≤ 5
        norm_num [restartFourMinusRootUpper]
    exact ⟨hlo.trans h.1.le, h.2.le.trans hhi⟩
  rcases ha with ⟨hal, hau⟩
  refine ⟨?_, ?_, ?_⟩
  · have hBound (j : Fin 6) : |a - restartFourCoreRoot d q j| ≤ criticalGap j := by
      obtain ⟨hlo, hhi⟩ := hCore j
      fin_cases j <;> apply abs_le.mpr <;> constructor <;>
        norm_num [coreLo, coreHi, criticalGap, restartFourAlphaInterval]
          at hlo hhi hal hau ⊢ <;> linarith only [hhi, hlo, hal, hau]
    change |(restartFourDelta d q).eval a| ≤ _
    rw [restartFourDelta, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hBound j)).trans
      (by norm_num [criticalGap, Fin.prod_univ_succ])
  · intro j
    obtain ⟨hlo, hhi⟩ := hCore j
    change 1 / 8 ≤ |restartFourCoreRoot d q j - a|
    fin_cases j <;> norm_num [coreLo, coreHi, restartFourAlphaInterval] at hlo hhi hal hau ⊢ <;>
      first
      | apply le_trans _ (le_abs_self _); linarith only [hlo, hhi, hal, hau]
      | apply le_trans _ (neg_le_abs _); linarith only [hlo, hhi, hal, hau]
  · intro i
    have hBound (j : Fin 6) : |restartFourPRoot i - restartFourCoreRoot d q j| ≤ pRootGap i j := by
      obtain ⟨hlo, hhi⟩ := hCore j
      fin_cases i <;> fin_cases j <;> apply abs_le.mpr <;> constructor <;>
        norm_num [pRootGap, coreLo, coreHi, restartFourPRoot] at hlo hhi ⊢ <;>
        linarith only [hlo, hhi]
    change |(restartFourDelta d q).eval (restartFourPRoot i)| ≤ _
    rw [restartFourDelta, eval_prod, Finset.abs_prod]
    simp only [eval_sub, eval_X, eval_C]
    apply (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hBound j)).trans
    fin_cases i <;> norm_num [pRootGap, Fin.prod_univ_succ]

end ForsytheCG

#print axioms ForsytheCG.prescribedCoreLiftBoxes

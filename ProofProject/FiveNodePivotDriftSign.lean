module

public import ProofProject.FiveNodeSignBounds

@[expose] public section


/-!
# Sign of the five-node pivot increment
-/

namespace ProofProject

noncomputable section

open scoped BigOperators

/-- At the conservative relative-displacement threshold `1/32`, the exact
five-node pivot increment has the sign of the reciprocal-moment normal; a
zero normal gives an exact fixed return. -/
theorem fiveNode_returnedPivotIncrement_sign
    {lam w wplus : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i) (hwplus : ∀ i, 0 < wplus i)
    (hsumw : ∑ i : Fin 5, w i = 1)
    (hgap : ∀ i, lam i - fiveNodePivot lam w ≠ 0)
    (hreturn : ∀ i, wplus i = w i *
      (1 - fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)) ^ 2 /
      fiveNodeReturnNormalization lam w)
    (hsmall : ∀ i,
      |fiveNodePivotDisplacement lam w /
        (lam i - fiveNodePivot lam w)| ≤ 1 / 32) :
    let A := fiveNodeMomentNormal lam w (fiveNodePivot lam w)
    (0 < A → fiveNodePivot lam w < fiveNodePivot lam wplus) ∧
      (A < 0 → fiveNodePivot lam wplus < fiveNodePivot lam w) ∧
      (A = 0 → fiveNodePivot lam wplus = fiveNodePivot lam w) := by
  dsimp only
  let theta := fiveNodePivot lam w
  let thetaPlus := fiveNodePivot lam wplus
  let A := fiveNodeMomentNormal lam w theta
  let B := fiveNodeMomentCurvature lam w theta
  let delta := fiveNodePivotDisplacement lam w
  let Nret := fiveNodeReturnNormalization lam w
  have hBpos : 0 < B := by
    have hterm (i : Fin 5) : 0 < w i / (lam i - theta) ^ 2 :=
      div_pos (hw i) (sq_pos_of_ne_zero (by
        simpa [theta] using hgap i))
    change 0 < ∑ i : Fin 5, w i / (lam i - theta) ^ 2
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le)
        (Finset.mem_univ 0))
  have hestimate :
      |(thetaPlus - theta) - 2 * delta| ≤ (1 / 32) * |delta| := by
    simpa [theta, thetaPlus, delta] using
      (fiveNode_abs_returnedPivotIncrement_sub_two_displacement_le
        hlam hw hwplus hgap hBpos.ne' hreturn
        (eps := (1 : ℝ) / 32) (by norm_num) hsmall)
  have hzeroFixed (hA : A = 0) : thetaPlus = theta := by
    have hA' :
        fiveNodeMomentNormal lam w (fiveNodePivot lam w) = 0 := by
      simpa [A, theta] using hA
    have hdelta : delta = 0 := by
      simp [delta, fiveNodePivotDisplacement, hA']
    have hN : Nret = 1 := by
      simp [Nret, fiveNodeReturnNormalization, hA']
    have hdelta' : fiveNodePivotDisplacement lam w = 0 := by
      simpa [delta] using hdelta
    have hN' : fiveNodeReturnNormalization lam w = 1 := by
      simpa [Nret] using hN
    have hwEq : wplus = w := by
      funext i
      rw [hreturn i]
      simp [hdelta', hN']
    simp [theta, thetaPlus, hwEq]
  refine ⟨?_, ?_, hzeroFixed⟩
  · intro hA
    have hdelta : 0 < delta := by
      dsimp [delta, fiveNodePivotDisplacement, A, B]
      exact div_pos hA hBpos
    have hlower := (abs_le.mp hestimate).1
    rw [abs_of_pos hdelta] at hlower
    linarith
  · intro hA
    have hdelta : delta < 0 := by
      dsimp [delta, fiveNodePivotDisplacement, A, B]
      exact div_neg_of_neg_of_pos hA hBpos
    have hupper := (abs_le.mp hestimate).2
    rw [abs_of_neg hdelta] at hupper
    linarith

end

end ProofProject

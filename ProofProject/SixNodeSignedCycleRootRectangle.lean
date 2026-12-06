module

public import ProofProject.ThreeStepOmegaCycle
public import ProofProject.SixNodeFixedCycleSigns

@[expose] public section


/-!
# Six-node root rectangles from an actual signed restart-three two-cycle

The squared-weight return alone loses the sign of the two-block multiplier.
Here the two signed one-block equations retain it.  Their two minus signs
cancel, giving the common positive nodal product

`sqrt (threeStepEnergy lam y) * sqrt (threeStepEnergy lam z)`.

This supplies the positive orientation required by
`SixNodeFixedCycleSigns`, after which both canonical recovered phases have
their second-kind roots in the two strict rectangle intervals.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

/-- The two signed-map equations fix the positive orientation of the
two-block cubic product at every active coordinate. -/
theorem threeStepSignedMap_twoCycle_product_eq_on_active
    {lam y z : Fin 6 → ℝ}
    (hyH : 0 < threeStepEnergy lam y)
    (hzH : 0 < threeStepEnergy lam z)
    (hyz : z = threeStepSignedMap lam y)
    (hzy : y = threeStepSignedMap lam z)
    {i : Fin 6} (hi : y i ≠ 0) :
    threeStepEval lam y (lam i) * threeStepEval lam z (lam i) =
      Real.sqrt (threeStepEnergy lam y) *
        Real.sqrt (threeStepEnergy lam z) := by
  have hzcoord := congrFun hyz i
  change z i = -(threeStepEval lam y (lam i) * y i) /
    Real.sqrt (threeStepEnergy lam y) at hzcoord
  have hycoord := congrFun hzy i
  change y i = -(threeStepEval lam z (lam i) * z i) /
    Real.sqrt (threeStepEnergy lam z) at hycoord
  rw [hzcoord] at hycoord
  have hysqrt : Real.sqrt (threeStepEnergy lam y) ≠ 0 :=
    (Real.sqrt_pos.2 hyH).ne'
  have hzsqrt : Real.sqrt (threeStepEnergy lam z) ≠ 0 :=
    (Real.sqrt_pos.2 hzH).ne'
  field_simp [hysqrt, hzsqrt] at hycoord
  simpa [mul_comm, mul_left_comm, mul_assoc] using hycoord.symm

/-- Two actual restart-three blocks returning to the starting signed state
have the positively oriented common cubic product. -/
theorem threeStepSpectralBlock_twoCycle_product_eq_on_active
    {lam y z : Fin 6 → ℝ}
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzy : IsThreeStepSpectralBlock lam z y)
    {i : Fin 6} (hi : y i ≠ 0) :
    threeStepEval lam y (lam i) * threeStepEval lam z (lam i) =
      Real.sqrt (threeStepEnergy lam y) *
        Real.sqrt (threeStepEnergy lam z) := by
  exact threeStepSignedMap_twoCycle_product_eq_on_active
    (isThreeStepSpectralBlock_energy_pos hyz)
    (isThreeStepSpectralBlock_energy_pos hzy)
    (isThreeStepSpectralBlock_eq_signedMap hyz)
    (isThreeStepSpectralBlock_eq_signedMap hzy) hi

/-- In a signed two-cycle, full activity of the first phase implies full
activity of the second phase. -/
theorem threeStepSpectralBlock_twoCycle_second_active
    {lam y z : Fin 6 → ℝ}
    (hzy : IsThreeStepSpectralBlock lam z y)
    (hy : ∀ i : Fin 6, y i ≠ 0) :
    ∀ i : Fin 6, z i ≠ 0 := by
  intro i hzi
  have hi := isThreeStepSpectralBlock_eq hzy i
  rw [hzi] at hi
  simp at hi
  exact hy i hi

/-- Complete orbit package for a positive six-node signed two-cycle.
It constructs the two canonical recovered phases, identifies the positive
fixed-sheet constant, proves both cubic sign patterns, and locates both
second-kind root pairs in the strict rectangle.

Full activity is stated on `y`; the reverse signed block forces it on `z`.
-/
theorem exists_positiveCanonicalSixNodeSignedTwoCycle_rootRectangles
    {lam y z : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hy : ∀ i : Fin 6, y i ≠ 0)
    (hyz : IsThreeStepSpectralBlock lam y z)
    (hzy : IsThreeStepSpectralBlock lam z y) :
    ∃ phaseY phaseZ : SixNodeFactorPhase lam,
      IsSixNodeCanonicalFactorPhase lam (spectralWeight y) phaseY ∧
      IsSixNodeCanonicalFactorPhase lam (spectralWeight z) phaseZ ∧
      ∃ C : ℝ, 0 < C ∧
        phaseY.cubic * phaseZ.cubic =
          sixNodeNodalPolynomial lam + Polynomial.C C ∧
        SixNodeFixedSheetCubicSigns lam phaseY.cubic ∧
        SixNodeFixedSheetCubicSigns lam phaseZ.cubic ∧
        (∃ rhoY ∈ Ioo (lam 1) (lam 2),
          ∃ sigmaY ∈ Ioo (lam 3) (lam 4),
            phaseY.secondKind =
              (X - Polynomial.C rhoY) * (X - Polynomial.C sigmaY)) ∧
        (∃ rhoZ ∈ Ioo (lam 1) (lam 2),
          ∃ sigmaZ ∈ Ioo (lam 3) (lam 4),
            phaseZ.secondKind =
              (X - Polynomial.C rhoZ) * (X - Polynomial.C sigmaZ)) := by
  have hz : ∀ i : Fin 6, z i ≠ 0 :=
    threeStepSpectralBlock_twoCycle_second_active hzy hy
  have hwy : ∀ i : Fin 6, 0 < spectralWeight y i := by
    intro i
    exact sq_pos_of_ne_zero (hy i)
  have hwz : ∀ i : Fin 6, 0 < spectralWeight z i := by
    intro i
    exact sq_pos_of_ne_zero (hz i)
  obtain ⟨phaseY, hphaseY⟩ :=
    exists_sixNodeCanonicalFactorPhase hord.injective hwy
  obtain ⟨phaseZ, hphaseZ⟩ :=
    exists_sixNodeCanonicalFactorPhase hord.injective hwz
  let C : ℝ := Real.sqrt (threeStepEnergy lam y) *
    Real.sqrt (threeStepEnergy lam z)
  have hC : 0 < C := by
    exact mul_pos
      (Real.sqrt_pos.2 (isThreeStepSpectralBlock_energy_pos hyz))
      (Real.sqrt_pos.2 (isThreeStepSpectralBlock_energy_pos hzy))
  have hprod : ∀ i : Fin 6,
      phaseY.cubic.eval (lam i) * phaseZ.cubic.eval (lam i) = C := by
    intro i
    rw [hphaseY.cubic_eq, hphaseZ.cubic_eq,
      sixNodeCanonicalCubic_eval, sixNodeCanonicalCubic_eval,
      threeStepWeightEval_spectralWeight, threeStepWeightEval_spectralWeight]
    exact threeStepSpectralBlock_twoCycle_product_eq_on_active hyz hzy (hy i)
  have hfixed : phaseY.cubic * phaseZ.cubic =
      sixNodeNodalPolynomial lam + Polynomial.C C :=
    sixNode_fixedSheet_of_product_at_nodes hord.injective
      phaseY.cubic_monic phaseZ.cubic_monic hprod
  have hsigns : SixNodeFixedSheetCubicSigns lam phaseY.cubic ∧
      SixNodeFixedSheetCubicSigns lam phaseZ.cubic :=
    positiveCanonicalSixNodeFixedPair_cubicSigns
      hord hwy hwz hphaseY hphaseZ hC hfixed
  have hrectY := hphaseY.exists_secondKind_rootRectangle
    hord hwy hsigns.1
  have hrectZ := hphaseZ.exists_secondKind_rootRectangle
    hord hwz hsigns.2
  exact ⟨phaseY, phaseZ, hphaseY, hphaseZ, C, hC, hfixed,
    hsigns.1, hsigns.2, hrectY, hrectZ⟩

end

end ProofProject

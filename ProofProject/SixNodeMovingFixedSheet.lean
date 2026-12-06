module

public import ProofProject.SixNodeActualRootCurvatureBridge

@[expose] public section


/-!
# Recentring the six-node normal chart on the moving fixed sheet

The explicit factor chart uses `(H,K,U)` coordinates. To apply a normal
Taylor estimate at a point whose tangential `(H,K)` coordinates vary, one
needs the converse of the usual fixed-sheet calculation: on the positive
regular chart, `U = 0` already forces the exact two-block fixed-sheet
identity. This module gives that algebraic converse.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

/-- Delete only the two affine-normal coordinates, retaining the energy and
monic-quadratic coordinates. -/
def sixNodeFactorCoordinateFixedBase
    (x : SixNodeFactorCoordinateSpace) : SixNodeFactorCoordinateSpace :=
  (x.1, x.2.1, 0)

theorem continuous_sixNodeFactorCoordinateFixedBase :
    Continuous sixNodeFactorCoordinateFixedBase := by
  change Continuous (fun x : SixNodeFactorCoordinateSpace ↦ (x.1, x.2.1, 0))
  fun_prop

@[simp]
theorem sixNodeFactorCoordinateFixedBase_explicit_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeFactorCoordinateFixedBase
        (sixNodeExplicitFactorCoordinates lam w) =
      sixNodeExplicitFactorCoordinates lam w := by
  obtain ⟨_energy, _quadratic, hnormal⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  have hcoeff : sixNodeExplicitFactorNormalCoefficients lam w = 0 := by
    funext j
    simp [sixNodeExplicitFactorNormalCoefficients, hnormal]
  simp [sixNodeFactorCoordinateFixedBase,
    sixNodeExplicitFactorCoordinates, hcoeff]

/-- The inverse factor chart always stays in the affine probability
hyperplane; this does not require a small-neighbourhood hypothesis. -/
theorem sum_sixNodeActualCoordinateWeight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (x : SixNodeFactorCoordinateSpace) :
    ∑ i : Fin 6,
        sixNodeActualCoordinateWeight
          hlam hw hsum hfixed hcoprime x i = 1 := by
  let z := sixNodeActualFactorCoordinateLocalInverse
    hlam hw hsum hfixed hcoprime x
  have hz : ∑ i : Fin 6, z.1 i = 0 := by
    exact z.property
  simp only [sixNodeActualCoordinateWeight, sixNodeTangentWeight]
  rw [Finset.sum_add_distrib, hsum, hz, add_zero]

/-- An affine polynomial of degree at most one vanishes if both stored
coefficients vanish. -/
theorem sixNodeExplicitFactorNormal_eq_zero_of_coefficients_eq_zero
    {lam v : Fin 6 → ℝ}
    (hdeg : (sixNodeExplicitFactorNormal lam v).natDegree ≤ 1)
    (hcoeff : sixNodeExplicitFactorNormalCoefficients lam v = 0) :
    sixNodeExplicitFactorNormal lam v = 0 := by
  apply Polynomial.ext
  intro n
  by_cases hn0 : n = 0
  · subst n
    have h := congrFun hcoeff (0 : Fin 2)
    simpa [sixNodeExplicitFactorNormalCoefficients] using h
  by_cases hn1 : n = 1
  · subst n
    have h := congrFun hcoeff (1 : Fin 2)
    simpa [sixNodeExplicitFactorNormalCoefficients] using h
  · have hn : 1 < n := by omega
    simpa using Polynomial.coeff_eq_zero_of_natDegree_lt
      (hdeg.trans_lt hn)

/-- On the positive regular six-node chart, a vanishing explicit affine
factor normal is equivalent to lying on the exact two-block fixed sheet.

The proof first uses the exact factor update to show that the two recovered
quadratics agree.  Cancelling that monic quadratic gives a constant cubic
product.  Finally, Lagrange leading-coefficient extraction and probability
normalization identify the constant with the current cubic energy. -/
theorem sixNode_fixedSheet_of_explicitFactorNormal_eq_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (hnormal : sixNodeExplicitFactorNormal lam w = 0) :
    sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) := by
  let w₁ := threeStepWeightMap lam w
  have hHpos : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ : ∀ i, 0 < w₁ i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hHpos
  obtain ⟨current, hcurrent⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hw
  obtain ⟨next, hnext⟩ :=
    exists_sixNodeCanonicalFactorPhase hlam hw₁
  have hweightStep : IsSixNodeRecoveredWeightStep current next := by
    simpa [w₁] using hcurrent.weightStep hnext
  obtain ⟨U, hU⟩ :=
    exists_sixNodeFactorNormalStep hlam current next hweightStep
  have hUzero : U = 0 := by
    have hexplicit := sixNodeExplicitFactorNormal_eq
      hlam hcurrent hnext hU
    exact hexplicit.symm.trans hnormal
  have hKnext : next.secondKind = current.secondKind := by
    have hupdate := hU.secondKind_update
    rw [hUzero] at hupdate
    simp [sixNodeFactorRemainder] at hupdate
    exact sub_eq_zero.mp hupdate
  have hfixedNext : current.cubic * next.cubic =
      sixNodeNodalPolynomial lam + Polynomial.C next.energy := by
    apply mul_left_cancel₀ current.secondKind_monic.monic.ne_zero
    calc
      current.secondKind * (current.cubic * next.cubic) =
          current.secondKind * current.cubic * next.cubic := by ring
      _ = sixNodeNodalPolynomial lam * (current.secondKind + U) +
          Polynomial.C next.energy * next.secondKind := hU.2
      _ = current.secondKind *
          (sixNodeNodalPolynomial lam + Polynomial.C next.energy) := by
        rw [hUzero, hKnext]
        ring
  have hKQmonic : Polynomial.IsMonicOfDegree
      (current.secondKind * next.cubic) 5 := by
    simpa using current.secondKind_monic.mul next.cubic_monic
  have hKQdegree :
      (current.secondKind * next.cubic).degree < (6 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hKQmonic.monic.ne_zero,
      hKQmonic.natDegree_eq]
    norm_num
  have hKQcoeff : (current.secondKind * next.cubic).coeff 5 = 1 := by
    rw [← hKQmonic.natDegree_eq]
    exact hKQmonic.monic.coeff_natDegree
  have hKQsum :
      ∑ i : Fin 6, sixNodeNodalWeight lam i *
          current.secondKind.eval (lam i) * next.cubic.eval (lam i) = 1 := by
    have hlag := lagrange_six_coeff_five hlam hKQdegree
    calc
      ∑ i : Fin 6, sixNodeNodalWeight lam i *
          current.secondKind.eval (lam i) * next.cubic.eval (lam i) =
          ∑ i : Fin 6,
            (current.secondKind * next.cubic).eval (lam i) *
              sixNodeNodalWeight lam i := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [Polynomial.eval_mul]
            ring
      _ = (current.secondKind * next.cubic).coeff 5 := hlag
      _ = 1 := hKQcoeff
  have hsumProduct :
      ∑ i : Fin 6, current.weight i * current.cubic.eval (lam i) *
          next.cubic.eval (lam i) = current.energy := by
    calc
      ∑ i : Fin 6, current.weight i * current.cubic.eval (lam i) *
          next.cubic.eval (lam i) =
          ∑ i : Fin 6,
            (current.energy * sixNodeNodalWeight lam i *
              current.secondKind.eval (lam i)) *
                next.cubic.eval (lam i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [current.recovery i]
      _ = current.energy *
          (∑ i : Fin 6, sixNodeNodalWeight lam i *
            current.secondKind.eval (lam i) * next.cubic.eval (lam i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = current.energy := by rw [hKQsum, mul_one]
  have hsumProductNext :
      ∑ i : Fin 6, current.weight i * current.cubic.eval (lam i) *
          next.cubic.eval (lam i) = next.energy := by
    calc
      ∑ i : Fin 6, current.weight i * current.cubic.eval (lam i) *
          next.cubic.eval (lam i) =
          ∑ i : Fin 6, current.weight i * next.energy := by
        apply Finset.sum_congr rfl
        intro i _
        have hi := congrArg (fun F : Polynomial ℝ ↦ F.eval (lam i))
          hfixedNext
        simp only [Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C] at hi
        rw [sixNodeNodalPolynomial_eval_node] at hi
        have hi' : current.cubic.eval (lam i) * next.cubic.eval (lam i) =
            next.energy := by simpa using hi
        calc
          current.weight i * current.cubic.eval (lam i) *
              next.cubic.eval (lam i) =
              current.weight i *
                (current.cubic.eval (lam i) * next.cubic.eval (lam i)) := by
                  ring
          _ = current.weight i * next.energy := by rw [hi']
      _ = next.energy * ∑ i : Fin 6, current.weight i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = next.energy := by
        rw [hcurrent.weight_eq, hsum, mul_one]
  have henergy : next.energy = current.energy := by
    exact hsumProductNext.symm.trans hsumProduct
  rw [henergy] at hfixedNext
  simpa [hcurrent.cubic_eq, hnext.cubic_eq, hcurrent.energy_eq, w₁]
    using hfixedNext

/-- In a neighbourhood of a positive clean fixed point, deleting the normal
coordinates and reconstructing the corresponding actual weight lands back
on the exact fixed sheet.  This is the recentering statement needed to use a
normal Taylor estimate while `(H,K)` move along the fixed manifold. -/
theorem eventually_sixNodeActualCoordinateFixedBase_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      let baseWeight := sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime
          (sixNodeFactorCoordinateFixedBase x)
      (∀ i, 0 < baseWeight i) ∧
        (∑ i : Fin 6, baseWeight i = 1) ∧
        sixNodeCanonicalCubic lam baseWeight *
              sixNodeCanonicalCubic lam
                (threeStepWeightMap lam baseWeight) =
          sixNodeNodalPolynomial lam +
            Polynomial.C (threeStepWeightEnergy lam baseWeight) := by
  let a := sixNodeExplicitFactorCoordinates lam w
  let baseWeight : SixNodeFactorCoordinateSpace → Fin 6 → ℝ := fun x ↦
    sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime
      (sixNodeFactorCoordinateFixedBase x)
  have hbaseA : sixNodeFactorCoordinateFixedBase a = a := by
    simpa [a] using sixNodeFactorCoordinateFixedBase_explicit_fixedSheet
      hlam hw hfixed
  have hfixedBaseTendsto : Tendsto sixNodeFactorCoordinateFixedBase
      (nhds a) (nhds a) := by
    have h : ContinuousAt sixNodeFactorCoordinateFixedBase a :=
      continuous_sixNodeFactorCoordinateFixedBase.continuousAt
    change Tendsto sixNodeFactorCoordinateFixedBase (nhds a)
      (nhds (sixNodeFactorCoordinateFixedBase a)) at h
    simpa [hbaseA] using h
  have hweightTendsto : Tendsto baseWeight (nhds a) (nhds w) := by
    have houter :=
      (contDiffAt_sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime).continuousAt.tendsto
    have hcomp := houter.comp hfixedBaseTendsto
    simpa only [baseWeight, Function.comp_def, a,
      sixNodeActualCoordinateWeight_base
        hlam hw hsum hfixed hcoprime] using hcomp
  have hpositive : ∀ᶠ x in nhds a, ∀ i, 0 < baseWeight x i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun x ↦ baseWeight x i) (nhds a) (nhds (w i)) :=
      (continuousAt_apply i w).tendsto.comp hweightTendsto
    exact hi.eventually (eventually_gt_nhds (hw i))
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have heval := sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
    hlam hw hfixed
  have hregular : ∀ᶠ x in nhds a, ∀ i,
      threeStepWeightEval lam (baseWeight x) (lam i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto
        (fun x ↦ threeStepWeightEval lam (baseWeight x) (lam i))
        (nhds a) (nhds (threeStepWeightEval lam w (lam i))) :=
      (contDiffAt_threeStepWeightEval lam hdet (lam i)).continuousAt.tendsto.comp
        hweightTendsto
    exact hi.eventually (eventually_ne_nhds (heval i))
  have hcoordinates : ∀ᶠ x in nhds a,
      sixNodeExplicitFactorCoordinates lam (baseWeight x) =
        sixNodeFactorCoordinateFixedBase x := by
    have hright :=
      eventually_sixNodeExplicitFactorCoordinates_actualCoordinateWeight
        hlam hw hsum hfixed hcoprime
    exact hfixedBaseTendsto.eventually hright
  filter_upwards [hpositive, hregular, hcoordinates] with x hxpos hxreg hxcoord
  dsimp only
  have hxsum : ∑ i : Fin 6, baseWeight x i = 1 := by
    exact sum_sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime (sixNodeFactorCoordinateFixedBase x)
  have hxcoeff :
      sixNodeExplicitFactorNormalCoefficients lam (baseWeight x) = 0 := by
    have h := congrArg (fun c : SixNodeFactorCoordinateSpace ↦ c.2.2) hxcoord
    change sixNodeExplicitFactorNormalCoefficients lam (baseWeight x) = 0 at h
    exact h
  have hxdeg : (sixNodeExplicitFactorNormal lam (baseWeight x)).natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_positive_regular
      hlam hxpos hxreg
  have hxnormal : sixNodeExplicitFactorNormal lam (baseWeight x) = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_coefficients_eq_zero hxdeg hxcoeff
  exact ⟨hxpos, hxsum,
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero
      hlam hxpos hxsum hxreg hxnormal⟩

end

end ProofProject

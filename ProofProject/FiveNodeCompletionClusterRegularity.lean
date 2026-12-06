module

public import ProofProject.FiveNodeCompletionOmegaBridge
public import ProofProject.FiveNodeExternalFiniteMassSmoothBarrier

@[expose] public section


/-!
# Regularity of five-node completion cluster points

The affine recovery formula shows that a completion cluster weight can lose
at most one retained coordinate.  Hence every such weight, its raw partner,
and its zero-external returned core still have nonsingular degree-three
moment Gram matrices.  This supplies the endpoint-safe regularity needed for
the compact finite-external tube.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology Matrix

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A cluster point of the ordered completion retraction remains in the
closed probability simplex.  This local copy avoids importing the much
heavier positive-omega affine-chart package: only closedness of the simplex
and positivity of the actual retraction are needed here. -/
theorem fiveNodeCompletion_cluster_mem_stdSimplex
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {w : Fin 5 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    w ∈ stdSimplex ℝ (Fin 5) := by
  obtain ⟨phi, hphi, hwsub⟩ := hw.tendsto_subseq
  apply (isCompact_stdSimplex ℝ (Fin 5)).isClosed.mem_of_tendsto hwsub
  exact Filter.Eventually.of_forall fun n ↦
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) (phi n)

/-- Three distinct positive nodes remain enough for cubic moment regularity;
on five nodes it suffices that at most one nonnegative weight vanishes. -/
theorem finiteMomentGram_three_det_ne_zero_of_nonnegative_atMostOneZero
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 ≤ w i)
    (hzero : ∀ i j, w i = 0 → w j = 0 → i = j) :
    (finiteMomentGram 3 lam w).det ≠ 0 := by
  have hpos_of_ne (i : Fin 5) (hi : w i ≠ 0) : 0 < w i :=
    lt_of_le_of_ne (hw i) (Ne.symm hi)
  have hne_of_zero {i j : Fin 5} (hij : i ≠ j) (hi : w i = 0) :
      w j ≠ 0 := by
    intro hj
    exact hij (hzero i j hi hj)
  by_cases h0 : w 0 = 0
  · let node : Fin 3 → Fin 5 := ![1, 2, 3]
    apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
    · apply hlam.comp
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [node] at hij ⊢
    · exact hw
    · intro j
      fin_cases j
      · exact hpos_of_ne 1 (hne_of_zero (by decide) h0)
      · exact hpos_of_ne 2 (hne_of_zero (by decide) h0)
      · exact hpos_of_ne 3 (hne_of_zero (by decide) h0)
  · by_cases h1 : w 1 = 0
    · let node : Fin 3 → Fin 5 := ![0, 2, 3]
      apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
      · apply hlam.comp
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [node] at hij ⊢
      · exact hw
      · intro j
        fin_cases j
        · exact hpos_of_ne 0 h0
        · exact hpos_of_ne 2 (hne_of_zero (by decide) h1)
        · exact hpos_of_ne 3 (hne_of_zero (by decide) h1)
    · by_cases h2 : w 2 = 0
      · let node : Fin 3 → Fin 5 := ![0, 1, 3]
        apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
        · apply hlam.comp
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [node] at hij ⊢
        · exact hw
        · intro j
          fin_cases j
          · exact hpos_of_ne 0 h0
          · exact hpos_of_ne 1 h1
          · exact hpos_of_ne 3 (hne_of_zero (by decide) h2)
      · let node : Fin 3 → Fin 5 := Fin.castAdd 2
        apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
        · exact hlam.comp (Fin.castAdd_injective 3 2)
        · exact hw
        · intro j
          fin_cases j
          · exact hpos_of_ne 0 h0
          · exact hpos_of_ne 1 h1
          · exact hpos_of_ne 2 h2

/-- Exact canonical cubic, partner cubic, energy, and fixed product at an
arbitrary (possibly endpoint) cluster point of the ordered completion
retraction. -/
theorem fiveNodeCompletion_cluster_fixedPairRegularData
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {w : Fin 5 → ℝ}
    (hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let P := threeStepLimitPolynomial data.cEven
    let Q := threeStepLimitPolynomial data.cOdd
    let raw := threeStepUnnormalizedNextWeight mu w
    (∀ i, 0 ≤ w i) ∧
      (finiteMomentGram 3 mu w).det ≠ 0 ∧
      threeStepWeightPolynomial mu w = P ∧
      threeStepWeightEnergy mu w = data.energy ∧
      (finiteMomentGram 3 mu raw).det ≠ 0 ∧
      threeStepWeightPolynomial mu raw = Q ∧
      (∀ i, P.eval (mu i) * Q.eval (mu i) = data.energy) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
  let raw := threeStepUnnormalizedNextWeight mu w
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hsimplex := fiveNodeCompletion_cluster_mem_stdSimplex
    hlam hnonzero data hcard hwCluster
  have hw : ∀ i, 0 ≤ w i := hsimplex.1
  have hprodLimit (i : Fin 5) :
      P.eval (mu i) * Q.eval (mu i) = data.energy := by
    simpa [P, Q, mu, threeStepLimitPolynomial_eval] using
      data.ordered_completion_equation hlam hcard i
  have hPne (i : Fin 5) : P.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hprodLimit i
    rw [hz, zero_mul] at hi
    exact data.energy_pos.ne' hi.symm
  have hQne (i : Fin 5) : Q.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hprodLimit i
    rw [hz, mul_zero] at hi
    exact data.energy_pos.ne' hi.symm
  have hrecRaw : ∀ i,
      w i * P.eval (mu i) =
        data.energy * fiveNodeNodalWeight mu i * (mu i - theta) := by
    intro i
    simpa [P, mu, theta, threeStepLimitPolynomial_eval] using
      orderedCompletionRetraction_mapClusterPt_recovery
        hlam hblock data hcard hwCluster i
  have hzero : ∀ i j, w i = 0 → w j = 0 → i = j := by
    intro i j hi hj
    have hgapI : mu i - theta = 0 := by
      have h := hrecRaw i
      rw [hi, zero_mul] at h
      have hc : data.energy * fiveNodeNodalWeight mu i ≠ 0 :=
        mul_ne_zero data.energy_pos.ne'
          (fiveNode_nodalWeight_ne_zero hmu i)
      exact (mul_eq_zero.mp h.symm).resolve_left hc
    have hgapJ : mu j - theta = 0 := by
      have h := hrecRaw j
      rw [hj, zero_mul] at h
      have hc : data.energy * fiveNodeNodalWeight mu j ≠ 0 :=
        mul_ne_zero data.energy_pos.ne'
          (fiveNode_nodalWeight_ne_zero hmu j)
      exact (mul_eq_zero.mp h.symm).resolve_left hc
    apply hmu
    linarith
  have hdetP : (finiteMomentGram 3 mu w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_nonnegative_atMostOneZero
      hmu hw hzero
  have horthP : ∀ j : Fin 3,
      finitePolynomialMoment mu w P (j : ℕ) = 0 := by
    intro j
    have hzero0 := lagrange_five_moment_zero hmu
      (j := (j : ℕ)) (by omega)
    have hzero1 := lagrange_five_moment_zero hmu
      (j := (j : ℕ) + 1) (by omega)
    unfold finitePolynomialMoment
    calc
      (∑ i, w i * P.eval (mu i) * mu i ^ (j : ℕ)) =
          ∑ i, (data.energy * fiveNodeNodalWeight mu i *
            (mu i - theta)) * mu i ^ (j : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun x : ℝ ↦ x * mu i ^ (j : ℕ)) (hrecRaw i)
      _ = data.energy *
          ((∑ i, fiveNodeNodalWeight mu i * mu i ^ ((j : ℕ) + 1)) -
            theta * ∑ i, fiveNodeNodalWeight mu i * mu i ^ (j : ℕ)) := by
        calc
          (∑ i, data.energy * fiveNodeNodalWeight mu i *
              (mu i - theta) * mu i ^ (j : ℕ)) =
              ∑ i, (data.energy *
                  (fiveNodeNodalWeight mu i * mu i ^ ((j : ℕ) + 1)) -
                data.energy * theta *
                  (fiveNodeNodalWeight mu i * mu i ^ (j : ℕ))) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = data.energy *
                (∑ i, fiveNodeNodalWeight mu i *
                  mu i ^ ((j : ℕ) + 1)) -
              data.energy * theta *
                ∑ i, fiveNodeNodalWeight mu i * mu i ^ (j : ℕ) := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
          _ = data.energy *
              ((∑ i, fiveNodeNodalWeight mu i *
                mu i ^ ((j : ℕ) + 1)) -
                theta * ∑ i, fiveNodeNodalWeight mu i *
                  mu i ^ (j : ℕ)) := by ring
      _ = 0 := by
        have hz0 : ∑ i, fiveNodeNodalWeight mu i * mu i ^ (j : ℕ) = 0 := by
          simpa [fiveNodeNodalWeight, mul_comm] using hzero0
        have hz1 : ∑ i, fiveNodeNodalWeight mu i *
            mu i ^ ((j : ℕ) + 1) = 0 := by
          simpa [fiveNodeNodalWeight, mul_comm] using hzero1
        rw [hz0, hz1]
        ring
  have hPcanonical : P = threeStepWeightPolynomial mu w :=
    eq_threeStepWeightPolynomial_of_monic_orthogonal hdetP
      (threeStepLimitPolynomial_isMonicOfDegree data.cEven) horthP
  have hFmonic : ((X - C theta) * P).IsMonicOfDegree 4 :=
    (Polynomial.isMonicOfDegree_X_sub_one theta).mul
      (threeStepLimitPolynomial_isMonicOfDegree data.cEven)
  have hFdegree : ((X - C theta) * P).degree < (5 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hFmonic.monic.ne_zero,
      hFmonic.natDegree_eq]
    norm_num
  have hlagrange := lagrange_five_coeff_four hmu hFdegree
  have hFcoeff : ((X - C theta) * P).coeff 4 = 1 :=
    (Polynomial.isMonicOfDegree_iff ((X - C theta) * P) 4).mp hFmonic |>.2
  have hweighted :
      ∑ i, fiveNodeNodalWeight mu i * (mu i - theta) *
        P.eval (mu i) = 1 := by
    rw [← hFcoeff, ← hlagrange]
    apply Finset.sum_congr rfl
    intro i _
    simp [fiveNodeNodalWeight]
    ring
  have henergySum : ∑ i, w i * P.eval (mu i) ^ 2 = data.energy := by
    calc
      (∑ i, w i * P.eval (mu i) ^ 2) =
          data.energy * ∑ i, fiveNodeNodalWeight mu i *
            (mu i - theta) * P.eval (mu i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        calc
          w i * P.eval (mu i) ^ 2 =
              (w i * P.eval (mu i)) * P.eval (mu i) := by ring
          _ = (data.energy * fiveNodeNodalWeight mu i *
                (mu i - theta)) * P.eval (mu i) := by rw [hrecRaw i]
          _ = data.energy * (fiveNodeNodalWeight mu i *
                (mu i - theta) * P.eval (mu i)) := by ring
      _ = data.energy := by rw [hweighted, mul_one]
  have henergy : threeStepWeightEnergy mu w = data.energy := by
    unfold threeStepWeightEnergy cubicMonicEnergy
    calc
      (∑ i, w i * generalMonicEval 3
          (generalMonicCoefficients 3 mu w) (mu i) ^ 2) =
          ∑ i, w i * P.eval (mu i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        have heval := congrArg (fun R : ℝ[X] ↦ R.eval (mu i)) hPcanonical
        simp only [threeStepWeightPolynomial_eval] at heval
        exact congrArg (fun x : ℝ ↦ w i * x ^ 2) heval.symm
      _ = data.energy := henergySum
  have hrawNonneg : ∀ i, 0 ≤ raw i := by
    intro i
    exact mul_nonneg (hw i) (sq_nonneg _)
  have hrawZero : ∀ i j, raw i = 0 → raw j = 0 → i = j := by
    intro i j hi hj
    have hwi : w i = 0 := by
      dsimp [raw, threeStepUnnormalizedNextWeight] at hi
      exact (mul_eq_zero.mp hi).resolve_right (pow_ne_zero 2 (by
        simpa [← hPcanonical] using hPne i))
    have hwj : w j = 0 := by
      dsimp [raw, threeStepUnnormalizedNextWeight] at hj
      exact (mul_eq_zero.mp hj).resolve_right (pow_ne_zero 2 (by
        simpa [← hPcanonical] using hPne j))
    exact hzero i j hwi hwj
  have hdetRaw : (finiteMomentGram 3 mu raw).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_nonnegative_atMostOneZero
      hmu hrawNonneg hrawZero
  have hprodActual (i : Fin 5) :
      (threeStepWeightPolynomial mu w).eval (mu i) * Q.eval (mu i) =
        data.energy := by
    simpa [← hPcanonical] using hprodLimit i
  have horthQ : ∀ j : Fin 3,
      finitePolynomialMoment mu raw Q (j : ℕ) = 0 := by
    intro j
    calc
      finitePolynomialMoment mu raw Q (j : ℕ) =
          data.energy * finitePolynomialMoment mu w P (j : ℕ) := by
        unfold finitePolynomialMoment
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [raw, threeStepUnnormalizedNextWeight]
        rw [← hPcanonical]
        calc
          w i * P.eval (mu i) ^ 2 * Q.eval (mu i) * mu i ^ (j : ℕ) =
              (w i * P.eval (mu i) * mu i ^ (j : ℕ)) *
                (P.eval (mu i) * Q.eval (mu i)) := by ring
          _ = data.energy *
              (w i * P.eval (mu i) * mu i ^ (j : ℕ)) := by
            rw [hprodLimit i]
            ring
      _ = 0 := by rw [horthP j, mul_zero]
  have hQcanonical : Q = threeStepWeightPolynomial mu raw :=
    eq_threeStepWeightPolynomial_of_monic_orthogonal hdetRaw
      (threeStepLimitPolynomial_isMonicOfDegree data.cOdd) horthQ
  exact ⟨hw, hdetP, hPcanonical.symm, henergy, hdetRaw,
    hQcanonical.symm, hprodLimit⟩

/-- Every zero-external completion cluster point satisfies all four clauses
of the joint regularity domain, including at a lost retained coordinate. -/
theorem fiveNodeCompletion_cluster_zeroExternal_jointRegular
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {w : Fin 5 → ℝ}
    (hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    FiveNodeExternalReturnedJointRegular
      (orderedCompletionSpectrum hlam data hcard) lam data.energy (w, 0) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let raw := threeStepUnnormalizedNextWeight mu w
  obtain ⟨hw, hdetP, hP, henergy, hdetRaw, hQ, hprodLimit⟩ :=
    fiveNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero data hcard hwCluster
  have hproduct : ∀ i,
      (threeStepWeightPolynomial mu w).eval (mu i) *
        (threeStepWeightPolynomial mu raw).eval (mu i) = data.energy := by
    intro i
    simpa [mu, raw, hP, hQ] using hprodLimit i
  have hv : fiveNodeExternalReturnedCoreRescaled
      mu lam w data.energy 0 = w :=
    fiveNodeExternalReturnedCoreRescaled_zero_of_product
      data.energy_pos.ne' hproduct
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mu, finiteMomentGram_fiveNodeExternalAmbientWeight_zero] using hdetP
  · simpa [mu, raw, finiteMomentGram_raw_fiveNodeExternalAmbientWeight_zero]
      using hdetRaw
  · simpa [mu, hv] using hdetP
  · intro i
    have hne := data.ordered_even_eval_ne_zero hlam hcard i
    simpa [mu, hv, hP, threeStepLimitPolynomial_eval] using hne

end

end ProofProject

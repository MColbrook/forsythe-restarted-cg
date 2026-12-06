module

public import ProofProject.SixNodeCompletionRootErrorBridge
public import ProofProject.SixNodeCompletionRootRecovery
public import ProofProject.ThreeStepBounds
public import ProofProject.FiveNodeActualFaceDrift

@[expose] public section


/-!
# Pointwise six-node completion pseudo-defect

The existing completion retraction is known to be a summably perturbed
two-block orbit. For the dynamic coefficient one needs the sharper
pointwise fact that this perturbation is controlled by the exterior mass at
the current even iterate. The only additional observation is that two exact
restart-three updates can increase that exterior mass by at most one uniform
factor: every coordinate is multiplied by two bounded cubic evaluations and
divided by two energies bounded away from zero.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Along an exact restart-three orbit, the exterior squared mass of any
fixed face grows by at most one uniform factor over a two-block return. -/
theorem exists_eventually_even_outsideMass_succ_le_mul
    {lam : iota → ℝ} {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (S : Finset iota) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      weightOutsideMass S (spectralWeight (y (2 * (n + 1)))) ≤
        K * weightOutsideMass S (spectralWeight (y (2 * n))) := by
  obtain ⟨delta, hdelta, hdet⟩ := threeStepOrbit_eventually_det_ge hblock
  have hunit (k : ℕ) : ∑ i, y k i ^ 2 = 1 :=
    isThreeStepSpectralBlock_source_unit (hblock k)
  obtain ⟨B, hB, heval⟩ :=
    threeStepOrbit_eventually_evaluation_bound_of_det_ge
      hunit hdelta hdet
  let H0 := threeStepOrbitEnergy lam y 0
  have hH0 : 0 < H0 := threeStepOrbit_energy_pos hblock 0
  let A := B ^ 2 / H0
  let K := A ^ 2
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hK : 0 ≤ K := sq_nonneg A
  refine ⟨K, hK, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp heval
  filter_upwards [eventually_ge_atTop N] with n hn
  have heven : threeStepEvaluationBoundFunctional lam (y (2 * n)) ≤ B :=
    hN (2 * n) (by omega)
  have hodd : threeStepEvaluationBoundFunctional lam (y (2 * n + 1)) ≤ B :=
    hN (2 * n + 1) (by omega)
  have hstep (k : ℕ)
      (hk : threeStepEvaluationBoundFunctional lam (y k) ≤ B)
      (i : iota) :
      spectralWeight (y (k + 1)) i ≤ A * spectralWeight (y k) i := by
    have hevalAbs : |threeStepEval lam (y k) (lam i)| ≤ B := by
      have hsingle : |threeStepEval lam (y k) (lam i)| ≤
          threeStepEvaluationBoundFunctional lam (y k) := by
        simpa using
          (abs_threeStepEval_mul_pow_le_evaluationBoundFunctional
            lam (y k) i (0 : Fin 3))
      exact hsingle.trans hk
    have hevalSq : threeStepEval lam (y k) (lam i) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hB.le).2 hevalAbs
    have hw : 0 ≤ spectralWeight (y k) i := by
      unfold spectralWeight
      positivity
    have hH : H0 ≤ threeStepEnergy lam (y k) := by
      exact threeStepOrbit_energy_mono hblock (Nat.zero_le k)
    have hHpos : 0 < threeStepEnergy lam (y k) :=
      threeStepOrbit_energy_pos hblock k
    rw [isThreeStepSpectralBlock_weight_update (hblock k) i]
    calc
      spectralWeight (y k) i *
            threeStepEval lam (y k) (lam i) ^ 2 /
          threeStepEnergy lam (y k) ≤
        spectralWeight (y k) i * B ^ 2 /
          threeStepEnergy lam (y k) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hevalSq hw) hHpos.le
      _ ≤ spectralWeight (y k) i * B ^ 2 / H0 := by
            exact div_le_div_of_nonneg_left
              (mul_nonneg hw (sq_nonneg B)) hH0 hH
      _ = A * spectralWeight (y k) i := by
            dsimp only [A]
            ring
  unfold weightOutsideMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hfirst := hstep (2 * n) heven i
  have hsecond := hstep (2 * n + 1) hodd i
  calc
    spectralWeight (y (2 * (n + 1))) i =
        spectralWeight (y ((2 * n + 1) + 1)) i := by
      congr 2
    _ ≤ A * spectralWeight (y (2 * n + 1)) i := hsecond
    _ ≤ A * (A * spectralWeight (y (2 * n)) i) :=
      mul_le_mul_of_nonneg_left hfirst hA
    _ = K * spectralWeight (y (2 * n)) i := by
      dsimp only [K]
      ring

/-- The ordered six-node completion retraction misses its exact two-block
return by at most a fixed multiple of the exterior mass at the current even
iterate. This is the pointwise strengthening of the summability-only
pseudo-orbit estimate. -/
theorem ThreeStepCompletionData.exists_eventually_sixNode_ordered_retraction_pseudodefect_le_outsideMass
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      dist
          (orderedCompletionRetraction hlam completion hcard (n + 1))
          (threeStepWeightReturn
            (orderedCompletionSpectrum hlam completion hcard)
            (orderedCompletionRetraction hlam completion hcard n)) ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * n))) := by
  let W : ℕ → iota → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let w : ℕ → Fin 6 → ℝ :=
    orderedCompletionRetraction hlam completion hcard
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ iota := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  have hreturn (n : ℕ) : W (n + 1) = threeStepWeightReturn lam (W n) := by
    dsimp only [W]
    simpa [Nat.mul_add, Nat.add_assoc] using
      threeStepOrbit_weight_return hblock (2 * n)
  have houtZero : Tendsto
      (fun n ↦ weightOutsideMass completion.completion (W n))
      atTop (nhds 0) := by
    simpa only [W] using completion.even_outside_summable.tendsto_atTop_zero
  obtain ⟨N, L, hL, htail⟩ :=
    threeStepOrbit_even_face_eventually_uniform_lipschitz
      hblock (S := completion.completion) houtZero
  have hregular : ∀ᶠ n in atTop,
      weightOutsideMass completion.completion (W n) ≤ 1 / 2 ∧
        dist (threeStepWeightReturn lam (W n))
            (threeStepWeightReturn lam
              (faceRetraction completion.completion (W n))) ≤
          L * dist (W n) (faceRetraction completion.completion (W n)) := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [W, Nat.add_comm] using htail k
  obtain ⟨K, hK, hgrowth⟩ :=
    exists_eventually_even_outsideMass_succ_le_mul
      hblock completion.completion
  have hhalf : ∀ᶠ n in atTop,
      weightOutsideMass completion.completion (W n) ≤ 1 / 2 :=
    (houtZero.eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun _ hn ↦ hn.le
  have hhalfSucc : ∀ᶠ n in atTop,
      weightOutsideMass completion.completion (W (n + 1)) ≤ 1 / 2 :=
    (tendsto_add_atTop_nat 1).eventually hhalf
  let C := 2 * K + 2 * L
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hregular, hgrowth, hhalfSucc] with n hreg hgrow hhalfN1
  have hret (k : ℕ)
      (hk : weightOutsideMass completion.completion (W k) ≤ 1 / 2) :
      dist (faceRetraction completion.completion (W k)) (W k) ≤
        2 * weightOutsideMass completion.completion (W k) := by
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob k).1 (hprob k).2 (by
        simpa [weightOutsideMass] using hk)
  have hambient :
      dist (faceRetraction completion.completion (W (n + 1)))
          (threeStepWeightReturn lam
            (faceRetraction completion.completion (W n))) ≤
        C * weightOutsideMass completion.completion (W n) := by
    have hmapActual :
        dist (W (n + 1))
            (threeStepWeightReturn lam
              (faceRetraction completion.completion (W n))) ≤
          L * (2 * weightOutsideMass completion.completion (W n)) := by
      rw [hreturn n]
      exact hreg.2.trans
        (mul_le_mul_of_nonneg_left (by
          simpa only [dist_comm] using hret n hreg.1) hL)
    calc
      dist (faceRetraction completion.completion (W (n + 1)))
          (threeStepWeightReturn lam
            (faceRetraction completion.completion (W n))) ≤
        dist (faceRetraction completion.completion (W (n + 1))) (W (n + 1)) +
          dist (W (n + 1))
            (threeStepWeightReturn lam
              (faceRetraction completion.completion (W n))) :=
        dist_triangle _ _ _
      _ ≤ 2 * weightOutsideMass completion.completion (W (n + 1)) +
          L * (2 * weightOutsideMass completion.completion (W n)) :=
        add_le_add (hret (n + 1) hhalfN1) hmapActual
      _ ≤ 2 * (K * weightOutsideMass completion.completion (W n)) +
          L * (2 * weightOutsideMass completion.completion (W n)) := by
        gcongr
      _ = C * weightOutsideMass completion.completion (W n) := by
        dsimp only [C]
        ring
  let e : Fin 6 ≃ {i // i ∈ completion.completion} :=
    orderedSpectralIndexEquiv lam hlam completion.completion hcard
  let wn := w n
  let wn1 := w (n + 1)
  let ret := threeStepWeightReturn
    (orderedCompletionSpectrum hlam completion hcard) wn
  have hrestrict := dist_orderedCompletionRestriction_le
    hlam completion hcard
    (orderedCompletionExtension hlam completion hcard wn1)
    (orderedCompletionExtension hlam completion hcard ret)
  have hleft :
      (fun j : Fin 6 ↦
          orderedCompletionExtension hlam completion hcard wn1 (e j)) = wn1 := by
    funext j
    exact orderedCompletionExtension_orderedIndex
      hlam completion hcard wn1 j
  have hright :
      (fun j : Fin 6 ↦
          orderedCompletionExtension hlam completion hcard ret (e j)) = ret := by
    funext j
    exact orderedCompletionExtension_orderedIndex
      hlam completion hcard ret j
  rw [hleft, hright] at hrestrict
  change dist (w (n + 1))
      (threeStepWeightReturn
        (orderedCompletionSpectrum hlam completion hcard) (w n)) ≤
    C * weightOutsideMass completion.completion (W n)
  calc
    _ ≤ dist (orderedCompletionExtension hlam completion hcard wn1)
          (orderedCompletionExtension hlam completion hcard ret) := hrestrict
    _ = dist (faceRetraction completion.completion (W (n + 1)))
          (threeStepWeightReturn lam
            (faceRetraction completion.completion (W n))) := by
      rw [orderedCompletionExtension_threeStepWeightReturn,
        orderedCompletionExtension_orderedCompletionRetraction,
        orderedCompletionExtension_orderedCompletionRetraction]
    _ ≤ _ := hambient

/-- Eventual regularity is enough for the pointwise labelled-root Lipschitz
estimate.  This tail wrapper avoids replacing a pointwise estimate by the
weaker summability conclusion. -/
theorem exists_eventually_bound_sixNode_rootErrors_of_regular_weight_pseudoorbit
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {delta energy : ℝ} (hdelta : 0 < delta) (henergy : 0 < energy)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (hregNext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightRegularCompact lam delta energy)
    (hregReturn : ∀ᶠ n in atTop,
      threeStepWeightReturn lam (w n) ∈
        threeStepWeightRegularCompact lam delta energy)
    (hrho : ∀ n, rho n ∈ Icc (lam 1) (lam 2))
    (hsigma : ∀ n, sigma n ∈ Icc (lam 3) (lam 4))
    (hrhoReturn : ∀ n, rhoReturn n ∈ Icc (lam 1) (lam 2))
    (hsigmaReturn : ∀ n, sigmaReturn n ∈ Icc (lam 3) (lam 4))
    (hfactor : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam (w n) =
        (Polynomial.X - Polynomial.C (rho n)) *
          (Polynomial.X - Polynomial.C (sigma n)))
    (hfactorReturn : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightReturn lam (w n)) =
        (Polynomial.X - Polynomial.C (rhoReturn n)) *
          (Polynomial.X - Polynomial.C (sigmaReturn n))) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ᶠ n in atTop, |rho (n + 1) - rhoReturn n| ≤
        K * dist (w (n + 1)) (threeStepWeightReturn lam (w n))) ∧
      ∀ᶠ n in atTop, |sigma (n + 1) - sigmaReturn n| ≤
        K * dist (w (n + 1)) (threeStepWeightReturn lam (w n)) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hregNext.and hregReturn)
  let wt : ℕ → Fin 6 → ℝ := fun n ↦ w (M + n)
  let rt : ℕ → ℝ := fun n ↦ rho (M + n)
  let st : ℕ → ℝ := fun n ↦ sigma (M + n)
  let rRt : ℕ → ℝ := fun n ↦ rhoReturn (M + n)
  let sRt : ℕ → ℝ := fun n ↦ sigmaReturn (M + n)
  have hregNextTail (n : ℕ) :
      wt (n + 1) ∈ threeStepWeightRegularCompact lam delta energy := by
    simpa only [wt, Nat.add_assoc] using
      (hM (M + n) (Nat.le_add_right M n)).1
  have hregReturnTail (n : ℕ) :
      threeStepWeightReturn lam (wt n) ∈
        threeStepWeightRegularCompact lam delta energy := by
    simpa only [wt] using (hM (M + n) (Nat.le_add_right M n)).2
  obtain ⟨K, hK, hr, hs⟩ :=
    exists_bound_sixNode_rootErrors_of_regular_weight_pseudoorbit
      hord hdelta henergy hregNextTail hregReturnTail
      (fun n ↦ hrho (M + n)) (fun n ↦ hsigma (M + n))
      (fun n ↦ hrhoReturn (M + n)) (fun n ↦ hsigmaReturn (M + n))
      (fun n ↦ hfactor (M + n)) (fun n ↦ hfactorReturn (M + n))
  refine ⟨K, hK, eventually_atTop.mpr ⟨M, ?_⟩,
    eventually_atTop.mpr ⟨M, ?_⟩⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [wt, rt, rRt, Nat.add_assoc] using hr k
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [wt, st, sRt, Nat.add_assoc] using hs k

namespace SixNodePseudoOrbitFactorSequenceData

/-- Both next-current versus exact-return labelled-root errors are controlled
pointwise by the current ambient exterior mass. -/
theorem exists_eventually_rootCoordinateErrors_le_completionOutsideMass
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ n in atTop,
        |rho (n + 1) - rhoReturn n| ≤
          C * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) ∧
      ∀ᶠ n in atTop,
        |sigma (n + 1) - sigmaReturn n| ≤
          C * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hmono := orderedCompletionSpectrum_strictMono hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨delta, energy, hdelta, henergy, hregular⟩ :=
    completion.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hregularShift : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact mu delta energy ∧
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightTransitionCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat N).eventually hregular
    simpa only [w, mu, Function.comp_def, Nat.add_comm] using h
  have hregNext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightRegularCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat 1).eventually
      (hregularShift.mono fun _ hn ↦ hn.1.1)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hregReturn : ∀ᶠ n in atTop,
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightRegularCompact mu delta energy :=
    hregularShift.mono fun _ hn ↦ hn.2.1
  have hfactorReturn (n : ℕ) :
      sixNodeExplicitRecoveredQuadratic mu
          (threeStepWeightReturn mu (w n)) =
        (Polynomial.X - Polynomial.C (rhoReturn n)) *
          (Polynomial.X - Polynomial.C (sigmaReturn n)) := by
    have hphase2 : IsSixNodeCanonicalFactorPhase mu
        (threeStepWeightReturn mu (w n)) (factorData.block n).phase2 := by
      simpa [mu, w, threeStepWeightReturn, sixNodeCanonicalWeightOrbit] using
        (factorData.block n).phase2_canonical
    rw [sixNodeExplicitRecoveredQuadratic_eq_secondKind hord.injective hphase2]
    exact monicQuadratic_eq_of_returnedRootPair
      (factorData.block n).phase2.secondKind_monic (factorData.rootReturn n).1
  obtain ⟨Kroot, hKroot, hrootRho, hrootSigma⟩ :=
    exists_eventually_bound_sixNode_rootErrors_of_regular_weight_pseudoorbit
      hord hdelta henergy hregNext hregReturn
      (fun n ↦ ⟨(factorData.root0 n).2.1.1.le,
        (factorData.root0 n).2.1.2.le⟩)
      (fun n ↦ ⟨(factorData.root0 n).2.2.1.le,
        (factorData.root0 n).2.2.2.le⟩)
      (fun n ↦ ⟨(factorData.rootReturn n).2.1.1.le,
        (factorData.rootReturn n).2.1.2.le⟩)
      (fun n ↦ ⟨(factorData.rootReturn n).2.2.1.le,
        (factorData.rootReturn n).2.2.2.le⟩)
      (factorData.explicitRecoveredQuadratic_factorization hord.injective)
      hfactorReturn
  obtain ⟨Kdefect, hKdefect, hdefect⟩ :=
    completion.exists_eventually_sixNode_ordered_retraction_pseudodefect_le_outsideMass
      hlam hblock hcard
  have hdefectShift : ∀ᶠ n in atTop,
      dist (w (n + 1)) (threeStepWeightReturn mu (w n)) ≤
        Kdefect * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
    have h := (tendsto_add_atTop_nat N).eventually hdefect
    simpa only [w, mu, Function.comp_def, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using h
  let C := Kroot * Kdefect
  have hC : 0 ≤ C := mul_nonneg hKroot hKdefect
  refine ⟨C, hC, ?_, ?_⟩
  · filter_upwards [hrootRho, hdefectShift] with n hr hd
    calc
      |rho (n + 1) - rhoReturn n| ≤
          Kroot * dist (w (n + 1)) (threeStepWeightReturn mu (w n)) := hr
      _ ≤ Kroot *
          (Kdefect * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) :=
        mul_le_mul_of_nonneg_left hd hKroot
      _ = C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
        dsimp only [C]
        ring
  · filter_upwards [hrootSigma, hdefectShift] with n hs hd
    calc
      |sigma (n + 1) - sigmaReturn n| ≤
          Kroot * dist (w (n + 1)) (threeStepWeightReturn mu (w n)) := hs
      _ ≤ Kroot *
          (Kdefect * weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n))))) :=
        mul_le_mul_of_nonneg_left hd hKroot
      _ = C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
        dsimp only [C]
        ring

/-- The phase-zero energy at the next retracted block and the phase-two
energy of the current exact return differ by at most the current ambient
exterior mass.  This is the energy analogue of the labelled-root transport
estimate above; it leaves the exact-return phase-energy change
as a separate, purely six-node calculation. -/
theorem exists_eventually_phaseEnergyTransportError_le_completionOutsideMass
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      |(factorData.block (n + 1)).phase0.energy -
          (factorData.block n).phase2.energy| ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  obtain ⟨delta, energy, hdelta, henergy, hregular⟩ :=
    completion.exists_eventually_ordered_retraction_and_return_transitionCompact
      hlam hblock hcard
  have hregularShift : ∀ᶠ n in atTop,
      w n ∈ threeStepWeightTransitionCompact mu delta energy ∧
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightTransitionCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat N).eventually hregular
    simpa only [w, mu, Function.comp_def, Nat.add_comm] using h
  have hregNext : ∀ᶠ n in atTop,
      w (n + 1) ∈ threeStepWeightRegularCompact mu delta energy := by
    have h := (tendsto_add_atTop_nat 1).eventually
      (hregularShift.mono fun _ hn ↦ hn.1.1)
    simpa only [Function.comp_def, Nat.add_comm] using h
  have hregReturn : ∀ᶠ n in atTop,
      threeStepWeightReturn mu (w n) ∈
        threeStepWeightRegularCompact mu delta energy :=
    hregularShift.mono fun _ hn ↦ hn.2.1
  obtain ⟨LE, hLE, henergyLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightEnergy_regularCompact
      mu hdelta
  obtain ⟨Kdefect, hKdefect, hdefect⟩ :=
    completion.exists_eventually_sixNode_ordered_retraction_pseudodefect_le_outsideMass
      hlam hblock hcard
  have hdefectShift : ∀ᶠ n in atTop,
      dist (w (n + 1)) (threeStepWeightReturn mu (w n)) ≤
        Kdefect * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
    have h := (tendsto_add_atTop_nat N).eventually hdefect
    simpa only [w, mu, Function.comp_def, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using h
  let C := LE * Kdefect
  have hC : 0 ≤ C := mul_nonneg hLE hKdefect
  refine ⟨C, hC, ?_⟩
  filter_upwards [hregNext, hregReturn, hdefectShift] with n hn hr hd
  have hLip := henergyLip (w (n + 1)) hn
    (threeStepWeightReturn mu (w n)) hr
  have hbound :
      dist (threeStepWeightEnergy mu (w (n + 1)))
          (threeStepWeightEnergy mu (threeStepWeightReturn mu (w n))) ≤
        C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
    calc
      _ ≤ LE * dist (w (n + 1)) (threeStepWeightReturn mu (w n)) := hLip
      _ ≤ LE * (Kdefect * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n))))) :=
        mul_le_mul_of_nonneg_left hd hLE
      _ = C * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) := by
        dsimp only [C]
        ring
  rw [(factorData.block (n + 1)).phase0_canonical.energy_eq,
    (factorData.block n).phase2_canonical.energy_eq]
  simpa only [w, mu, sixNodeCanonicalWeightOrbit, threeStepWeightReturn,
    Real.dist_eq] using hbound

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject

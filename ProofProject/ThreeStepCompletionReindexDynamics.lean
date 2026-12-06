module

public import ProofProject.FiveNodeCompletionOmegaBridge

@[expose] public section


/-!
# Exact restart-three dynamics in ordered completion coordinates

The global completion retraction is an ambient weight supported on a fixed
finite face, whereas the local five- and six-node arguments use increasing
`Fin m` labels.  This file proves that extending an ordered face weight by
zero commutes exactly with the canonical cubic, its energy, the one-block
weight map, and the two-block return.  Consequently the ambient summable
pseudo-orbit defect descends, without a dimension-dependent constant, to the
ordered coordinates.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The moment Gram matrix of an ordered completion weight is exactly the
ambient moment Gram matrix of its zero extension. -/
theorem finiteMomentGram_orderedCompletionExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m r : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) :
    finiteMomentGram r (orderedCompletionSpectrum hlam data hcard) w =
      finiteMomentGram r lam
        (orderedCompletionExtension hlam data hcard w) := by
  ext j k
  unfold finiteMomentGram
  simpa [orderedCompletionSpectrum] using
    (sum_orderedCompletionExtension_mul hlam data hcard w
      (fun i ↦ lam i ^ ((j : ℕ) + (k : ℕ))))

/-- The leading-monomial moment tail is likewise unchanged by zero
extension. -/
theorem generalMonicMomentTail_orderedCompletionExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m r : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) :
    generalMonicMomentTail r
        (orderedCompletionSpectrum hlam data hcard) w =
      generalMonicMomentTail r lam
        (orderedCompletionExtension hlam data hcard w) := by
  funext j
  unfold generalMonicMomentTail
  simpa [orderedCompletionSpectrum] using
    (sum_orderedCompletionExtension_mul hlam data hcard w
      (fun i ↦ lam i ^ (r + (j : ℕ))))

/-- All lower coefficients of the canonical monic polynomial are preserved
by ordered completion extension. -/
theorem generalMonicCoefficients_orderedCompletionExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m r : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) :
    generalMonicCoefficients r
        (orderedCompletionSpectrum hlam data hcard) w =
      generalMonicCoefficients r lam
        (orderedCompletionExtension hlam data hcard w) := by
  unfold generalMonicCoefficients
  rw [finiteMomentGram_orderedCompletionExtension hlam data hcard w,
    generalMonicMomentTail_orderedCompletionExtension hlam data hcard w]

/-- The ordered and ambient canonical cubics have identical scalar
evaluation. -/
theorem threeStepWeightEval_orderedCompletionExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) (t : ℝ) :
    threeStepWeightEval (orderedCompletionSpectrum hlam data hcard) w t =
      threeStepWeightEval lam
        (orderedCompletionExtension hlam data hcard w) t := by
  unfold threeStepWeightEval
  rw [generalMonicCoefficients_orderedCompletionExtension
    hlam data hcard w]

/-- The ordered and ambient canonical cubic energies agree. -/
theorem threeStepWeightEnergy_orderedCompletionExtension
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) :
    threeStepWeightEnergy (orderedCompletionSpectrum hlam data hcard) w =
      threeStepWeightEnergy lam
        (orderedCompletionExtension hlam data hcard w) := by
  unfold threeStepWeightEnergy cubicMonicEnergy
  rw [generalMonicCoefficients_orderedCompletionExtension
    hlam data hcard w]
  simpa [orderedCompletionSpectrum] using
    (sum_orderedCompletionExtension_mul hlam data hcard w
      (fun i ↦ generalMonicEval 3
        (generalMonicCoefficients 3 lam
          (orderedCompletionExtension hlam data hcard w)) (lam i) ^ 2))

/-- Zero extension commutes exactly with one canonical restart-three weight
update. -/
theorem orderedCompletionExtension_threeStepWeightMap
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) :
    orderedCompletionExtension hlam data hcard
        (threeStepWeightMap
          (orderedCompletionSpectrum hlam data hcard) w) =
      threeStepWeightMap lam
        (orderedCompletionExtension hlam data hcard w) := by
  funext i
  by_cases hi : i ∈ data.completion
  · let e : Fin m ≃ {i // i ∈ data.completion} :=
      orderedSpectralIndexEquiv lam hlam data.completion hcard
    let j : Fin m := e.symm ⟨i, hi⟩
    have hij : e j = ⟨i, hi⟩ := e.apply_symm_apply ⟨i, hi⟩
    have hindex : (e j : ι) = i := congrArg Subtype.val hij
    rw [← hindex]
    simp only [e, j]
    rw [orderedCompletionExtension_orderedIndex]
    unfold threeStepWeightMap
    rw [orderedCompletionExtension_orderedIndex,
      threeStepWeightEval_orderedCompletionExtension,
      threeStepWeightEnergy_orderedCompletionExtension]
    rfl
  · rw [orderedCompletionExtension_eq_zero_of_not_mem
      hlam data hcard _ hi]
    exact (threeStepWeightMap_zero_of_zero
      (orderedCompletionExtension_eq_zero_of_not_mem
        hlam data hcard w hi)).symm

/-- Zero extension commutes exactly with the two-block weight return. -/
theorem orderedCompletionExtension_threeStepWeightReturn
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (w : Fin m → ℝ) :
    orderedCompletionExtension hlam data hcard
        (threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard) w) =
      threeStepWeightReturn lam
        (orderedCompletionExtension hlam data hcard w) := by
  unfold threeStepWeightReturn
  rw [orderedCompletionExtension_threeStepWeightMap hlam data hcard
      (threeStepWeightMap
        (orderedCompletionSpectrum hlam data hcard) w),
    orderedCompletionExtension_threeStepWeightMap hlam data hcard w]

/-- The ambient face retraction is the zero extension of its
ordered coordinates. -/
theorem orderedCompletionExtension_orderedCompletionRetraction
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) (n : ℕ) :
    orderedCompletionExtension hlam data hcard
        (orderedCompletionRetraction hlam data hcard n) =
      faceRetraction data.completion (spectralWeight (y (2 * n))) := by
  funext i
  by_cases hi : i ∈ data.completion
  · simp [orderedCompletionExtension, orderedCompletionRetraction, hi]
  · rw [orderedCompletionExtension_eq_zero_of_not_mem
      hlam data hcard _ hi]
    exact (faceRetraction_supported data.completion
      (spectralWeight (y (2 * n))) i hi).symm

/-- Restriction to ordered completion coordinates does not increase the
finite product distance. -/
theorem dist_orderedCompletionRestriction_le
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    (u v : ι → ℝ) :
    dist
        (fun j : Fin m ↦ u
          (orderedSpectralIndexEquiv lam hlam data.completion hcard j))
        (fun j : Fin m ↦ v
          (orderedSpectralIndexEquiv lam hlam data.completion hcard j)) ≤
      dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  change
    ‖(u - v) ∘ (fun j : Fin m ↦
      (orderedSpectralIndexEquiv lam hlam data.completion hcard j : ι))‖ ≤
      ‖u - v‖
  exact pi_norm_comp_le (u - v)
    (fun j : Fin m ↦
      (orderedSpectralIndexEquiv lam hlam data.completion hcard j : ι))

/-- Simplex membership descends from an ambient zero extension to the
ordered face weight. -/
theorem orderedCompletion_mem_stdSimplex_of_extension_mem
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    {w : Fin m → ℝ}
    (hw : orderedCompletionExtension hlam data hcard w ∈
      stdSimplex ℝ ι) :
    w ∈ stdSimplex ℝ (Fin m) := by
  constructor
  · intro j
    have hj := hw.1
      (orderedSpectralIndexEquiv lam hlam data.completion hcard j)
    simpa using hj
  · calc
      ∑ j : Fin m, w j =
          ∑ i : ι, orderedCompletionExtension hlam data hcard w i := by
        simpa using
          (sum_orderedCompletionExtension_mul hlam data hcard w
            (fun _ ↦ (1 : ℝ)))
      _ = 1 := hw.2

/-- Determinant, energy, and simplex regularity descend from the ambient
zero extension. -/
theorem orderedCompletion_mem_threeStepWeightRegularCompact_of_extension_mem
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    {delta energy : ℝ} {w : Fin m → ℝ}
    (hw : orderedCompletionExtension hlam data hcard w ∈
      threeStepWeightRegularCompact lam delta energy) :
    w ∈ threeStepWeightRegularCompact
      (orderedCompletionSpectrum hlam data hcard) delta energy := by
  refine ⟨⟨orderedCompletion_mem_stdSimplex_of_extension_mem
    hlam data hcard hw.1.1, ?_⟩, ?_⟩
  · rw [finiteMomentGram_orderedCompletionExtension]
    exact hw.1.2
  · rw [threeStepWeightEnergy_orderedCompletionExtension]
    exact hw.2

/-- Transition regularity also descends, since zero extension commutes with
the intermediate one-block map. -/
theorem orderedCompletion_mem_threeStepWeightTransitionCompact_of_extension_mem
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m)
    {delta energy : ℝ} {w : Fin m → ℝ}
    (hw : orderedCompletionExtension hlam data hcard w ∈
      threeStepWeightTransitionCompact lam delta energy) :
    w ∈ threeStepWeightTransitionCompact
      (orderedCompletionSpectrum hlam data hcard) delta energy := by
  constructor
  · exact orderedCompletion_mem_threeStepWeightRegularCompact_of_extension_mem
      hlam data hcard hw.1
  · apply orderedCompletion_mem_threeStepWeightRegularCompact_of_extension_mem
      hlam data hcard
    rw [orderedCompletionExtension_threeStepWeightMap]
    exact hw.2

/-- A completion-face retraction eventually belongs to one ordered
transition compact with positive margins. -/
theorem ThreeStepCompletionData.ordered_retraction_eventually_transitionCompact
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    ∃ delta energy : ℝ, 0 < delta ∧ 0 < energy ∧
      ∀ᶠ n in atTop,
        orderedCompletionRetraction hlam data hcard n ∈
          threeStepWeightTransitionCompact
            (orderedCompletionSpectrum hlam data hcard) delta energy := by
  obtain ⟨delta₀, energy₀, hdelta₀, henergy₀, hstrong⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta₀ / 2
  let energy := energy₀ / 2
  have hdelta : 0 < delta := div_pos hdelta₀ (by norm_num)
  have henergy : 0 < energy := div_pos henergy₀ (by norm_num)
  have hstrong' : ∀ᶠ n in atTop,
      spectralWeight (y (2 * n)) ∈
        threeStepWeightTransitionCompact lam
          (2 * delta) (2 * energy) := by
    have hdeltaEq : 2 * delta = delta₀ := by
      dsimp [delta]
      ring
    have henergyEq : 2 * energy = energy₀ := by
      dsimp [energy]
      ring
    simpa [hdeltaEq, henergyEq] using hstrong
  obtain ⟨N, _L, _hL, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy
      (fun n ↦ ⟨fun i ↦ sq_nonneg _, by
        simpa [spectralWeight] using
          isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩)
      hstrong' data.even_outside_summable.tendsto_atTop_zero
  refine ⟨delta, energy, hdelta, henergy, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  apply orderedCompletion_mem_threeStepWeightTransitionCompact_of_extension_mem
    hlam data hcard
  rw [orderedCompletionExtension_orderedCompletionRetraction]
  have hk := (htail k).2.2.1
  change faceRetraction data.completion
      (spectralWeight (y (2 * (N + k)))) ∈
    threeStepWeightTransitionCompact lam delta energy at hk
  exact hk

/-- The summable ambient completion-face pseudo-orbit defect descends to the
ordered `Fin m` return dynamics. -/
theorem ThreeStepCompletionData.ordered_retraction_pseudoorbit
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    {m : ℕ} (hcard : data.completion.card = m) :
    ∃ N : ℕ, Summable (fun n ↦
      dist
        (orderedCompletionRetraction hlam data hcard (N + (n + 1)))
        (threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard (N + n)))) := by
  obtain ⟨N, hpseudo⟩ := data.even_retraction_pseudoorbit
  refine ⟨N, Summable.of_nonneg_of_le (fun n ↦ dist_nonneg) (fun n ↦ ?_)
    hpseudo⟩
  let e : Fin m ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  have hbound := dist_orderedCompletionRestriction_le
    hlam data hcard
    (faceRetraction data.completion
      (spectralWeight (y (2 * (N + (n + 1))))))
    (threeStepWeightReturn lam
      (faceRetraction data.completion
        (spectralWeight (y (2 * (N + n))))))
  have hnext (j : Fin m) :
      faceRetraction data.completion
          (spectralWeight (y (2 * (N + (n + 1))))) (e j) =
        orderedCompletionRetraction hlam data hcard (N + (n + 1)) j := by
    rfl
  have hreturn (j : Fin m) :
      threeStepWeightReturn lam
          (faceRetraction data.completion
            (spectralWeight (y (2 * (N + n))))) (e j) =
        threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard (N + n)) j := by
    have hext := congrFun
      (orderedCompletionExtension_threeStepWeightReturn
        hlam data hcard
          (orderedCompletionRetraction hlam data hcard (N + n))) (e j)
    rw [orderedCompletionExtension_orderedIndex] at hext
    rw [orderedCompletionExtension_orderedCompletionRetraction] at hext
    exact hext.symm
  have hnextFun :
      orderedCompletionRetraction hlam data hcard (N + (n + 1)) =
        fun j : Fin m ↦
          faceRetraction data.completion
            (spectralWeight (y (2 * (N + (n + 1))))) (e j) := by
    funext j
    exact (hnext j).symm
  have hreturnFun :
      threeStepWeightReturn
          (orderedCompletionSpectrum hlam data hcard)
          (orderedCompletionRetraction hlam data hcard (N + n)) =
        fun j : Fin m ↦
          threeStepWeightReturn lam
            (faceRetraction data.completion
              (spectralWeight (y (2 * (N + n))))) (e j) := by
    funext j
    exact (hreturn j).symm
  rw [hnextFun, hreturnFun]
  simpa [e] using hbound

end

end ProofProject

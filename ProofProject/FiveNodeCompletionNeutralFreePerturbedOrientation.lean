module

public import ProofProject.FiveNodeCompletionAsymptoticReturn
public import ProofProject.ThreeStepCompletionGeometricPseudoOrbit
public import ProofProject.FiveNodeReturnFixedNormal
public import ProofProject.FiveNodeExternalReturnSignTransport
public import ProofProject.FiveNodeCompletionPivotFiniteVariation

@[expose] public section


/-!
# Neutral-free five-node completion via perturbed orientation

Geometric decay of the mass outside the completion face makes the ordered
completion retraction a geometrically perturbed exact five-node return.  The
endpoint-safe regular normal and recovery pivot are uniformly Lipschitz on a
common late compact, so the scalar perturbed-orientation theorem applies
directly.  This replaces the stronger stable-face shadow construction.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive five-node weight whose canonical cubic is nonzero at every
node has no pivot-node collision. -/
theorem fiveNode_pivot_gap_ne_of_positive_eval
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    ∀ i, lam i - fiveNodePivot lam w ≠ 0 := by
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have horth := generalMonicCoefficients_orthogonal 3 lam w hdet
  have henergy : 0 < generalMonicEnergy 3 lam w
      (generalMonicCoefficients 3 lam w) := by
    simpa [threeStepWeightEnergy, cubicMonicEnergy,
      generalMonicEnergy] using
        fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  intro i hzero
  have hrec := fiveNode_cubic_recovery_pivot
    hlam hw horth henergy i
  rw [hzero, mul_zero] at hrec
  exact (mul_ne_zero (hw i).ne' (by
    simpa only [threeStepWeightEval] using heval i)) hrec

/-- Positivity of the two consecutive one-block images follows from the two
corresponding nonvanishing evaluation families. -/
theorem fiveNode_threeStepWeightReturn_pos_of_positive_evals
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0)
    (hevalMap : ∀ i,
      threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) ≠ 0) :
    ∀ i, 0 < threeStepWeightReturn lam w i := by
  have hH : 0 < threeStepWeightEnergy lam w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hmapPos (i : Fin 5) : 0 < threeStepWeightMap lam w i :=
    threeStepWeightMap_pos (hw i) (heval i) hH
  have hJ : 0 < threeStepWeightEnergy lam
      (threeStepWeightMap lam w) :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hlam hmapPos
  intro i
  unfold threeStepWeightReturn
  exact threeStepWeightMap_pos (hmapPos i)
    (by simpa only [threeStepWeightPolynomial_eval] using hevalMap i) hJ

/-- With no signed-neutral external mode, geometric completion error and the
exact five-node return orientation force a singleton completion-pivot omega
set. -/
theorem ThreeStepCompletionData.fiveNodeCompletionPivotOmegaSubsingleton_of_neutralFree
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : ¬ (threeStepCompletionNeutralIndices data).Nonempty) :
    FiveNodeCompletionPivotOmegaSubsingleton hlam data hcard := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let W : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let R := fiveNodeUniformGapRadius mu
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hWpos (n : ℕ) (i : Fin 5) : 0 < W n i := by
    exact data.ordered_retraction_pos_of_spectralWeight_ne_zero
      hlam (fun k j ↦ by
        simpa [spectralWeight] using pow_ne_zero 2 (hnonzero k j))
      hcard n i
  have hWsum (n : ℕ) : ∑ i : Fin 5, W n i = 1 := by
    exact (orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by norm_num) n).2
  obtain ⟨theta, D, Npseudo, htheta0, htheta1, hD, hpseudo⟩ :=
    data.neutralFree_ordered_retraction_pseudodefect_geometric
      hlam hblock hnonzero hcard hneutral
  obtain ⟨delta, energy, evalMargin, hdelta, henergy,
      hevalMargin, hsafe⟩ :=
    data.exists_eventually_ordered_retraction_and_return_coordinateSafeCompact
      hlam hblock hcard
  have hthree :=
    data.eventually_ordered_retraction_three_phase_eval_ne_zero
      hlam hblock hcard
  have hsmall32 :=
    data.eventually_ordered_retraction_pivotDisplacement_small
      hlam hblock hnonzero hcard
  have hall : ∀ᶠ n in atTop,
      (W n ∈ fiveNodeCoordinateSafeCompact
          mu delta energy evalMargin ∧
        threeStepWeightReturn mu (W n) ∈
          fiveNodeCoordinateSafeCompact mu delta energy evalMargin) ∧
      ((∀ i : Fin 5, threeStepWeightEval mu (W n) (mu i) ≠ 0) ∧
        (∀ i : Fin 5, threeStepWeightEval mu
          (threeStepWeightMap mu (W n)) (mu i) ≠ 0) ∧
        (∀ i : Fin 5, threeStepWeightEval mu
          (threeStepWeightReturn mu (W n)) (mu i) ≠ 0)) ∧
      (∀ i : Fin 5,
        |fiveNodePivotDisplacement mu (W n) /
          (mu i - fiveNodePivot mu (W n))| ≤ 1 / 32) := by
    filter_upwards [hsafe, hthree, hsmall32] with n hnSafe hnEval hnSmall
    simpa only [mu, W] using And.intro hnSafe (And.intro hnEval hnSmall)
  obtain ⟨Ntail, htail⟩ := eventually_atTop.1 hall
  let M := Npseudo + Ntail
  let w : ℕ → Fin 5 → ℝ := fun n ↦ W (M + n)
  let wplus : ℕ → Fin 5 → ℝ := fun n ↦
    threeStepWeightReturn mu (w n)
  have hdata (n : ℕ) :
      (w n ∈ fiveNodeCoordinateSafeCompact
          mu delta energy evalMargin ∧
        wplus n ∈ fiveNodeCoordinateSafeCompact
          mu delta energy evalMargin) ∧
      ((∀ i : Fin 5, threeStepWeightEval mu (w n) (mu i) ≠ 0) ∧
        (∀ i : Fin 5, threeStepWeightEval mu
          (threeStepWeightMap mu (w n)) (mu i) ≠ 0) ∧
        (∀ i : Fin 5, threeStepWeightEval mu (wplus n) (mu i) ≠ 0)) ∧
      (∀ i : Fin 5,
        |fiveNodePivotDisplacement mu (w n) /
          (mu i - fiveNodePivot mu (w n))| ≤ 1 / 32) := by
    have hn := htail (M + n) (by
      dsimp only [M]
      omega)
    simpa only [w, wplus, W] using hn
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := hWpos _ i
  have hsum (n : ℕ) : ∑ i : Fin 5, w n i = 1 := hWsum _
  have hwplus (n : ℕ) (i : Fin 5) : 0 < wplus n i := by
    exact fiveNode_threeStepWeightReturn_pos_of_positive_evals
      hmu (hw n) (hdata n).2.1.1 (hdata n).2.1.2.1 i
  have hgap (n : ℕ) : ∀ i,
      mu i - fiveNodePivot mu (w n) ≠ 0 :=
    fiveNode_pivot_gap_ne_of_positive_eval
      hmu (hw n) (hdata n).2.1.1
  have hgapPlus (n : ℕ) : ∀ i,
      mu i - fiveNodePivot mu (wplus n) ≠ 0 :=
    fiveNode_pivot_gap_ne_of_positive_eval
      hmu (hwplus n) (hdata n).2.1.2.2
  have hreturn (n : ℕ) (i : Fin 5) : wplus n i = w n i *
      (1 - fiveNodePivotDisplacement mu (w n) /
        (mu i - fiveNodePivot mu (w n))) ^ 2 /
      fiveNodeReturnNormalization mu (w n) := by
    exact fiveNode_threeStepWeightReturn_profile
      hmu (hw n) (hsum n) (hdata n).2.1.1 i
  have hsmall : ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop,
      ∀ i : Fin 5,
        |fiveNodePivotDisplacement mu (w n) /
          (mu i - fiveNodePivot mu (w n))| ≤ eps := by
    intro eps heps
    have hbase :=
      data.eventually_ordered_retraction_relativePivotDisplacement_le
        hlam hblock hnonzero hcard eps heps
    have hshift := (tendsto_add_atTop_nat M).eventually hbase
    simpa only [w, W, mu, Function.comp_apply, Nat.add_comm] using hshift
  have hnormalization : Tendsto
      (fun n ↦ fiveNodeReturnNormalization mu (w n))
      atTop (nhds 1) := by
    have hbase :=
      data.ordered_retraction_returnNormalization_tendsto_one
        hlam hblock hnonzero hcard
    have hshift := hbase.comp (tendsto_add_atTop_nat M)
    apply hshift.congr'
    filter_upwards [] with n
    simp only [w, W, mu, Function.comp_apply, Nat.add_comm]
  have hfixed (n : ℕ)
      (hnormal : fiveNodeMomentNormal mu (w n)
        (fiveNodePivot mu (w n)) = 0) :
      wplus n = w n := by
    exact fiveNode_threeStepWeightReturn_eq_self_of_momentNormal_eq_zero
      hmu (hw n) (hsum n) (hdata n).2.1.1 hnormal
  have hnormalZero (n : ℕ)
      (hnormal : fiveNodeMomentNormal mu (w n)
        (fiveNodePivot mu (w n)) = 0) :
      fiveNodeMomentNormal mu (wplus n)
        (fiveNodePivot mu (wplus n)) = 0 := by
    rw [hfixed n hnormal]
    exact hnormal
  have hpivotZero (n : ℕ)
      (hnormal : fiveNodeMomentNormal mu (w n)
        (fiveNodePivot mu (w n)) = 0) :
      fiveNodePivot mu (wplus n) = fiveNodePivot mu (w n) := by
    rw [hfixed n hnormal]
  obtain ⟨L, hL, hLip⟩ :=
    exists_real_lipschitz_bound_fiveNodeRegularCoordinates_safeCompact
      mu hmu hdelta henergy hevalMargin
  let C : ℝ := 1 + 3 * R ^ 2 + 2 * L * D
  have hC : 0 < C := by
    have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
    have hLD : 0 ≤ L * D := mul_nonneg hL hD
    dsimp only [C]
    nlinarith
  have hcoeffBound (n : ℕ) :
      |fiveNodeReturnPivotDriftCoefficient mu (w n) (wplus n)| ≤ C := by
    calc
      |fiveNodeReturnPivotDriftCoefficient mu (w n) (wplus n)| ≤
          3 * R ^ 2 := by
        exact fiveNode_abs_returnPivotDriftCoefficient_le
          hmu (hw n) (hwplus n) (hsum n) (hgap n) (hreturn n)
            (hdata n).2.2
      _ ≤ C := by
        have hLD : 0 ≤ L * D := mul_nonneg hL hD
        dsimp only [C]
        linarith
  have hcoeffSign (n : ℕ) :
      0 ≤ fiveNodeReturnPivotDriftCoefficient mu (w n) (wplus n) := by
    exact fiveNode_returnPivotDriftCoefficient_nonneg
      hmu (hw n) (hwplus n) (hsum n) (hgap n) (hreturn n)
        (hdata n).2.2
  have hdefect (n : ℕ) :
      dist (w (n + 1)) (wplus n) ≤ D * theta ^ n := by
    have hp := hpseudo (Ntail + n)
    have hleft : w (n + 1) = W
        (Npseudo + ((Ntail + n) + 1)) := by
      dsimp only [w, M]
      congr 1
      omega
    have hright : w n = W (Npseudo + (Ntail + n)) := by
      dsimp only [w, M]
      congr 1
      omega
    have hp' : dist (w (n + 1)) (wplus n) ≤
        D * theta ^ (Ntail + n) := by
      simpa only [wplus, hleft, hright] using hp
    have hpow : theta ^ (Ntail + n) ≤ theta ^ n := by
      rw [pow_add]
      have hpowTail : theta ^ Ntail ≤ 1 :=
        pow_le_one₀ htheta0 htheta1.le
      have hpowN : 0 ≤ theta ^ n := pow_nonneg htheta0 n
      nlinarith
    exact hp'.trans (mul_le_mul_of_nonneg_left hpow hD)
  have hcoordinateError (n : ℕ) :
      |fiveNodeMomentNormal mu (w (n + 1))
            (fiveNodePivot mu (w (n + 1))) -
          fiveNodeMomentNormal mu (wplus n)
            (fiveNodePivot mu (wplus n))| +
        |fiveNodePivot mu (w (n + 1)) -
          fiveNodePivot mu (wplus n)| ≤ C * theta ^ n := by
    have hcoord := hLip
      (w (n + 1)) (hdata (n + 1)).1.1
      (wplus n) (hdata n).1.2
    have herr := fiveNode_regularCoordinate_error_sum_le hcoord
    have hcanonNext : fiveNodeCanonicalRegularNormal mu (w (n + 1)) =
        fiveNodeMomentNormal mu (w (n + 1))
          (fiveNodePivot mu (w (n + 1))) :=
      fiveNodeCanonicalRegularNormal_eq_momentNormal
        hmu (hw (n + 1)) (by
          simpa only [threeStepWeightPolynomial_eval] using
            (hdata (n + 1)).2.1.1)
    have hcanonPlus : fiveNodeCanonicalRegularNormal mu (wplus n) =
        fiveNodeMomentNormal mu (wplus n)
          (fiveNodePivot mu (wplus n)) :=
      fiveNodeCanonicalRegularNormal_eq_momentNormal
        hmu (hwplus n) (by
          simpa only [threeStepWeightPolynomial_eval] using
            (hdata n).2.1.2.2)
    have hpivotNext := fiveNodeCurrentRecoveryPivot_eq_pivot
      hmu (hw (n + 1))
    have hpivotPlus := fiveNodeCurrentRecoveryPivot_eq_pivot
      hmu (hwplus n)
    calc
      |fiveNodeMomentNormal mu (w (n + 1))
              (fiveNodePivot mu (w (n + 1))) -
            fiveNodeMomentNormal mu (wplus n)
              (fiveNodePivot mu (wplus n))| +
          |fiveNodePivot mu (w (n + 1)) -
            fiveNodePivot mu (wplus n)| =
          |fiveNodeCanonicalRegularNormal mu (w (n + 1)) -
            fiveNodeCanonicalRegularNormal mu (wplus n)| +
          |fiveNodeCurrentRecoveryPivot mu (w (n + 1)) -
            fiveNodeCurrentRecoveryPivot mu (wplus n)| := by
        rw [hcanonNext, hcanonPlus, hpivotNext, hpivotPlus]
      _ ≤ 2 * L * dist (w (n + 1)) (wplus n) := herr
      _ ≤ 2 * L * (D * theta ^ n) := by
        exact mul_le_mul_of_nonneg_left (hdefect n) (by positivity)
      _ ≤ C * theta ^ n := by
        have hpow : 0 ≤ theta ^ n := pow_nonneg htheta0 n
        have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
        dsimp only [C]
        nlinarith
  obtain ⟨pivotStar, hpivotTail⟩ :=
    fiveNode_geometricPseudoOrbit_pivot_tendsto
      hmu hC htheta0 htheta1 hw hwplus hsum hgap hgapPlus hreturn
        hsmall hnormalization hnormalZero hpivotZero hcoeffBound hcoeffSign
          hcoordinateError
  have hmovingTail : Tendsto
      (fun n ↦ fiveNodeCompletionMovingPivot hlam data hcard (M + n))
      atTop (nhds pivotStar) := by
    apply hpivotTail.congr'
    filter_upwards [] with n
    symm
    simpa only [w, W, mu] using
      fiveNodeCompletionMovingPivot_eq_pivot
        hlam hnonzero data hcard (M + n)
  have hmoving : Tendsto
      (fiveNodeCompletionMovingPivot hlam data hcard)
      atTop (nhds pivotStar) := by
    apply (tendsto_add_atTop_iff_nat M).mp
    simpa only [Nat.add_comm] using hmovingTail
  have htrack := data.fiveNodeCompletionMovingPivot_tracks
    hlam hblock hnonzero hcard
  have hrecovery : Tendsto
      (fun n ↦ fiveNodeCompletionRecoveryPivot hlam data hcard
        (orderedCompletionRetraction hlam data hcard n))
      atTop (nhds pivotStar) := by
    have hsub := hmoving.sub htrack
    convert hsub using 1
    · ext n
      ring
    · ring
  intro u z hu hz
  exact fiveNodeCompletionPivotOmegaSubsingleton_of_recoveryPivot_tendsto
    hlam data hcard hrecovery hu hz

/-- Consumer form of the neutral-free result for the existing positive-omega
rigidity closure. -/
theorem fiveNodeCompletionPositiveOmegaPivotRigidity_of_neutralFree
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : ¬ (threeStepCompletionNeutralIndices data).Nonempty) :
    FiveNodeCompletionPositiveOmegaPivotRigidity hlam data hcard := by
  have hpivot : FiveNodeCompletionPivotOmegaSubsingleton
      hlam data hcard := by
    exact data.fiveNodeCompletionPivotOmegaSubsingleton_of_neutralFree
      hlam hblock hnonzero hcard hneutral
  intro w hw _hwpos z hz
  exact hpivot hz hw

end

end ProofProject

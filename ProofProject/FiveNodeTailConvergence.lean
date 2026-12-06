module

public import ProofProject.EventualOrientation
public import ProofProject.FiveNodeAsymptotics
public import ProofProject.FiveNodeSignBounds
public import ProofProject.ThreeStepWeightRecovery

@[expose] public section


/-!
# Convergence of an exact positive five-node tail

The boundary-uniform recovery ratio reduces every endpoint to the same
small-displacement estimate.  The reciprocal normal then keeps its sign and
orients the bounded recovery pivot.  Convergence of the pivot, cubic, and
energy recovers all five squared weights.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

/-- An exact restart-three orbit on five injectively indexed nodes converges
on both parities, provided its limiting cubics complete all five nodes and no
coordinate is deleted on the tail. -/
theorem fiveNodeOrbit_even_odd_tendsto
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → Fin 5 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ} (hHpos : 0 < H)
    (hcEven : Tendsto (fun n ↦ threeStepCoefficients lam (y (2 * n)))
      atTop (nhds cEven))
    (henergy : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hcompletion : ∀ i : Fin 5,
      threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i) = H) :
    ∃ u v : Fin 5 → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  let w : ℕ → Fin 5 → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let theta : ℕ → ℝ := fun n ↦ fiveNodePivot lam (w n)
  let A : ℕ → ℝ := fun n ↦ fiveNodeMomentNormal lam (w n) (theta n)
  let B : ℕ → ℝ := fun n ↦ fiveNodeMomentCurvature lam (w n) (theta n)
  let delta : ℕ → ℝ := fun n ↦ A n / B n
  let Nret : ℕ → ℝ := fun n ↦ 1 - A n ^ 2 / B n
  have hw (n : ℕ) (i : Fin 5) : 0 < w n i := by
    exact sq_pos_of_ne_zero (hnonzero (2 * n) i)
  have hsumw (n : ℕ) : ∑ i : Fin 5, w n i = 1 := by
    simpa [w, spectralWeight] using
      isThreeStepSpectralBlock_source_unit (hblock (2 * n))
  have heval (n : ℕ) (i : Fin 5) :
      threeStepEval lam (y (2 * n)) (lam i) ≠ 0 := by
    intro hi
    have hnext := isThreeStepSpectralBlock_eq (hblock (2 * n)) i
    rw [hi] at hnext
    norm_num at hnext
    exact hnonzero (2 * n + 1) i hnext
  have horth (n : ℕ) : ∀ j : Fin 3,
      ∑ i : Fin 5, w n i *
        generalMonicEval 3 (threeStepCoefficients lam (y (2 * n)))
          (lam i) * lam i ^ (j : ℕ) = 0 := by
    intro j
    simpa [w, threeStepEval] using
      isThreeStepSpectralBlock_orthogonal (hblock (2 * n)) j
  have hgap (n : ℕ) (i : Fin 5) : lam i - theta n ≠ 0 := by
    have hpartner := fiveNode_block_partnerWeight
      hlam (hblock (2 * n)) (hnonzero (2 * n)) i
    intro hzero
    change lam i - fiveNodePivot lam (spectralWeight (y (2 * n))) = 0 at hzero
    rw [hzero] at hpartner
    norm_num at hpartner
    exact (sq_pos_of_ne_zero (hnonzero (2 * n + 1) i)).ne' hpartner
  have hBpos (n : ℕ) : 0 < B n := by
    have hterm (i : Fin 5) : 0 < w n i / (lam i - theta n) ^ 2 :=
      div_pos (hw n i) (sq_pos_of_ne_zero (hgap n i))
    change 0 < ∑ i : Fin 5, w n i / (lam i - theta n) ^ 2
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))
  have hreturn (n : ℕ) (i : Fin 5) :
      w (n + 1) i = w n i *
        (1 - delta n / (lam i - theta n)) ^ 2 / Nret n := by
    have h := fiveNode_block_weightReturn hlam
      (hblock (2 * n)) (hblock (2 * n + 1))
      (hnonzero (2 * n)) (hnonzero (2 * n + 1)) i
    simpa [w, theta, A, B, delta, Nret,
      fiveNodePivotDisplacement, fiveNodeReturnNormalization,
      show 2 * (n + 1) = 2 * n + 2 by omega] using h
  have hAtendsto : Tendsto A atTop (nhds 0) := by
    simpa [A, theta, w] using
      fiveNodeOrbit_momentNormal_tendsto_zero hlam hblock hnonzero hHpos
        hcEven henergy hcompletion
  obtain ⟨s0, hs0, hratio⟩ :=
    fiveNodeOrbit_eventually_ratio_lower_bound hlam hblock hnonzero hHpos
      hcEven henergy (fun i ↦ by
        intro hi
        have hc := hcompletion i
        rw [hi, zero_mul] at hc
        exact hHpos.ne' hc.symm)
  have hAabs : ∀ᶠ n in atTop, |A n| < s0 / 32 := by
    have habsT : Tendsto (fun n ↦ |A n|) atTop (nhds 0) := by
      convert (continuous_abs.tendsto 0).comp hAtendsto using 1 <;>
        simp [Function.comp_def]
    exact habsT.eventually (eventually_lt_nhds (by positivity))
  have hsmall : ∀ᶠ n in atTop, ∀ i : Fin 5,
      |delta n / (lam i - theta n)| ≤ 1 / 32 := by
    filter_upwards [hratio, hAabs] with n hnratio hnA
    intro i
    have hbound := fiveNode_abs_pivotDisplacement_div_gap_le
      (lam := lam) (w := w n) (s0 := s0)
      (fun j ↦ (hw n j).le) hs0 i (hnratio i)
    change |delta n / (lam i - theta n)| ≤ 1 / 32
    calc
      |delta n / (lam i - theta n)| ≤ |A n| / s0 := by
        simpa [delta, A, B, theta, fiveNodePivotDisplacement] using hbound
      _ ≤ 1 / 32 := by
        apply (div_le_iff₀ hs0).2
        nlinarith
  have hzeroFixed (n : ℕ) (hzero : A n = 0) :
      w (n + 1) = w n ∧ A (n + 1) = 0 ∧ theta (n + 1) = theta n := by
    have hd : delta n = 0 := by simp [delta, hzero]
    have hN : Nret n = 1 := by simp [Nret, hzero]
    have hwEq : w (n + 1) = w n := by
      funext i
      rw [hreturn n i, hd, hN]
      norm_num
    refine ⟨hwEq, ?_, ?_⟩
    · simpa [A, theta, hwEq] using hzero
    · simp [theta, hwEq]
  have hsign : ∀ᶠ n in atTop,
      (0 < A n → 0 < A (n + 1)) ∧
      (A n < 0 → A (n + 1) < 0) ∧
      (A n = 0 → A (n + 1) = 0) := by
    filter_upwards [hsmall] with n hnsmall
    have hstrict := fiveNode_normalReturn_strict_sign
      (lam := lam) (w := w n) (wplus := w (n + 1)) hlam
      (hw n) (hw (n + 1)) (hsumw n) (hgap n) (hgap (n + 1))
      (by
        intro i
        simpa [theta, A, B, delta, Nret,
          fiveNodePivotDisplacement, fiveNodeReturnNormalization] using
          hreturn n i)
      (by
        intro i
        simpa [theta, A, B, delta, fiveNodePivotDisplacement] using
          hnsmall i)
    exact ⟨hstrict.1, hstrict.2, fun hz ↦ (hzeroFixed n hz).2.1⟩
  have horient : ∀ᶠ n in atTop,
      (0 < A n → theta n ≤ theta (n + 1)) ∧
      (A n < 0 → theta (n + 1) ≤ theta n) ∧
      (A n = 0 → theta (n + 1) = theta n) := by
    filter_upwards [hsmall] with n hnsmall
    have ht := fiveNode_abs_returnedPivotIncrement_sub_two_displacement_le
      (lam := lam) (w := w n) (wplus := w (n + 1)) hlam
      (hw n) (hw (n + 1)) (hgap n) (hBpos n).ne'
      (by
        intro i
        simpa [theta, A, B, delta, Nret,
          fiveNodePivotDisplacement, fiveNodeReturnNormalization] using
          hreturn n i)
      (eps := (1 : ℝ) / 32) (by norm_num)
      (by
        intro i
        simpa [theta, A, B, delta, fiveNodePivotDisplacement] using
          hnsmall i)
    change |(theta (n + 1) - theta n) - 2 * delta n| ≤
      (1 / 32) * |delta n| at ht
    constructor
    · intro hA
      have hd : 0 < delta n := by
        dsimp [delta]
        exact div_pos hA (hBpos n)
      have hlower := (abs_le.mp ht).1
      rw [abs_of_pos hd] at hlower
      linarith
    · constructor
      · intro hA
        have hd : delta n < 0 := by
          dsimp [delta]
          exact div_neg_of_neg_of_pos hA (hBpos n)
        have hupper := (abs_le.mp ht).2
        rw [abs_of_neg hd] at hupper
        linarith
      · intro hz
        exact (hzeroFixed n hz).2.2
  let M : ℝ := ∑ i : Fin 5, |lam i|
  have hnodeAbs (i : Fin 5) : |lam i| ≤ M := by
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j))
      (Finset.mem_univ i)
  have hthetaBounds (n : ℕ) : theta n ∈ Set.Icc (-M) M := by
    apply fiveNodePivot_mem_Icc hlam (hw n)
    · intro i
      exact (abs_le.mp (hnodeAbs i)).1
    · intro i
      exact (abs_le.mp (hnodeAbs i)).2
  have habove : BddAbove (Set.range theta) := by
    exact ⟨M, fun x hx ↦ by
      obtain ⟨n, rfl⟩ := hx
      exact (hthetaBounds n).2⟩
  have hbelow : BddBelow (Set.range theta) := by
    exact ⟨-M, fun x hx ↦ by
      obtain ⟨n, rfl⟩ := hx
      exact (hthetaBounds n).1⟩
  obtain ⟨thetaStar, htheta⟩ :=
    eventual_sign_oriented_tendsto hsign horient habove hbelow
  have henergyEven : Tendsto (fun n ↦ threeStepEnergy lam (y (2 * n)))
      atTop (nhds H) := by
    simpa [threeStepOrbitEnergy, Function.comp_def] using
      henergy.comp
        (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
  let wStar : Fin 5 → ℝ := fun i ↦
    H * fiveNodeNodalWeight lam i * (lam i - thetaStar) /
      threeStepLimitEval cEven (lam i)
  have hwTendsto : Tendsto w atTop (nhds wStar) := by
    apply tendsto_pi_nhds.2
    intro i
    have hPeval : threeStepLimitEval cEven (lam i) ≠ 0 := by
      intro hi
      have hc := hcompletion i
      rw [hi, zero_mul] at hc
      exact hHpos.ne' hc.symm
    have hevalLim : Tendsto
        (fun n ↦ threeStepEval lam (y (2 * n)) (lam i)) atTop
        (nhds (threeStepLimitEval cEven (lam i))) := by
      simpa [threeStepEval] using
        tendsto_threeStepLimitEval_of_coefficients hcEven (lam i)
    have hrhs : Tendsto
        (fun n ↦ threeStepEnergy lam (y (2 * n)) *
          fiveNodeNodalWeight lam i * (lam i - theta n) /
            threeStepEval lam (y (2 * n)) (lam i))
        atTop (nhds (wStar i)) := by
      convert (((henergyEven.mul tendsto_const_nhds).mul
        (tendsto_const_nhds.sub htheta)).div hevalLim hPeval) using 1 <;>
        rfl
    apply hrhs.congr'
    filter_upwards [] with n
    symm
    simpa [w, theta, threeStepEnergy, cubicMonicEnergy,
      generalMonicEnergy, threeStepEval] using
      fiveNode_cubic_recovery_weight hlam (hw n) (horth n)
        (isThreeStepSpectralBlock_energy_pos (hblock (2 * n)))
        (heval n) i
  apply threeStepOrbit_even_odd_tendsto_of_weight_tendsto hblock
  simpa [w] using hwTendsto

/-- The completion alternative is automatic: if one of the five nodes is not
in the limiting completion, every even cluster point has exactly four active
nodes and the four-support theorem applies. -/
theorem fiveNodeOrbit_even_odd_tendsto_unconditional
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → Fin 5 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0) :
    ∃ u v : Fin 5 → ℝ,
      Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
      Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨cEven, cOdd, H, hHpos, hcEven, hcOdd, hH, hqEven, hqOdd⟩ :=
    threeStepOrbit_exists_limit_factors hblock
  by_cases hcompletion : ∀ i : Fin 5,
      threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i) = H
  · exact fiveNodeOrbit_even_odd_tendsto hlam hblock hnonzero hHpos
      hcEven hH hcompletion
  · have hexternal : ∃ i : Fin 5,
        threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i) ≠ H := by
      exact Classical.not_forall.mp hcompletion
    let completionIndices : Finset (Fin 5) :=
      Finset.univ.filter fun i ↦
        threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i) = H
    have hproper : completionIndices ⊂ (Finset.univ : Finset (Fin 5)) := by
      rw [Finset.filter_ssubset]
      obtain ⟨i, hi⟩ := hexternal
      exact ⟨i, Finset.mem_univ _, hi⟩
    have hcompletionCard :
        (threeStepCompletionValues lam cEven cOdd H).card ≤ 4 := by
      change (completionIndices.image lam).card ≤ 4
      rw [Finset.card_image_of_injective completionIndices hlam]
      have hlt := Finset.card_lt_card hproper
      have huniv : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
      rw [huniv] at hlt
      omega
    apply threeStepOrbit_even_odd_tendsto_of_four_support hlam hblock
    intro φ hφ u hu
    have hsubset := threeStepOrbit_evenCluster_active_completion
      hblock hHpos hH hqEven hφ hu
    have hvalues : (threeStepActiveSpectralValues lam u).card ≤ 4 :=
      (Finset.card_le_card hsubset).trans hcompletionCard
    have hactiveEq : (threeStepActiveSpectralValues lam u).card =
        (activeIndices u).card := by
      unfold threeStepActiveSpectralValues activeIndices
      exact Finset.card_image_of_injective _ hlam
    have hle4 : (activeIndices u).card ≤ 4 := by
      rw [← hactiveEq]
      exact hvalues
    have hnot : ¬ HasAtMostThreeActiveSpectralValues lam u :=
      threeStepOrbit_cluster_not_atMostThree hblock
        (hφ.const_mul (by omega : 0 < 2)) hu
    have hnle3 : ¬ (activeIndices u).card ≤ 3 := by
      intro hle3
      exact hnot
        (hasAtMostThreeActiveSpectralValues_of_activeIndices_card_le_three
          lam u hle3)
    omega

end

end ProofProject

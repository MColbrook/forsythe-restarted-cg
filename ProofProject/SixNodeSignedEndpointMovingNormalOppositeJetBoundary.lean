module

public import ProofProject.SixNodeSignedEndpointMovingNormalOppositeJet

@[expose] public section


/-!
# Boundary extension of the opposite-normal first jets

The root-shear calculation is initially available on the positive part of
the zero-normal sheet.  In the signed endpoint chart the two deleted masses
are exact squares of the signed amplitudes, while every retained mass stays
positive near the base.  The locus where both signed amplitudes are nonzero
is dense.  Continuity of the first derivative therefore extends both cross
jets to the whole zero-normal sheet.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

/-- The paired opposite-normal first jets vanish on the full local
zero-normal sheet, including both deleted-mass boundary faces. -/
theorem eventually_sixNodeSignedEndpointMovingNormalRootIncrements_opposite_fderiv_eq_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
      lam base gamma beta pivot inv movingInv
    let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
      lam base gamma beta pivot inv movingInv
    let dRho : SixNodeSignedEndpointParameterizedTarget :=
      ((0, 0), (0, ![0, 1]))
    let dSigma : SixNodeSignedEndpointParameterizedTarget :=
      ((0, 0), (0, ![1, 0]))
    ∀ᶠ t in nhds target₀, t.2.2 = 0 →
      (fderiv ℝ deltaRho t) dRho = 0 ∧
        (fderiv ℝ deltaSigma t) dSigma = 0 := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let source := fun t ↦ inv (movingInv t)
  let chart := fun t ↦ ((source t).2, (source t).1)
  let W := fun t ↦ sixNodeSignedEndpointWeight
    base gamma beta pivot (chart t)
  let deltaRho := sixNodeSignedEndpointMovingNormalLowerRootIncrement
    lam base gamma beta pivot inv movingInv
  let deltaSigma := sixNodeSignedEndpointMovingNormalUpperRootIncrement
    lam base gamma beta pivot inv movingInv
  let dRho : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![0, 1]))
  let dSigma : SixNodeSignedEndpointParameterizedTarget :=
    ((0, 0), (0, ![1, 0]))
  let pack : ((ℝ × ℝ) × ℝ) →
      SixNodeSignedEndpointParameterizedTarget :=
    fun a ↦ (a.1, (a.2, 0))
  let a₀ : (ℝ × ℝ) × ℝ := (target₀.1, target₀.2.1)
  have hamplitude₀ : target₀.1 = 0 := by rfl
  have hnormal₀ : target₀.2.2 = 0 :=
    sixNodeSignedEndpointJointCoordinateMap_zero_normal
      hlam hdet henergy hdetNext henergyNext hfixed
  have hpack₀ : pack a₀ = target₀ := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    exact hnormal₀.symm
  have hpackSmooth : ContDiff ℝ ⊤ pack := by
    dsimp [pack]
    fun_prop
  have hpackT : Tendsto pack (nhds a₀) (nhds target₀) := by
    rw [← hpack₀]
    exact hpackSmooth.continuous.continuousAt.tendsto
  have hinv₀ : inv target₀ = 0 :=
    sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hmoving₀ : movingInv target₀ = target₀ :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingSmooth : ContDiffAt ℝ ⊤ movingInv target₀ :=
    contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingT : Tendsto movingInv (nhds target₀) (nhds target₀) := by
    simpa only [hmoving₀] using hmovingSmooth.continuousAt.tendsto
  have hinvSmoothRaw : ContDiffAt ℝ ⊤ inv target₀ :=
    contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinvSmooth : ContDiffAt ℝ ⊤ inv (movingInv target₀) := by
    rw [hmoving₀]
    exact hinvSmoothRaw
  have hsourceSmooth : ContDiffAt ℝ ⊤ source target₀ :=
    hinvSmooth.comp target₀ hmovingSmooth
  have hsource₀ : source target₀ = 0 := by
    simp [source, hmoving₀, hinv₀]
  have hchartSmooth : ContDiffAt ℝ ⊤ chart target₀ := by
    have hreorder : ContDiff ℝ ⊤
        (fun s : SixNodeSignedEndpointParameterizedSource gamma beta ↦
          ((s.2, s.1) : SixNodeSignedEndpointWeightChartSpace gamma beta)) := by
      fun_prop
    exact hreorder.contDiffAt.comp target₀ hsourceSmooth
  have hchart₀ : chart target₀ =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    change ((source target₀).2, (source target₀).1) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta
    rw [hsource₀]
    rfl
  have hWSmooth : ContDiffAt ℝ ⊤ W target₀ :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt.comp target₀ hchartSmooth
  have hW₀ : W target₀ = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (chart target₀) = base
    rw [hchart₀]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hretainedPositive : ∀ᶠ t in nhds target₀,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W t i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hig : i = gamma
    · filter_upwards [] with t
      intro hne
      exact (hne hig).elim
    by_cases hib : i = beta
    · filter_upwards [] with t
      intro _ hne
      exact (hne hib).elim
    have hi : Tendsto (fun t ↦ W t i) (nhds target₀)
        (nhds (base i)) := by
      have h := (continuousAt_apply i (W target₀)).tendsto.comp
        hWSmooth.continuousAt.tendsto
      simpa only [Function.comp_def, hW₀] using h
    have hpos := hi.eventually (eventually_gt_nhds
      (hbaseRetained i hig hib))
    filter_upwards [hpos] with t ht
    intro _ _
    exact ht
  have hmovingAmp :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvAmpRaw :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinvAmp := hmovingT.eventually hinvAmpRaw
  have hsourceAmp : ∀ᶠ t in nhds target₀, (source t).1 = t.1 := by
    filter_upwards [hmovingAmp, hinvAmp] with t hm hi
    rw [show (source t).1 = (movingInv t).1 by exact hi, hm]
  have hdeltaRhoSmooth : ContDiffAt ℝ ⊤ deltaRho target₀ := by
    have houter := contDiffAt_sixNodeSignedEndpointLowerRootIncrement
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta
    have houterAt : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointLowerRootIncrement
          lam base gamma beta pivot) (chart target₀) := by
      rw [hchart₀]
      exact houter
    change ContDiffAt ℝ ⊤
      (fun t ↦ sixNodeSignedEndpointLowerRootIncrement
        lam base gamma beta pivot (chart t)) target₀
    exact houterAt.comp target₀ hchartSmooth
  have hdeltaSigmaSmooth : ContDiffAt ℝ ⊤ deltaSigma target₀ := by
    have houter := contDiffAt_sixNodeSignedEndpointUpperRootIncrement
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hdet henergy hdetNext henergyNext hfixed hgb
      hbaseGamma hbaseBeta
    have houterAt : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointUpperRootIncrement
          lam base gamma beta pivot) (chart target₀) := by
      rw [hchart₀]
      exact houter
    change ContDiffAt ℝ ⊤
      (fun t ↦ sixNodeSignedEndpointUpperRootIncrement
        lam base gamma beta pivot (chart t)) target₀
    exact houterAt.comp target₀ hchartSmooth
  have hdeltaRhoLocal : ∀ᶠ t in nhds target₀,
      ContDiffAt ℝ 2 deltaRho t :=
    (hdeltaRhoSmooth.of_le (by simp)).eventually (by simp)
  have hdeltaSigmaLocal : ∀ᶠ t in nhds target₀,
      ContDiffAt ℝ 2 deltaSigma t :=
    (hdeltaSigmaSmooth.of_le (by simp)).eventually (by simp)
  have hpositiveJet :=
    eventually_sixNodeSignedEndpointMovingNormalRootIncrements_opposite_fderiv_eq_zero_of_positive
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hallTarget : ∀ᶠ t in nhds target₀,
      ContDiffAt ℝ 2 deltaRho t ∧
      ContDiffAt ℝ 2 deltaSigma t ∧
      (source t).1 = t.1 ∧
      (∀ i, i ≠ gamma → i ≠ beta → 0 < W t i) ∧
      (t.2.2 = 0 → (∀ i, 0 < W t i) →
        (fderiv ℝ deltaRho t) dRho = 0 ∧
          (fderiv ℝ deltaSigma t) dSigma = 0) := by
    filter_upwards [hdeltaRhoLocal, hdeltaSigmaLocal, hsourceAmp,
      hretainedPositive, hpositiveJet] with t hr hs ha hp hj
    exact ⟨hr, hs, ha, hp, hj⟩
  have hallA : ∀ᶠ a in nhds a₀,
      ContDiffAt ℝ 2 deltaRho (pack a) ∧
      ContDiffAt ℝ 2 deltaSigma (pack a) ∧
      (source (pack a)).1 = (pack a).1 ∧
      (∀ i, i ≠ gamma → i ≠ beta → 0 < W (pack a) i) ∧
      ((pack a).2.2 = 0 → (∀ i, 0 < W (pack a) i) →
        (fderiv ℝ deltaRho (pack a)) dRho = 0 ∧
          (fderiv ℝ deltaSigma (pack a)) dSigma = 0) :=
    hpackT.eventually hallTarget
  rcases mem_nhds_iff.1 hallA with ⟨U, hUsub, hUopen, ha₀U⟩
  let G : ((ℝ × ℝ) × ℝ) → ℝ × ℝ := fun a ↦
    ((fderiv ℝ deltaRho (pack a)) dRho,
      (fderiv ℝ deltaSigma (pack a)) dSigma)
  let D : Set ((ℝ × ℝ) × ℝ) :=
    (({0}ᶜ ×ˢ {0}ᶜ) ×ˢ Set.univ)
  have hD : Dense D := by
    exact ((dense_compl_singleton (0 : ℝ)).prod
      (dense_compl_singleton (0 : ℝ))).prod dense_univ
  have hGContinuous : ContinuousOn G U := by
    intro a ha
    have hdata := hUsub ha
    have hrho := (hdata.1.continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const : ContinuousAt
        (fun _ : SixNodeSignedEndpointParameterizedTarget ↦ dRho) (pack a))
    have hsigma := (hdata.2.1.continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const : ContinuousAt
        (fun _ : SixNodeSignedEndpointParameterizedTarget ↦ dSigma) (pack a))
    exact ((hrho.comp hpackSmooth.continuous.continuousAt).prodMk
      (hsigma.comp hpackSmooth.continuous.continuousAt)).continuousWithinAt
  have hGZero : Set.EqOn G (fun _ ↦ (0 : ℝ × ℝ)) (U ∩ D) := by
    intro a ha
    have hdata := hUsub ha.1
    have hx : a.1.1 ≠ 0 := by
      simpa [D] using ha.2.1.1
    have hy : a.1.2 ≠ 0 := by
      simpa [D] using ha.2.1.2
    have hWgamma : W (pack a) gamma = a.1.1 ^ 2 := by
      change sixNodeSignedEndpointWeight base gamma beta pivot
        (chart (pack a)) gamma = a.1.1 ^ 2
      rw [sixNodeSignedEndpointWeight_gamma hbaseGamma hgb hgp]
      change (source (pack a)).1.1 ^ 2 = a.1.1 ^ 2
      rw [hdata.2.2.1]
    have hWbeta : W (pack a) beta = a.1.2 ^ 2 := by
      change sixNodeSignedEndpointWeight base gamma beta pivot
        (chart (pack a)) beta = a.1.2 ^ 2
      rw [sixNodeSignedEndpointWeight_beta hbaseBeta hgb hbp]
      change (source (pack a)).1.2 ^ 2 = a.1.2 ^ 2
      rw [hdata.2.2.1]
    have hWpositive : ∀ i, 0 < W (pack a) i := by
      intro i
      by_cases hig : i = gamma
      · subst i
        rw [hWgamma]
        exact sq_pos_of_ne_zero hx
      by_cases hib : i = beta
      · subst i
        rw [hWbeta]
        exact sq_pos_of_ne_zero hy
      exact hdata.2.2.2.1 i hig hib
    have hjets := hdata.2.2.2.2 (by rfl) hWpositive
    change ((fderiv ℝ deltaRho (pack a)) dRho,
      (fderiv ℝ deltaSigma (pack a)) dSigma) = (0, 0)
    exact Prod.ext hjets.1 hjets.2
  have hGZeroU : Set.EqOn G (fun _ ↦ (0 : ℝ × ℝ)) U :=
    hGZero.of_subset_closure hGContinuous continuousOn_const
      inter_subset_left (hD.open_subset_closure_inter hUopen)
  have hGZeroEventually : ∀ᶠ a in nhds a₀, G a = 0 := by
    filter_upwards [hUopen.mem_nhds ha₀U] with a ha
    exact hGZeroU ha
  let project : SixNodeSignedEndpointParameterizedTarget →
      ((ℝ × ℝ) × ℝ) := fun t ↦ (t.1, t.2.1)
  have hprojectSmooth : ContDiff ℝ ⊤ project := by
    dsimp [project]
    fun_prop
  have hproject₀ : project target₀ = a₀ := by rfl
  have hprojectT : Tendsto project (nhds target₀) (nhds a₀) := by
    rw [← hproject₀]
    exact hprojectSmooth.continuous.continuousAt.tendsto
  have hfinal := hprojectT.eventually hGZeroEventually
  filter_upwards [hfinal] with t ht
  intro hnormal
  have hpackProject : pack (project t) = t := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    exact hnormal.symm
  change (fderiv ℝ deltaRho t) dRho = 0 ∧
    (fderiv ℝ deltaSigma t) dSigma = 0
  have ht' :
      ((fderiv ℝ deltaRho (pack (project t))) dRho,
        (fderiv ℝ deltaSigma (pack (project t))) dSigma) = (0, 0) := by
    simpa [G] using ht
  rw [hpackProject] at ht'
  exact ⟨congrArg Prod.fst ht', congrArg Prod.snd ht'⟩

end

end ProofProject

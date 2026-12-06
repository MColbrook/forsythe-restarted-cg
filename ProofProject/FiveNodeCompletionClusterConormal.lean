module

public import ProofProject.FiveNodePositiveRecoveredFixedPair
public import ProofProject.FiveNodeCompletionBoundaryReduction
public import ProofProject.FiveNodeEndpointConormalLower

@[expose] public section


/-!
# Endpoint continuation of the five-node completion conormal

The strict interior Uvarov coefficient is continued to every (possibly
boundary) completion omega weight through positive weights on the same
exact recovered fixed sheet.  The quantitative endpoint bounds prevent the
coefficient from collapsing to zero in that limit.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lightweight local copy of the completion-nodal reindexing identity; it
avoids importing the former monolithic completion affine-data module. -/
theorem lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) :
    Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ
        (orderedCompletionSpectrum hlam data hcard) := by
  let e : Fin 5 ≃ {i // i ∈ data.completion} :=
    orderedSpectralIndexEquiv lam hlam data.completion hcard
  calc
    Lagrange.nodal data.completion lam =
        ∏ i : {i // i ∈ data.completion},
          (X - C (lam i)) := by
            unfold Lagrange.nodal
            symm
            exact Finset.prod_attach data.completion
              (fun i ↦ X - C (lam i))
    _ = ∏ j : Fin 5, (X - C (lam (e j))) := by
          exact (Equiv.prod_comp e
            (fun i : {i // i ∈ data.completion} ↦ X - C (lam i))).symm
    _ = Lagrange.nodal Finset.univ
        (orderedCompletionSpectrum hlam data hcard) := by
          simp [Lagrange.nodal, orderedCompletionSpectrum, e]

/-- A positive completion omega point determines the strict second-kind
branch of the common limiting cubic pair.  This is a split, lightweight
version of the fixed-pair part of the former monolithic affine package. -/
theorem fiveNodeCompletion_positiveOmega_fixedPairOrder
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal Finset.univ
          (orderedCompletionSpectrum hlam data hcard) * (X - C alpha))
    {w : Fin 5 → ℝ}
    (hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard))
    (hwpos : ∀ i, 0 < w i) :
    let mu := orderedCompletionSpectrum hlam data hcard
    let P := threeStepLimitPolynomial data.cEven
    let Q := threeStepLimitPolynomial data.cOdd
    ∃ theta : ℝ,
      theta = fiveNodeCompletionRecoveryPivot hlam data hcard w ∧
      FiveNodeSecondKindOrder mu theta alpha ∧
      (∀ i, w i = fiveNodeNodalWeight mu i *
        (mu i - theta) * Q.eval (mu i)) := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  let H := data.energy
  let raw := threeStepUnnormalizedNextWeight mu w
  let wQ := threeStepNormalizedPartnerWeight mu w H
  let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  obtain ⟨_hw, hdet, hPcanonical, henergy, hdetRaw,
      hQcanonical, hprod⟩ :=
    fiveNodeCompletion_cluster_fixedPairRegularData
      hlam hblock hnonzero data hcard hwCluster
  have hfactor' : P * Q - C H =
      Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa [P, Q, H, threeStepCompletionPolynomial] using hfactor
  have hPne (i : Fin 5) : P.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hprod i
    rw [hz, zero_mul] at hi
    exact data.energy_pos.ne' hi.symm
  have hQne (i : Fin 5) : Q.eval (mu i) ≠ 0 := by
    intro hz
    have hi := hprod i
    rw [hz, mul_zero] at hi
    exact data.energy_pos.ne' hi.symm
  have hrawRecovery : ∀ i,
      w i * P.eval (mu i) =
        H * fiveNodeNodalWeight mu i * (mu i - theta) := by
    intro i
    have hi := orderedCompletionRetraction_mapClusterPt_recovery
      hlam hblock data hcard hwCluster i
    simpa [P, H, theta, mu, threeStepLimitPolynomial_eval] using hi
  have hrecTheta : ∀ i,
      w i = fiveNodeNodalWeight mu i *
        (mu i - theta) * Q.eval (mu i) :=
    fiveNode_fixedPair_recovery_of_raw data.energy_pos
      hrawRecovery hprod
  have horth : ∀ j : Fin 3,
      ∑ i, w i * generalMonicEval 3
        (generalMonicCoefficients 3 mu w) (mu i) *
          mu i ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 mu w hdet
  have hrecPivot : ∀ i,
      w i = fiveNodeNodalWeight mu i *
        (mu i - fiveNodePivot mu w) * Q.eval (mu i) := by
    apply fiveNode_canonical_fixedPair_recovery hmu hwpos horth
    · simpa [threeStepWeightEnergy, cubicMonicEnergy,
        generalMonicEnergy, H] using data.energy_pos.trans_eq henergy.symm
    · intro i
      have hi :
          (threeStepWeightPolynomial mu w).eval (mu i) * Q.eval (mu i) =
            threeStepWeightEnergy mu w := by
        rw [hPcanonical, henergy]
        exact hprod i
      simpa [Q, threeStepLimitPolynomial_eval, threeStepLimitEval,
        threeStepWeightPolynomial_eval, threeStepWeightEval,
        threeStepWeightEnergy, cubicMonicEnergy, generalMonicEnergy] using hi
  have hthetaPivot : theta = fiveNodePivot mu w := by
    have heq := (hrecTheta 0).symm.trans (hrecPivot 0)
    have hc : fiveNodeNodalWeight mu 0 * Q.eval (mu 0) ≠ 0 :=
      mul_ne_zero (fiveNode_nodalWeight_ne_zero hmu 0) (hQne 0)
    have hgap : mu 0 - theta = mu 0 - fiveNodePivot mu w := by
      apply mul_left_cancel₀ hc
      simpa only [mul_assoc, mul_left_comm, mul_comm] using heq
    linarith
  have hwQpos (i : Fin 5) : 0 < wQ i := by
    dsimp [wQ, threeStepNormalizedPartnerWeight]
    change 0 < raw i / H
    apply div_pos _ data.energy_pos
    dsimp [raw, threeStepUnnormalizedNextWeight]
    rw [hPcanonical]
    exact mul_pos (hwpos i) (sq_pos_of_ne_zero (hPne i))
  have hupdate (i : Fin 5) :
      wQ i = w i * P.eval (mu i) ^ 2 / H := by
    dsimp [wQ, threeStepNormalizedPartnerWeight]
    change raw i / H = _
    dsimp [raw, threeStepUnnormalizedNextWeight]
    rw [hPcanonical]
  have hgeom :=
    positiveFixedPair_commonSecondKindInterlacing_of_canonicalRecovery_update
      hmu hord
      (threeStepLimitPolynomial_isMonicOfDegree data.cEven)
      (threeStepLimitPolynomial_isMonicOfDegree data.cOdd)
      data.energy_pos hwpos hwQpos hfactor'
      hrecPivot hupdate
  refine ⟨theta, rfl, ?_, hrecTheta⟩
  rw [hthetaPivot]
  exact hgeom.toSecondKindOrder

/-! ## A generic strict-limit lemma for the joint partial derivative -/

/-- A uniform positive lower bound for external partials along regular
zero-mass points survives at a regular limit point. -/
theorem fiveNode_jointExternalSlope_pos_of_tendsto_uniform_lower
    (lam : Fin 5 → ℝ) (eta : ι → ℝ) (C0 : ℝ) (k : ι)
    {w : Fin 5 → ℝ} {u : ℕ → Fin 5 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hw : FiveNodeExternalReturnedJointRegular lam eta C0 (w, 0))
    (hu : ∀ n,
      FiveNodeExternalReturnedJointRegular lam eta C0 (u n, 0))
    (htendsto : Tendsto u atTop (nhds w))
    (hlower : ∀ n, c ≤
      (fderiv ℝ
        (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
          (u n, 0)) (fiveNodeExternalJointDirection k)) :
    0 < (fderiv ℝ
      (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
        (w, 0)) (fiveNodeExternalJointDirection k) := by
  let U : Set (FiveNodeExternalReturnPoint ι) :=
    {p | FiveNodeExternalReturnedJointRegular lam eta C0 p}
  let F : FiveNodeExternalReturnPoint ι → ℝ := fun p ↦
    (fderiv ℝ
      (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0) p)
        (fiveNodeExternalJointDirection k)
  have hcont : ContinuousOn F U := by
    apply continuousOn_fiveNodeExternalReturnedRescaledRegularNormalJoint_fderiv_apply
    intro p hp
    exact hp
  have hpair : Tendsto (fun n ↦ (u n, (0 : ι → ℝ))) atTop
      (nhds (w, (0 : ι → ℝ))) := by
    rw [nhds_prod_eq]
    exact htendsto.prodMk tendsto_const_nhds
  have hwithin : Tendsto (fun n ↦ (u n, (0 : ι → ℝ))) atTop
      (nhdsWithin (w, (0 : ι → ℝ)) U) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hpair, Filter.Eventually.of_forall fun n ↦ hu n⟩
  have hF : Tendsto (fun n ↦ F (u n, 0)) atTop
      (nhds (F (w, 0))) := (hcont (w, 0) hw).tendsto.comp hwithin
  have hcLimit : c ≤ F (w, 0) := by
    apply ge_of_tendsto hF
    exact Filter.Eventually.of_forall hlower
  exact lt_of_lt_of_le hc hcLimit

/-- Uniform negative upper bounds have the symmetric strict-limit form. -/
theorem fiveNode_jointExternalSlope_neg_of_tendsto_uniform_upper
    (lam : Fin 5 → ℝ) (eta : ι → ℝ) (C0 : ℝ) (k : ι)
    {w : Fin 5 → ℝ} {u : ℕ → Fin 5 → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hw : FiveNodeExternalReturnedJointRegular lam eta C0 (w, 0))
    (hu : ∀ n,
      FiveNodeExternalReturnedJointRegular lam eta C0 (u n, 0))
    (htendsto : Tendsto u atTop (nhds w))
    (hupper : ∀ n,
      (fderiv ℝ
        (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
          (u n, 0)) (fiveNodeExternalJointDirection k) ≤ -c) :
    (fderiv ℝ
      (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
        (w, 0)) (fiveNodeExternalJointDirection k) < 0 := by
  let U : Set (FiveNodeExternalReturnPoint ι) :=
    {p | FiveNodeExternalReturnedJointRegular lam eta C0 p}
  let F : FiveNodeExternalReturnPoint ι → ℝ := fun p ↦
    (fderiv ℝ
      (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0) p)
        (fiveNodeExternalJointDirection k)
  have hcont : ContinuousOn F U := by
    apply continuousOn_fiveNodeExternalReturnedRescaledRegularNormalJoint_fderiv_apply
    intro p hp
    exact hp
  have hpair : Tendsto (fun n ↦ (u n, (0 : ι → ℝ))) atTop
      (nhds (w, (0 : ι → ℝ))) := by
    rw [nhds_prod_eq]
    exact htendsto.prodMk tendsto_const_nhds
  have hwithin : Tendsto (fun n ↦ (u n, (0 : ι → ℝ))) atTop
      (nhdsWithin (w, (0 : ι → ℝ)) U) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hpair, Filter.Eventually.of_forall fun n ↦ hu n⟩
  have hF : Tendsto (fun n ↦ F (u n, 0)) atTop
      (nhds (F (w, 0))) := (hcont (w, 0) hw).tendsto.comp hwithin
  have hcLimit : F (w, 0) ≤ -c := by
    apply le_of_tendsto' hF
    exact hupper
  dsimp only [F] at hcLimit ⊢
  linarith

/-! ## Positive approximation on an exact recovered fixed sheet -/

/-- A nonnegative unit weight on a fixed recovered sheet can be approached
through strictly positive unit weights on the same sheet, provided that the
sheet contains one positive unit weight.  The recovery pivot is interpolated
by exactly the same scalar. -/
theorem fiveNode_recoveredFixedPair_exists_positive_approximation
    {lam w w₀ : Fin 5 → ℝ} {Q : ℝ[X]} {theta theta₀ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1)
    (hw₀ : ∀ i, 0 < w₀ i) (hmass₀ : ∑ i, w₀ i = 1)
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hrec₀ : ∀ i, w₀ i = fiveNodeNodalWeight lam i *
      (lam i - theta₀) * Q.eval (lam i)) :
    ∃ u : ℕ → Fin 5 → ℝ, ∃ pivot : ℕ → ℝ,
      Tendsto u atTop (nhds w) ∧
      Tendsto pivot atTop (nhds theta) ∧
      (∀ n i, 0 < u n i) ∧
      (∀ n, ∑ i, u n i = 1) ∧
      (∀ n i, u n i = fiveNodeNodalWeight lam i *
        (lam i - pivot n) * Q.eval (lam i)) := by
  let t : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let u : ℕ → Fin 5 → ℝ := fun n i ↦
    (1 - t n) * w i + t n * w₀ i
  let pivot : ℕ → ℝ := fun n ↦
    (1 - t n) * theta + t n * theta₀
  have ht : Tendsto t atTop (nhds 0) := by
    simpa only [t, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htpos (n : ℕ) : 0 < t n := by
    dsimp [t]
    positivity
  have htle (n : ℕ) : t n ≤ 1 := by
    dsimp [t]
    rw [inv_le_one₀ (by positivity : (0 : ℝ) < n + 1)]
    norm_num
  have huTendsto : Tendsto u atTop (nhds w) := by
    apply tendsto_pi_nhds.2
    intro i
    have honeSub : Tendsto (fun n ↦ 1 - t n) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub ht
    simpa only [u, one_mul, zero_mul, add_zero] using
      (honeSub.mul tendsto_const_nhds).add (ht.mul tendsto_const_nhds)
  have hpivotTendsto : Tendsto pivot atTop (nhds theta) := by
    have honeSub : Tendsto (fun n ↦ 1 - t n) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub ht
    simpa only [pivot, one_mul, zero_mul, add_zero] using
      (honeSub.mul tendsto_const_nhds).add (ht.mul tendsto_const_nhds)
  refine ⟨u, pivot, huTendsto, hpivotTendsto, ?_, ?_, ?_⟩
  · intro n i
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (htle n)) (hw i))
      (mul_pos (htpos n) (hw₀ i))
  · intro n
    dsimp [u]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hmass, hmass₀]
    ring
  · intro n i
    dsimp [u, pivot]
    rw [hrec i, hrec₀ i]
    ring

/-! ## Checked conormal bounds on a positive recovered sheet -/

/-- The exact affine-kernel quotient identifies the actual Uvarov conormal
at a positive recovered fixed-pair point.  Positivity supplies both moment
determinants and excludes collisions with the recovery pivot. -/
theorem fiveNode_positive_recoveredFixedPair_conormal_eq_of_kernelQuotient
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {eta : ι → ℝ} (k : ι) {C0 theta : ℝ}
    (hw : ∀ i, 0 < w i) (hC0 : 0 < C0)
    (henergy : threeStepWeightEnergy lam w = C0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hrecovery : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i))
    (hneutral :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0)
    {response : ℝ[X]}
    (hkernelResponse :
      C (4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        ((((X - C theta) *
          ((threeStepWeightPolynomial lam w) *
              threeStepNormalizedPartnerReproducingKernel
                lam w C0 (eta k) -
            (threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)) *
              threeStepReproducingKernelPolynomial lam w (eta k))) /ₘ
          Lagrange.nodal Finset.univ lam)) = response) :
    fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k =
      fiveNodeMomentCurvature lam w theta *
          (Lagrange.nodal Finset.univ lam).eval theta / C0 *
        response.eval theta := by
  have hgap : ∀ i, theta ≠ lam i :=
    fiveNode_positive_recovery_parameter_ne_nodes hw hrecovery
  have hdetP := finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hPeval (i : Fin 5) :
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [hz, zero_mul] at hi
    exact hC0.ne' hi.symm
  have hrawPos (i : Fin 5) :
      0 < threeStepUnnormalizedNextWeight lam w i := by
    dsimp [threeStepUnnormalizedNextWeight]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (hPeval i))
  have hdetQ := finiteMomentGram_three_det_ne_zero_of_positive_five
    hlam hrawPos
  exact
    fiveNodeActualExternalReturnedNormalCoefficient_eq_response_of_kernelQuotient
      (lam := lam) (w := w) (eta := eta) (C0 := C0) (theta := theta)
      k hlam hC0.ne' hdetP hdetQ henergy hgap hproduct hrecovery
      hneutral hkernelResponse

/-- On the lower branch, the checked affine kernel quotient gives both the
strict side sign and the endpoint-uniform absolute lower bound for the actual
external returned-normal coefficient. -/
theorem fiveNode_positive_recoveredFixedPair_lower_conormal_bounds
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hord : FiveNodeStrictOrder lam)
    {eta : ι → ℝ} (k : ι)
    {theta alpha C0 s₀ M : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0) (htheta : theta ∈ Ioo (lam 1) (lam 2))
    (hthetaAlpha : theta < alpha)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hh : eta k ≠ theta)
    (hs₀ : 0 < s₀) (hM : 0 < M)
    (hratio : ∀ i, s₀ ≤ |w i / (lam i - theta)|)
    (hharmless : |eta k - theta| * |Q.eval theta| ≤ M) :
    (eta k < theta →
        0 < fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k) ∧
      (theta < eta k →
        fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k < 0) ∧
      4 *
          (s₀ * ((lam 1 - lam 0) * (lam 3 - lam 2) *
            (lam 4 - lam 2)) * ((lam 2 - lam 1) / 2)) / M ≤
        |fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k| := by
  obtain ⟨hPcanonical, henergy, hQcanonical, hproduct, hwQ,
      hsecondP, hsecondQ⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  have hfactorActual :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha) := by
    rw [hPcanonical, hQcanonical]
    exact hfactor
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hPchart, hQchart, hRPchart, hHPchart, hCDP, hCDQ, hDmonic⟩ :=
    fiveNodePositiveAffineFixedPair_exists_jacobiKernelData
      hlam hw hmass hC0 henergy hthetaAlpha hfactorActual
      (by
        rw [hPcanonical]
        simpa [fiveNodeAffineSecondKind] using hsecondP)
      (by
        rw [hQcanonical]
        simpa [fiveNodeAffineSecondKind] using hsecondQ)
  have hHPne : fiveNodeAffinePrecedingNorm theta alpha b c ≠ 0 := by
    dsimp [fiveNodeAffinePrecedingNorm, fiveNodeNormalizedPrecedingNorm]
    exact mul_ne_zero
      (pow_ne_zero 4 (sub_ne_zero.mpr (ne_of_gt hthetaAlpha)))
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQne : fiveNodeAffinePrecedingNorm theta alpha B f ≠ 0 := by
    dsimp [fiveNodeAffinePrecedingNorm, fiveNodeNormalizedPrecedingNorm]
    exact mul_ne_zero
      (pow_ne_zero 4 (sub_ne_zero.mpr (ne_of_gt hthetaAlpha)))
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  have hkQdeg :
      (threeStepNormalizedPartnerReproducingKernel lam w C0 (eta k)).natDegree ≤ 2 := by
    dsimp [threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two
        lam (threeStepUnnormalizedNextWeight lam w) (eta k))
  have hkernel := fiveNode_affineExternalResponse_eq_kernelQuotient
    (rho := theta) (sigma := alpha) (theta := theta) (alpha := alpha)
    (h := eta k) (C0 := C0) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f)
    hDmonic hHPne hHQne
    (threeStepReproducingKernelPolynomial_natDegree_le_two lam w (eta k))
    hkQdeg (by rfl)
    (by simpa [hPchart, hQchart] using hfactorActual)
    (by simpa only [hPchart] using hCDP)
    (by simpa only [hQchart] using hCDQ)
  have hneutralActual :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0 := by
    rw [hPcanonical, hQcanonical]
    exact hneutral
  have hrecActual : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) := by
    intro i
    rw [hQcanonical]
    exact hrec i
  have hconormal :=
    fiveNode_positive_recoveredFixedPair_conormal_eq_of_kernelQuotient
      (lam := lam) (w := w) (eta := eta) (C0 := C0) (theta := theta)
      hlam k hw hC0 henergy
      (by
        intro i
        rw [hPcanonical, hQcanonical]
        exact hproduct i)
      hrecActual hneutralActual
      (by simpa only [hPchart, hQchart] using hkernel)
  have hcurvature : 0 < fiveNodeMomentCurvature lam w theta := by
    dsimp [fiveNodeMomentCurvature]
    have hterm : 0 < w 0 / (lam 0 - theta) ^ 2 :=
      div_pos (hw 0) (sq_pos_of_ne_zero
        (sub_ne_zero.mpr
          (fiveNode_positive_recovery_parameter_ne_nodes hw hrec 0).symm))
    exact hterm.trans_le
      (Finset.single_le_sum
        (fun i _ ↦ show 0 ≤ w i / (lam i - theta) ^ 2 from
          div_nonneg (hw i).le (sq_nonneg _))
        (Finset.mem_univ 0))
  have hDtheta := fiveNode_nodal_eval_neg_on_lowerPivot hord htheta
  have hneutralChart :
      (fiveNodeAffinePhaseCubic theta alpha a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic theta alpha A B f).eval (eta k) = -C0 := by
    rw [← hPchart, ← hQchart]
    exact hneutralActual
  have hsign := fiveNodeActualExternalReturnedNormalCoefficient_lower_sign
    hthetaAlpha hb hc hc1 hB hf hf1 hC0 hcurvature hDtheta
    hh hneutralChart hconormal
  have hQfixed : Q = fiveNodeAffinePhaseCubic theta alpha A B f := by
    exact hQcanonical.symm.trans hQchart
  have habs :=
    fiveNodeActualExternalReturnedNormalCoefficient_lower_abs_lower_bound
      (lam := lam) (w := w) (eta := eta) (C0 := C0) k
      hord (fun i ↦ (hw i).le) hthetaAlpha hb hc hc1 hB hf hf1
      hC0 hs₀ hM ⟨htheta.1.le, htheta.2.le⟩ hratio hh hneutralChart
      (by rw [← hQfixed]; exact hharmless) hconormal
  exact ⟨hsign.2, hsign.1, habs⟩

/-- Upper-branch counterpart of
`fiveNode_positive_recoveredFixedPair_lower_conormal_bounds`. -/
theorem fiveNode_positive_recoveredFixedPair_upper_conormal_bounds
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hord : FiveNodeStrictOrder lam)
    {eta : ι → ℝ} (k : ι)
    {theta alpha C0 s₀ M : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i) (hmass : ∑ i, w i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0) (htheta : theta ∈ Ioo (lam 2) (lam 3))
    (halphaTheta : alpha < theta)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hh : eta k ≠ theta)
    (hs₀ : 0 < s₀) (hM : 0 < M)
    (hratio : ∀ i, s₀ ≤ |w i / (lam i - theta)|)
    (hharmless : |eta k - theta| * |Q.eval theta| ≤ M) :
    (eta k < theta →
        0 < fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k) ∧
      (theta < eta k →
        fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k < 0) ∧
      4 *
          (s₀ * ((lam 2 - lam 0) * (lam 2 - lam 1) *
            (lam 4 - lam 3)) * ((lam 3 - lam 2) / 2)) / M ≤
        |fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k| := by
  obtain ⟨hPcanonical, henergy, hQcanonical, hproduct, hwQ,
      hsecondP, hsecondQ⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  have hfactorActual :
      threeStepWeightPolynomial lam w *
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) - C C0 =
        Lagrange.nodal Finset.univ lam * (X - C alpha) := by
    rw [hPcanonical, hQcanonical]
    exact hfactor
  obtain ⟨a, b, c, A, B, f, hb, hc, hc1, hB, hf, hf1,
      hPchart, hQchart, hRPchart, hHPchart, hCDP, hCDQ, hDmonic⟩ :=
    fiveNodePositiveAffineFixedPair_exists_jacobiKernelData
      hlam hw hmass hC0 henergy halphaTheta hfactorActual
      (by
        rw [hPcanonical]
        simpa [fiveNodeAffineSecondKind, mul_comm] using hsecondP)
      (by
        rw [hQcanonical]
        simpa [fiveNodeAffineSecondKind, mul_comm] using hsecondQ)
  have hHPne : fiveNodeAffinePrecedingNorm alpha theta b c ≠ 0 := by
    dsimp [fiveNodeAffinePrecedingNorm, fiveNodeNormalizedPrecedingNorm]
    exact mul_ne_zero
      (pow_ne_zero 4 (sub_ne_zero.mpr (ne_of_gt halphaTheta)))
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQne : fiveNodeAffinePrecedingNorm alpha theta B f ≠ 0 := by
    dsimp [fiveNodeAffinePrecedingNorm, fiveNodeNormalizedPrecedingNorm]
    exact mul_ne_zero
      (pow_ne_zero 4 (sub_ne_zero.mpr (ne_of_gt halphaTheta)))
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  have hkQdeg :
      (threeStepNormalizedPartnerReproducingKernel lam w C0 (eta k)).natDegree ≤ 2 := by
    dsimp [threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two
        lam (threeStepUnnormalizedNextWeight lam w) (eta k))
  have hkernel := fiveNode_affineExternalResponse_eq_kernelQuotient
    (rho := alpha) (sigma := theta) (theta := theta) (alpha := alpha)
    (h := eta k) (C0 := C0) (a := a) (b := b) (c := c)
    (A := A) (B := B) (f := f)
    hDmonic hHPne hHQne
    (threeStepReproducingKernelPolynomial_natDegree_le_two lam w (eta k))
    hkQdeg (by ring)
    (by simpa [hPchart, hQchart] using hfactorActual)
    (by simpa only [hPchart] using hCDP)
    (by simpa only [hQchart] using hCDQ)
  have hneutralActual :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0 := by
    rw [hPcanonical, hQcanonical]
    exact hneutral
  have hrecActual : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) := by
    intro i
    rw [hQcanonical]
    exact hrec i
  have hconormal :=
    fiveNode_positive_recoveredFixedPair_conormal_eq_of_kernelQuotient
      (lam := lam) (w := w) (eta := eta) (C0 := C0) (theta := theta)
      hlam k hw hC0 henergy
      (by
        intro i
        rw [hPcanonical, hQcanonical]
        exact hproduct i)
      hrecActual hneutralActual
      (by simpa only [hPchart, hQchart] using hkernel)
  have hcurvature : 0 < fiveNodeMomentCurvature lam w theta := by
    dsimp [fiveNodeMomentCurvature]
    have hterm : 0 < w 0 / (lam 0 - theta) ^ 2 :=
      div_pos (hw 0) (sq_pos_of_ne_zero
        (sub_ne_zero.mpr
          (fiveNode_positive_recovery_parameter_ne_nodes hw hrec 0).symm))
    exact hterm.trans_le
      (Finset.single_le_sum
        (fun i _ ↦ show 0 ≤ w i / (lam i - theta) ^ 2 from
          div_nonneg (hw i).le (sq_nonneg _))
        (Finset.mem_univ 0))
  have hDtheta := fiveNode_nodal_eval_pos_on_upperPivot hord htheta
  have hneutralChart :
      (fiveNodeAffinePhaseCubic alpha theta a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic alpha theta A B f).eval (eta k) = -C0 := by
    rw [← hPchart, ← hQchart]
    exact hneutralActual
  have hsign := fiveNodeActualExternalReturnedNormalCoefficient_upper_sign
    halphaTheta hb hc hc1 hB hf hf1 hC0 hcurvature hDtheta
    hh hneutralChart hconormal
  have hQfixed : Q = fiveNodeAffinePhaseCubic alpha theta A B f := by
    exact hQcanonical.symm.trans hQchart
  have habs :=
    fiveNodeActualExternalReturnedNormalCoefficient_upper_abs_lower_bound
      (lam := lam) (w := w) (eta := eta) (C0 := C0) k
      hord (fun i ↦ (hw i).le) halphaTheta hb hc hc1 hB hf hf1
      hC0 hs₀ hM ⟨htheta.1.le, htheta.2.le⟩ hratio hh hneutralChart
      (by rw [← hQfixed]; exact hharmless) hconormal
  exact ⟨hsign.2, hsign.1, habs⟩

/-! ## Uniform constants and branch closure -/

/-- A fixed nonvanishing recovered coefficient has a positive common
absolute lower bound on the five retained nodes. -/
theorem exists_pos_le_abs_fiveNodeNodalWeight_mul_eval
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam) {Q : ℝ[X]}
    (hQ : ∀ i, Q.eval (lam i) ≠ 0) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ i,
      s₀ ≤ |fiveNodeNodalWeight lam i * Q.eval (lam i)| := by
  let L : Fin 5 → ℝ := fun i ↦
    |fiveNodeNodalWeight lam i * Q.eval (lam i)|
  let values : Finset ℝ := Finset.univ.image L
  have hvalues : values.Nonempty :=
    ⟨L 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let s₀ : ℝ := values.min' hvalues
  have hs₀pos : 0 < s₀ := by
    have hs₀mem : s₀ ∈ values := Finset.min'_mem values hvalues
    rw [Finset.mem_image] at hs₀mem
    obtain ⟨i, -, hi⟩ := hs₀mem
    rw [← hi]
    exact abs_pos.mpr (mul_ne_zero
      (fiveNode_nodalWeight_ne_zero hlam i) (hQ i))
  refine ⟨s₀, hs₀pos, ?_⟩
  intro i
  exact Finset.min'_le values (L i)
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- The harmless response denominator has one positive upper bound on a
closed pivot interval. -/
theorem exists_pos_harmless_bound_on_Icc
    (Q : ℝ[X]) (h ell r : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ theta ∈ Icc ell r,
      |h - theta| * |Q.eval theta| ≤ M := by
  let F : ℝ → ℝ := fun theta ↦ |h - theta| * |Q.eval theta|
  have hcont : ContinuousOn F (Icc ell r) := by
    fun_prop
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max 1 M₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro theta htheta
  exact (hM₀ (mem_image_of_mem F htheta)).trans (le_max_right _ _)

/-- Nonnegative recovery weights on a fixed lower branch cannot leave the
closed lower pivot gap if that sheet contains one positive lower-branch
weight. -/
theorem fiveNode_recoveredPivot_mem_lower_Icc_of_positive_reference
    {lam w w₀ : Fin 5 → ℝ} {Q : ℝ[X]} {theta theta₀ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw₀ : ∀ i, 0 < w₀ i)
    (htheta₀ : theta₀ ∈ Ioo (lam 1) (lam 2))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hrec₀ : ∀ i, w₀ i = fiveNodeNodalWeight lam i *
      (lam i - theta₀) * Q.eval (lam i)) :
    theta ∈ Icc (lam 1) (lam 2) := by
  let A : Fin 5 → ℝ := fun i ↦
    fiveNodeNodalWeight lam i * Q.eval (lam i)
  have hrecA (i : Fin 5) : w i = A i * (lam i - theta) := by
    rw [hrec i]
    dsimp [A]
    ring
  have hrecA₀ (i : Fin 5) : w₀ i = A i * (lam i - theta₀) := by
    rw [hrec₀ i]
    dsimp [A]
    ring
  have hA1 : A 1 < 0 := by
    by_contra hnot
    have hnonneg : 0 ≤ A 1 := le_of_not_gt hnot
    have hprod : A 1 * (lam 1 - theta₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg
        (sub_nonpos.mpr htheta₀.1.le)
    rw [← hrecA₀ 1] at hprod
    linarith [hw₀ 1]
  have hA2 : 0 < A 2 := by
    by_contra hnot
    have hnonpos : A 2 ≤ 0 := le_of_not_gt hnot
    have hprod : A 2 * (lam 2 - theta₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnonpos
        (sub_nonneg.mpr htheta₀.2.le)
    rw [← hrecA₀ 2] at hprod
    linarith [hw₀ 2]
  constructor
  · have hp : 0 ≤ A 1 * (lam 1 - theta) := by
      rw [← hrecA 1]
      exact hw 1
    nlinarith
  · have hp : 0 ≤ A 2 * (lam 2 - theta) := by
      rw [← hrecA 2]
      exact hw 2
    nlinarith

/-- Upper-gap reflection of the preceding branch-closure lemma. -/
theorem fiveNode_recoveredPivot_mem_upper_Icc_of_positive_reference
    {lam w w₀ : Fin 5 → ℝ} {Q : ℝ[X]} {theta theta₀ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw₀ : ∀ i, 0 < w₀ i)
    (htheta₀ : theta₀ ∈ Ioo (lam 2) (lam 3))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hrec₀ : ∀ i, w₀ i = fiveNodeNodalWeight lam i *
      (lam i - theta₀) * Q.eval (lam i)) :
    theta ∈ Icc (lam 2) (lam 3) := by
  let A : Fin 5 → ℝ := fun i ↦
    fiveNodeNodalWeight lam i * Q.eval (lam i)
  have hrecA (i : Fin 5) : w i = A i * (lam i - theta) := by
    rw [hrec i]
    dsimp [A]
    ring
  have hrecA₀ (i : Fin 5) : w₀ i = A i * (lam i - theta₀) := by
    rw [hrec₀ i]
    dsimp [A]
    ring
  have hA2 : A 2 < 0 := by
    by_contra hnot
    have hnonneg : 0 ≤ A 2 := le_of_not_gt hnot
    have hprod : A 2 * (lam 2 - theta₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg
        (sub_nonpos.mpr htheta₀.1.le)
    rw [← hrecA₀ 2] at hprod
    linarith [hw₀ 2]
  have hA3 : 0 < A 3 := by
    by_contra hnot
    have hnonpos : A 3 ≤ 0 := le_of_not_gt hnot
    have hprod : A 3 * (lam 3 - theta₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnonpos
        (sub_nonneg.mpr htheta₀.2.le)
    rw [← hrecA₀ 3] at hprod
    linarith [hw₀ 3]
  constructor
  · have hp : 0 ≤ A 2 * (lam 2 - theta) := by
      rw [← hrecA 2]
      exact hw 2
    nlinarith
  · have hp : 0 ≤ A 3 * (lam 3 - theta) := by
      rw [← hrecA 3]
      exact hw 3
    nlinarith

/-! ## Joint derivative identification on the exact fixed sheet -/

/-- A positive recovered fixed-pair point lies in the joint regular domain,
and every joint external partial there is the checked actual Uvarov
coefficient. -/
theorem fiveNode_positive_recoveredFixedPair_jointRegular_zero_and_slope_eq
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (eta : ι → ℝ) {theta alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 < w i)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hsum : ∑ i : Fin 5, fiveNodeNodalWeight lam i / P.eval (lam i) = 0) :
    FiveNodeExternalReturnedJointRegular lam eta C0 (w, 0) ∧
      ∀ k : ι,
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
            (w, 0)) (fiveNodeExternalJointDirection k) =
          fiveNodeActualExternalReturnedNormalCoefficient
            lam eta w C0 k := by
  obtain ⟨hPcanonical, henergy, hQcanonical, hproduct, hwQ,
      hsecondP, hsecondQ⟩ :=
    fiveNode_positive_recoveredFixedPair_data hlam hw hP hQ hC0
      hfactor hrec
  have hPne (i : Fin 5) : P.eval (lam i) ≠ 0 := by
    intro hz
    have hi := hproduct i
    rw [hz, zero_mul] at hi
    exact hC0.ne' hi.symm
  have hdetP := finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hrawPos (i : Fin 5) :
      0 < threeStepUnnormalizedNextWeight lam w i := by
    dsimp [threeStepUnnormalizedNextWeight]
    rw [hPcanonical]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (hPne i))
  have hdetRaw := finiteMomentGram_three_det_ne_zero_of_positive_five
    hlam hrawPos
  have hproductActual : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0 := by
    intro i
    rw [hPcanonical, hQcanonical]
    exact hproduct i
  have hv : fiveNodeExternalReturnedCoreRescaled
      lam eta w C0 0 = w :=
    fiveNodeExternalReturnedCoreRescaled_zero_of_product
      hC0.ne' hproductActual
  have hregular : FiveNodeExternalReturnedJointRegular
      lam eta C0 (w, 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [finiteMomentGram_fiveNodeExternalAmbientWeight_zero] using hdetP
    · simpa [finiteMomentGram_raw_fiveNodeExternalAmbientWeight_zero]
        using hdetRaw
    · simpa [hv] using hdetP
    · intro i
      simpa [hv, hPcanonical] using hPne i
  refine ⟨hregular, ?_⟩
  intro k
  apply fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_zero_apply_external
    eta C0 k hlam hw hC0.ne' hdetRaw
  · intro i
    rw [hPcanonical]
    exact hPne i
  · simpa [hPcanonical] using hsum
  · exact hproductActual
  · exact hregular

/-! ## Endpoint continuation on each fixed-pair branch -/

/-- The lower-branch joint conormal side law extends from a positive
reference point to every regular nonnegative point on the same exact
recovered sheet. -/
theorem fiveNode_recoveredFixedPair_lower_jointSlope_sign_at_boundary
    {lam w w₀ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hord : FiveNodeStrictOrder lam) (eta : ι → ℝ) (k : ι)
    {theta theta₀ alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1)
    (hw₀ : ∀ i, 0 < w₀ i) (hmass₀ : ∑ i, w₀ i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0)
    (htheta₀ : theta₀ ∈ Ioo (lam 1) (lam 2))
    (halpha : lam 2 < alpha)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hrec₀ : ∀ i, w₀ i = fiveNodeNodalWeight lam i *
      (lam i - theta₀) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hsum : ∑ i : Fin 5, fiveNodeNodalWeight lam i / P.eval (lam i) = 0)
    (hwRegular : FiveNodeExternalReturnedJointRegular
      lam eta C0 (w, 0)) :
    (eta k < lam 1 →
        0 < (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
            (w, 0)) (fiveNodeExternalJointDirection k)) ∧
      (lam 2 < eta k →
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
            (w, 0)) (fiveNodeExternalJointDirection k) < 0) := by
  obtain ⟨u, pivot, huTendsto, hpivotTendsto, hu, humass, hurec⟩ :=
    fiveNode_recoveredFixedPair_exists_positive_approximation
      hw hmass hw₀ hmass₀ hrec hrec₀
  have hQne (i : Fin 5) : Q.eval (lam i) ≠ 0 := by
    intro hz
    have hi := hw₀ i
    rw [hrec₀ i, hz, mul_zero] at hi
    exact lt_irrefl 0 hi
  obtain ⟨s₀, hs₀, hs₀le⟩ :=
    exists_pos_le_abs_fiveNodeNodalWeight_mul_eval hlam hQne
  obtain ⟨M, hM, hMbound⟩ :=
    exists_pos_harmless_bound_on_Icc Q (eta k) (lam 1) (lam 2)
  have hpivotIcc (n : ℕ) : pivot n ∈ Icc (lam 1) (lam 2) :=
    fiveNode_recoveredPivot_mem_lower_Icc_of_positive_reference
      (fun i ↦ (hu n i).le) hw₀ htheta₀ (hurec n) hrec₀
  have hpivotIoo (n : ℕ) : pivot n ∈ Ioo (lam 1) (lam 2) := by
    have hne := fiveNode_positive_recovery_parameter_ne_nodes
      (hu n) (hurec n)
    exact ⟨lt_of_le_of_ne (hpivotIcc n).1 (Ne.symm (hne 1)),
      lt_of_le_of_ne (hpivotIcc n).2 (hne 2)⟩
  have hratio (n : ℕ) (i : Fin 5) :
      s₀ ≤ |u n i / (lam i - pivot n)| := by
    have hne := fiveNode_positive_recovery_parameter_ne_nodes
      (hu n) (hurec n) i
    have hden : lam i - pivot n ≠ 0 :=
      sub_ne_zero.mpr hne.symm
    have heq : u n i / (lam i - pivot n) =
        fiveNodeNodalWeight lam i * Q.eval (lam i) := by
      apply (div_eq_iff hden).2
      rw [hurec n i]
      ring
    rw [heq]
    exact hs₀le i
  have hregSlope (n : ℕ) :=
    fiveNode_positive_recoveredFixedPair_jointRegular_zero_and_slope_eq
      hlam eta (theta := pivot n) (alpha := alpha) (C0 := C0)
      (P := P) (Q := Q) (hu n) hP hQ hC0 hfactor (hurec n) hsum
  let cLower : ℝ :=
    4 * (s₀ * ((lam 1 - lam 0) * (lam 3 - lam 2) *
      (lam 4 - lam 2)) * ((lam 2 - lam 1) / 2)) / M
  have hcLower : 0 < cLower := by
    rcases hord with ⟨h01, h12, h23, h34⟩
    have h24 : lam 2 < lam 4 := h23.trans h34
    dsimp [cLower]
    positivity
  constructor
  · intro hkLeft
    apply fiveNode_jointExternalSlope_pos_of_tendsto_uniform_lower
      lam eta C0 k hcLower hwRegular (fun n ↦ (hregSlope n).1)
      huTendsto
    intro n
    have hkPivot : eta k < pivot n := hkLeft.trans (hpivotIoo n).1
    have hb := fiveNode_positive_recoveredFixedPair_lower_conormal_bounds
      hlam hord k (w := u n) (theta := pivot n) (alpha := alpha)
      (C0 := C0) (P := P) (Q := Q) (s₀ := s₀) (M := M)
      (hu n) (humass n) hP hQ hC0 (hpivotIoo n)
      ((hpivotIoo n).2.trans halpha) hfactor (hurec n) hneutral
      (ne_of_lt hkPivot) hs₀ hM (hratio n)
      (hMbound (pivot n) (hpivotIcc n))
    have hpos := hb.1 hkPivot
    have habs := hb.2.2
    rw [abs_of_pos hpos] at habs
    rw [(hregSlope n).2 k]
    exact habs
  · intro hkRight
    apply fiveNode_jointExternalSlope_neg_of_tendsto_uniform_upper
      lam eta C0 k hcLower hwRegular (fun n ↦ (hregSlope n).1)
      huTendsto
    intro n
    have hpivotK : pivot n < eta k := (hpivotIoo n).2.trans hkRight
    have hb := fiveNode_positive_recoveredFixedPair_lower_conormal_bounds
      hlam hord k (w := u n) (theta := pivot n) (alpha := alpha)
      (C0 := C0) (P := P) (Q := Q) (s₀ := s₀) (M := M)
      (hu n) (humass n) hP hQ hC0 (hpivotIoo n)
      ((hpivotIoo n).2.trans halpha) hfactor (hurec n) hneutral
      (ne_of_gt hpivotK) hs₀ hM (hratio n)
      (hMbound (pivot n) (hpivotIcc n))
    have hneg := hb.2.1 hpivotK
    have habs := hb.2.2
    rw [abs_of_neg hneg] at habs
    rw [(hregSlope n).2 k]
    linarith

/-- Upper-branch reflection of the exact-sheet endpoint-continuation
theorem. -/
theorem fiveNode_recoveredFixedPair_upper_jointSlope_sign_at_boundary
    {lam w w₀ : Fin 5 → ℝ} (hlam : Function.Injective lam)
    (hord : FiveNodeStrictOrder lam) (eta : ι → ℝ) (k : ι)
    {theta theta₀ alpha C0 : ℝ} {P Q : ℝ[X]}
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1)
    (hw₀ : ∀ i, 0 < w₀ i) (hmass₀ : ∑ i, w₀ i = 1)
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hC0 : 0 < C0)
    (htheta₀ : theta₀ ∈ Ioo (lam 2) (lam 3))
    (halpha : alpha < lam 2)
    (hfactor : P * Q - C C0 =
      Lagrange.nodal Finset.univ lam * (X - C alpha))
    (hrec : ∀ i, w i = fiveNodeNodalWeight lam i *
      (lam i - theta) * Q.eval (lam i))
    (hrec₀ : ∀ i, w₀ i = fiveNodeNodalWeight lam i *
      (lam i - theta₀) * Q.eval (lam i))
    (hneutral : P.eval (eta k) * Q.eval (eta k) = -C0)
    (hsum : ∑ i : Fin 5, fiveNodeNodalWeight lam i / P.eval (lam i) = 0)
    (hwRegular : FiveNodeExternalReturnedJointRegular
      lam eta C0 (w, 0)) :
    (eta k < lam 2 →
        0 < (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
            (w, 0)) (fiveNodeExternalJointDirection k)) ∧
      (lam 3 < eta k →
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
            (w, 0)) (fiveNodeExternalJointDirection k) < 0) := by
  obtain ⟨u, pivot, huTendsto, hpivotTendsto, hu, humass, hurec⟩ :=
    fiveNode_recoveredFixedPair_exists_positive_approximation
      hw hmass hw₀ hmass₀ hrec hrec₀
  have hQne (i : Fin 5) : Q.eval (lam i) ≠ 0 := by
    intro hz
    have hi := hw₀ i
    rw [hrec₀ i, hz, mul_zero] at hi
    exact lt_irrefl 0 hi
  obtain ⟨s₀, hs₀, hs₀le⟩ :=
    exists_pos_le_abs_fiveNodeNodalWeight_mul_eval hlam hQne
  obtain ⟨M, hM, hMbound⟩ :=
    exists_pos_harmless_bound_on_Icc Q (eta k) (lam 2) (lam 3)
  have hpivotIcc (n : ℕ) : pivot n ∈ Icc (lam 2) (lam 3) :=
    fiveNode_recoveredPivot_mem_upper_Icc_of_positive_reference
      (fun i ↦ (hu n i).le) hw₀ htheta₀ (hurec n) hrec₀
  have hpivotIoo (n : ℕ) : pivot n ∈ Ioo (lam 2) (lam 3) := by
    have hne := fiveNode_positive_recovery_parameter_ne_nodes
      (hu n) (hurec n)
    exact ⟨lt_of_le_of_ne (hpivotIcc n).1 (Ne.symm (hne 2)),
      lt_of_le_of_ne (hpivotIcc n).2 (hne 3)⟩
  have hratio (n : ℕ) (i : Fin 5) :
      s₀ ≤ |u n i / (lam i - pivot n)| := by
    have hne := fiveNode_positive_recovery_parameter_ne_nodes
      (hu n) (hurec n) i
    have hden : lam i - pivot n ≠ 0 :=
      sub_ne_zero.mpr hne.symm
    have heq : u n i / (lam i - pivot n) =
        fiveNodeNodalWeight lam i * Q.eval (lam i) := by
      apply (div_eq_iff hden).2
      rw [hurec n i]
      ring
    rw [heq]
    exact hs₀le i
  have hregSlope (n : ℕ) :=
    fiveNode_positive_recoveredFixedPair_jointRegular_zero_and_slope_eq
      hlam eta (theta := pivot n) (alpha := alpha) (C0 := C0)
      (P := P) (Q := Q) (hu n) hP hQ hC0 hfactor (hurec n) hsum
  let cUpper : ℝ :=
    4 * (s₀ * ((lam 2 - lam 0) * (lam 2 - lam 1) *
      (lam 4 - lam 3)) * ((lam 3 - lam 2) / 2)) / M
  have hcUpper : 0 < cUpper := by
    rcases hord with ⟨h01, h12, h23, h34⟩
    have h02 : lam 0 < lam 2 := h01.trans h12
    dsimp [cUpper]
    positivity
  constructor
  · intro hkLeft
    apply fiveNode_jointExternalSlope_pos_of_tendsto_uniform_lower
      lam eta C0 k hcUpper hwRegular (fun n ↦ (hregSlope n).1)
      huTendsto
    intro n
    have hkPivot : eta k < pivot n := hkLeft.trans (hpivotIoo n).1
    have hb := fiveNode_positive_recoveredFixedPair_upper_conormal_bounds
      hlam hord k (w := u n) (theta := pivot n) (alpha := alpha)
      (C0 := C0) (P := P) (Q := Q) (s₀ := s₀) (M := M)
      (hu n) (humass n) hP hQ hC0 (hpivotIoo n)
      (halpha.trans (hpivotIoo n).1) hfactor (hurec n) hneutral
      (ne_of_lt hkPivot) hs₀ hM (hratio n)
      (hMbound (pivot n) (hpivotIcc n))
    have hpos := hb.1 hkPivot
    have habs := hb.2.2
    rw [abs_of_pos hpos] at habs
    rw [(hregSlope n).2 k]
    exact habs
  · intro hkRight
    apply fiveNode_jointExternalSlope_neg_of_tendsto_uniform_upper
      lam eta C0 k hcUpper hwRegular (fun n ↦ (hregSlope n).1)
      huTendsto
    intro n
    have hpivotK : pivot n < eta k := (hpivotIoo n).2.trans hkRight
    have hb := fiveNode_positive_recoveredFixedPair_upper_conormal_bounds
      hlam hord k (w := u n) (theta := pivot n) (alpha := alpha)
      (C0 := C0) (P := P) (Q := Q) (s₀ := s₀) (M := M)
      (hu n) (humass n) hP hQ hC0 (hpivotIoo n)
      (halpha.trans (hpivotIoo n).1) hfactor (hurec n) hneutral
      (ne_of_gt hpivotK) hs₀ hM (hratio n)
      (hMbound (pivot n) (hpivotIcc n))
    have hneg := hb.2.1 hpivotK
    have habs := hb.2.2
    rw [abs_of_neg hneg] at habs
    rw [(hregSlope n).2 k]
    linarith

/-! ## Actual completion cluster conormal law -/

/-- A positive completion omega point selects one of the two strict pivot
gaps, and the endpoint-safe conormal side law then holds at every point of
the whole closed completion omega cluster set. -/
theorem fiveNodeCompletion_exists_clusterConormalSideLaw_of_positiveOmega
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    {w₀ : Fin 5 → ℝ}
    (hw₀Cluster : MapClusterPt w₀ atTop
      (orderedCompletionRetraction hlam data hcard))
    (hw₀pos : ∀ i, 0 < w₀ i) :
    let mu := orderedCompletionSpectrum hlam data hcard
    ∃ ell r : ℝ,
      ((ell = mu 1 ∧ r = mu 2 ∧ r < alpha) ∨
        (ell = mu 2 ∧ r = mu 3 ∧ alpha < ell)) ∧
      FiveNodeCompletionClusterConormalSideLaw
        hlam data hcard ell r := by
  let mu := orderedCompletionSpectrum hlam data hcard
  let P := threeStepLimitPolynomial data.cEven
  let Q := threeStepLimitPolynomial data.cOdd
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hstrict := orderedCompletionSpectrum_strictMono hlam data hcard
  have hord : FiveNodeStrictOrder mu :=
    ⟨hstrict (by decide), hstrict (by decide),
      hstrict (by decide), hstrict (by decide)⟩
  have hnodal : Lagrange.nodal data.completion lam =
      Lagrange.nodal Finset.univ mu := by
    simpa [mu] using
      lagrange_nodal_orderedCompletionSpectrum_for_clusterConormal
        hlam data hcard
  have hfactorOrdered : P * Q - C data.energy =
      Lagrange.nodal Finset.univ mu * (X - C alpha) := by
    simpa [P, Q, threeStepCompletionPolynomial, hnodal] using hfactor
  have hP : P.IsMonicOfDegree 3 :=
    threeStepLimitPolynomial_isMonicOfDegree data.cEven
  have hQ : Q.IsMonicOfDegree 3 :=
    threeStepLimitPolynomial_isMonicOfDegree data.cOdd
  have hsum : ∑ i : Fin 5,
      fiveNodeNodalWeight mu i / P.eval (mu i) = 0 := by
    simpa [mu, P, threeStepLimitPolynomial_eval] using
      data.ordered_even_reciprocal_nodal_sum_eq_zero hlam hcard
  have hw₀mass : ∑ i, w₀ i = 1 :=
    (fiveNodeCompletion_cluster_mem_stdSimplex
      hlam hnonzero data hcard hw₀Cluster).2
  obtain ⟨theta₀, htheta₀, horder, hrec₀⟩ :=
    fiveNodeCompletion_positiveOmega_fixedPairOrder
      hlam hblock hnonzero data hcard hfactorOrdered hw₀Cluster hw₀pos
  subst theta₀
  cases horder with
  | lower hthetaLeft hthetaRight halphaLeft halphaRight =>
      refine ⟨mu 1, mu 2, Or.inl ⟨rfl, rfl, halphaLeft⟩, ?_⟩
      intro w hwCluster k hk
      let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
      obtain ⟨hw, hdetP, hPcanonical, henergy, hdetRaw,
          hQcanonical, hprod⟩ :=
        fiveNodeCompletion_cluster_fixedPairRegularData
          hlam hblock hnonzero data hcard hwCluster
      have hmass : ∑ i, w i = 1 :=
        (fiveNodeCompletion_cluster_mem_stdSimplex
          hlam hnonzero data hcard hwCluster).2
      have hrawRecovery : ∀ i,
          w i * P.eval (mu i) =
            data.energy * fiveNodeNodalWeight mu i * (mu i - theta) := by
        intro i
        simpa [P, mu, theta, threeStepLimitPolynomial_eval] using
          orderedCompletionRetraction_mapClusterPt_recovery
            hlam hblock data hcard hwCluster i
      have hrec : ∀ i,
          w i = fiveNodeNodalWeight mu i *
            (mu i - theta) * Q.eval (mu i) :=
        fiveNode_fixedPair_recovery_of_raw data.energy_pos
          hrawRecovery hprod
      have hneutral : P.eval (lam k) * Q.eval (lam k) = -data.energy := by
        simpa [P, Q, threeStepLimitPolynomial_eval,
          ThreeStepCompletionNeutralIndex] using
          (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
      have hwRegular := fiveNodeCompletion_cluster_zeroExternal_jointRegular
        hlam hblock hnonzero data hcard hwCluster
      exact fiveNode_recoveredFixedPair_lower_jointSlope_sign_at_boundary
        hmu hord lam k (w := w) (w₀ := w₀) (theta := theta)
        (theta₀ := fiveNodeCompletionRecoveryPivot hlam data hcard w₀)
        (alpha := alpha) (C0 := data.energy) (P := P) (Q := Q)
        hw hmass hw₀pos hw₀mass hP hQ data.energy_pos
        ⟨hthetaLeft, hthetaRight⟩ halphaLeft hfactorOrdered hrec hrec₀
        hneutral hsum hwRegular
  | upper hthetaLeft hthetaRight halphaLeft halphaRight =>
      refine ⟨mu 2, mu 3, Or.inr ⟨rfl, rfl, halphaRight⟩, ?_⟩
      intro w hwCluster k hk
      let theta := fiveNodeCompletionRecoveryPivot hlam data hcard w
      obtain ⟨hw, hdetP, hPcanonical, henergy, hdetRaw,
          hQcanonical, hprod⟩ :=
        fiveNodeCompletion_cluster_fixedPairRegularData
          hlam hblock hnonzero data hcard hwCluster
      have hmass : ∑ i, w i = 1 :=
        (fiveNodeCompletion_cluster_mem_stdSimplex
          hlam hnonzero data hcard hwCluster).2
      have hrawRecovery : ∀ i,
          w i * P.eval (mu i) =
            data.energy * fiveNodeNodalWeight mu i * (mu i - theta) := by
        intro i
        simpa [P, mu, theta, threeStepLimitPolynomial_eval] using
          orderedCompletionRetraction_mapClusterPt_recovery
            hlam hblock data hcard hwCluster i
      have hrec : ∀ i,
          w i = fiveNodeNodalWeight mu i *
            (mu i - theta) * Q.eval (mu i) :=
        fiveNode_fixedPair_recovery_of_raw data.energy_pos
          hrawRecovery hprod
      have hneutral : P.eval (lam k) * Q.eval (lam k) = -data.energy := by
        simpa [P, Q, threeStepLimitPolynomial_eval,
          ThreeStepCompletionNeutralIndex] using
          (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
      have hwRegular := fiveNodeCompletion_cluster_zeroExternal_jointRegular
        hlam hblock hnonzero data hcard hwCluster
      exact fiveNode_recoveredFixedPair_upper_jointSlope_sign_at_boundary
        hmu hord lam k (w := w) (w₀ := w₀) (theta := theta)
        (theta₀ := fiveNodeCompletionRecoveryPivot hlam data hcard w₀)
        (alpha := alpha) (C0 := data.energy) (P := P) (Q := Q)
        hw hmass hw₀pos hw₀mass hP hQ data.energy_pos
        ⟨hthetaLeft, hthetaRight⟩ halphaRight hfactorOrdered hrec hrec₀
        hneutral hsum hwRegular

end

end ProofProject

module

public import ProofProject.RestartFourVisibilityAlgebra
public import ProofProject.RestartFourHopfSelection

@[expose] public section


/-!
# The algebraic certificate at restart four

The proof combines the reduced critical branch with the numerical inequalities. In particular, root and node bounds come directly from the
inverse collars, characteristic factorization is exact, and
visibility is qualitative.
-/

namespace ProofProject

noncomputable section

open Set Polynomial

def restartFourBranchBaseData
    (hb : RestartFourCriticalAlphaBounds) : RestartFourAlgebraicData :=
  restartFourDataOf (restartFourCriticalAlpha hb)
    (restartFourCriticalAmplitudeBranch hb)
    restartFourDirectTangentVector 0 0

def restartFourBranchSelectedData
    (hb : RestartFourCriticalAlphaBounds) : RestartFourAlgebraicData :=
  let d0 := restartFourBranchBaseData hb
  restartFourDataOf (restartFourCriticalAlpha hb)
    (restartFourCriticalAmplitudeBranch hb)
    restartFourDirectTangentVector
    (restartFourSelectedHopfQ d0)
    (restartFourSelectedHopfOmega d0)

@[simp] theorem restartFourBranchSelectedData_qStar
    (hb : RestartFourCriticalAlphaBounds) :
    (restartFourBranchSelectedData hb).qStar =
      restartFourSelectedHopfQ (restartFourBranchBaseData hb) := rfl

@[simp] theorem restartFourBranchSelectedData_omegaStar
    (hb : RestartFourCriticalAlphaBounds) :
    (restartFourBranchSelectedData hb).omegaStar =
      restartFourSelectedHopfOmega (restartFourBranchBaseData hb) := rfl

@[simp] theorem restartFourBranchSelectedData_alpha
    (hb : RestartFourCriticalAlphaBounds) :
    (restartFourBranchSelectedData hb).alpha =
      restartFourCriticalAlpha hb := rfl

@[simp] theorem restartFourBranchSelectedData_amplitude
    (hb : RestartFourCriticalAlphaBounds) :
    (restartFourBranchSelectedData hb).amplitude =
      restartFourCriticalAmplitudeBranch hb := rfl

@[simp] theorem restartFourBranchSelectedData_tangent
    (hb : RestartFourCriticalAlphaBounds) :
    (restartFourBranchSelectedData hb).tangent =
      restartFourDirectTangentVector := rfl

@[simp] theorem restartFourBranchSelectedData_weightP
    (hb : RestartFourCriticalAlphaBounds) (q a : ℝ) (i : Fin 6) :
    restartFourWeightP (restartFourBranchSelectedData hb) q a i =
      restartFourWeightP (restartFourBranchBaseData hb) q a i := rfl

@[simp] theorem restartFourBranchSelectedData_weightQ
    (hb : RestartFourCriticalAlphaBounds) (q a : ℝ) (i : Fin 6) :
    restartFourWeightQ (restartFourBranchSelectedData hb) q a i =
      restartFourWeightQ (restartFourBranchBaseData hb) q a i := rfl

@[simp] theorem restartFourBranchSelectedData_hopfFunctional
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourHopfFunctional (restartFourBranchSelectedData hb) =
      restartFourHopfFunctional (restartFourBranchBaseData hb) := rfl

@[simp] theorem restartFourBranchSelectedData_thetaTrace
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourThetaTrace (restartFourBranchSelectedData hb) =
      restartFourThetaTrace (restartFourBranchBaseData hb) := rfl

@[simp] theorem restartFourBranchSelectedData_thetaConstant
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourThetaConstant (restartFourBranchSelectedData hb) =
      restartFourThetaConstant (restartFourBranchBaseData hb) := rfl

@[simp] theorem restartFourBranchSelectedData_thetaDiscriminant
    (hb : RestartFourCriticalAlphaBounds) :
    restartFourThetaDiscriminant (restartFourBranchSelectedData hb) =
      restartFourThetaDiscriminant (restartFourBranchBaseData hb) := rfl

/-- Everything still numerical after the critical branch has been reduced to
its six minimal inequalities.  Root ordering, node range, weight sums,
characteristic algebra, Hopf selection, and visibility are absent because
they are exact consequences. -/
structure RestartFourRemainingNumericalBounds
    (hb : RestartFourCriticalAlphaBounds) : Prop where
  weightP : ∀ q ∈ restartFourQInterval, ∀ i : Fin 6,
    1 / (2 : ℝ) ^ 19 < restartFourWeightP
      (restartFourBranchBaseData hb) q (restartFourCriticalAlpha hb q) i
  weightQ : ∀ q ∈ restartFourQInterval, ∀ i : Fin 6,
    1 / (2 : ℝ) ^ 19 < restartFourWeightQ
      (restartFourBranchBaseData hb) q (restartFourCriticalAlpha hb q) i
  amplitudeZero : ∀ q ∈ restartFourQInterval,
    1 / (2 : ℝ) ^ 15 < restartFourCriticalAmplitudeBranch hb q 0
  amplitudeOne : ∀ q ∈ restartFourQInterval,
    1 / 4 < restartFourCriticalAmplitudeBranch hb q 1
  discriminant : ∀ q ∈ restartFourQInterval,
    restartFourThetaDiscriminant (restartFourBranchBaseData hb) q <
      -(277 / 5 : ℝ)
  hopf : RestartFourHopfSelectionBounds (restartFourBranchBaseData hb)

lemma restartFourMinusRootBranch_nodeBounds
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    -4 < restartFourMinusRootBranch q i ∧
      restartFourMinusRootBranch q i < 5 := by
  have hfirst := (restartFourMinusRootBranch_spec hq (0 : Fin 8)).1.1
  change (-4093343349462829 / 1073741824000000 : ℝ) <
    restartFourMinusRootBranch q 0 at hfirst
  have hminusFour : (-4 : ℝ) <
      -4093343349462829 / 1073741824000000 := by norm_num
  have hlast := (restartFourMinusRootBranch_spec hq (7 : Fin 8)).1.2
  change restartFourMinusRootBranch q 7 <
    (37138187121005241 / 8589934592000000 : ℝ) at hlast
  have hfive : (37138187121005241 / 8589934592000000 : ℝ) < 5 := by
    norm_num
  have hmono := (restartFourMinusRootBranch_strictMono hq).monotone
  exact ⟨(hminusFour.trans hfirst).trans_le (hmono (Fin.zero_le i)),
    (hmono (Fin.le_last i)).trans_lt (hlast.trans hfive)⟩

lemma restartFourPlusRootBranch_nodeBounds
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    -4 < restartFourPlusRootBranch q i ∧
      restartFourPlusRootBranch q i < 5 := by
  have hfirst := (restartFourPlusRootBranch_spec hq (0 : Fin 8)).1.1
  change (-130985152838617399 / 34359738368000000 : ℝ) <
    restartFourPlusRootBranch q 0 at hfirst
  have hminusFour : (-4 : ℝ) <
      -130985152838617399 / 34359738368000000 := by norm_num
  have hlast := (restartFourPlusRootBranch_spec hq (7 : Fin 8)).1.2
  change restartFourPlusRootBranch q 7 <
    (475366779193578011 / 109951162777600000 : ℝ) at hlast
  have hfive : (475366779193578011 / 109951162777600000 : ℝ) < 5 := by
    norm_num
  have hmono := (restartFourPlusRootBranch_strictMono hq).monotone
  exact ⟨(hminusFour.trans hfirst).trans_le (hmono (Fin.zero_le i)),
    (hmono (Fin.le_last i)).trans_lt (hlast.trans hfive)⟩

lemma restartFourBranchSelectedData_tangent_differentiableAt
    (hb : RestartFourCriticalAlphaBounds)
    {q : ℝ} (hq : q ∈ restartFourQInterval)
    (g : Fin 2) (j : Fin 3) :
    DifferentiableAt ℝ
      (fun x ↦ (restartFourBranchSelectedData hb).tangent q x g j)
      (restartFourCriticalAlpha hb q) := by
  have ha := (restartFourCriticalAlpha_spec hb hq).1
  have hp : AnalyticAt ℝ
      (fun x : ℝ ↦ (q, x)) (restartFourCriticalAlpha hb q) :=
    analyticAt_const.prod analyticAt_id
  have ht := (restartFourDirectTangentVector_component_analyticOnNhd
    g j (q, restartFourCriticalAlpha hb q) ⟨hq, ha⟩).comp hp
  simpa [restartFourBranchSelectedData, Function.comp_def] using
    ht.differentiableAt

theorem restartFourBranchSelectedData_isCertificate
    (hb : RestartFourCriticalAlphaBounds)
    (hp : RestartFourCriticalPositivityBounds)
    (hn : RestartFourRemainingNumericalBounds hb) :
    IsRestartFourAlgebraicHopfCertificate
      (restartFourBranchSelectedData hb) := by
  let d := restartFourBranchSelectedData hb
  let d0 := restartFourBranchBaseData hb
  let qStar := restartFourSelectedHopfQ d0
  let omegaStar := restartFourSelectedHopfOmega d0
  have hbranch := restartFourCriticalBranch_exactPackage
    hb hp qStar omegaStar
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact restartFourDataOf_minusRoots_analyticOnNhd
      (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
      restartFourDirectTangentVector qStar omegaStar
  · exact restartFourDataOf_plusRoots_analyticOnNhd
      (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
      restartFourDirectTangentVector qStar omegaStar
  · exact hbranch.1
  · exact hbranch.2.1
  · exact restartFourDirectTangentVector_analyticOnNhd
  · intro q hq
    have hqbranch := hbranch.2.2 q hq
    have ha := hqbranch.1
    have hcrit := hqbranch.2.1
    have huniq := hqbranch.2.2.1
    have hampPos := hqbranch.2.2.2
    refine ⟨?_, ?_, ?_, ha, hcrit, huniq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact restartFourDataOf_minus_orderedRootFactorization
        (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
        restartFourDirectTangentVector qStar omegaStar hq
    · exact restartFourDataOf_plus_orderedRootFactorization
        (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
        restartFourDirectTangentVector qStar omegaStar hq
    · exact restartFourDataOf_Fminus_eq_H_mul_Delta
        (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
        restartFourDirectTangentVector qStar omegaStar hq
    · intro a ha' g
      refine ⟨?_, restartFourP_eval_ne_zero_on_alpha ha',
        restartFourQ_eval_ne_zero_on_parameter_alpha hq ha', ?_⟩
      · simpa [d, restartFourBranchSelectedData,
          restartFourExternalRoot, restartFourExternalScalar] using
          restartFourExternalScalar_ne_alpha hq ha' g
      · simpa [d, restartFourBranchSelectedData] using
          restartFourDataOf_directTangentConstruction
            (restartFourCriticalAlpha hb)
            (restartFourCriticalAmplitudeBranch hb)
            qStar omegaStar hq ha' g
    · intro i
      have hnode := restartFourMinusRootBranch_nodeBounds hq
        (restartFourCoreIndex i)
      exact ⟨by simpa only [d, d0,
          restartFourBranchSelectedData_weightP,
          restartFourBranchSelectedData_alpha] using hn.weightP q hq i,
        by simpa only [d, d0,
          restartFourBranchSelectedData_weightQ,
          restartFourBranchSelectedData_alpha] using hn.weightQ q hq i,
        by simpa [d, restartFourBranchSelectedData, restartFourCoreRoot] using
          hnode.1,
        by simpa [d, restartFourBranchSelectedData, restartFourCoreRoot] using
          hnode.2⟩
    · exact restartFourDataOf_sum_weightP_eq_one
        (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
        restartFourDirectTangentVector qStar omegaStar hq
        (restartFourCriticalAlpha hb q)
    · exact restartFourDataOf_sum_weightQ_eq_one
        (restartFourCriticalAlpha hb) (restartFourCriticalAmplitudeBranch hb)
        restartFourDirectTangentVector qStar omegaStar hq
        (restartFourCriticalAlpha hb q)
    · simpa [d, restartFourBranchSelectedData] using hn.amplitudeZero q hq
    · simpa [d, restartFourBranchSelectedData] using hn.amplitudeOne q hq
    · intro g
      have hnode := restartFourPlusRootBranch_nodeBounds hq
        (restartFourExternalIndex g)
      simpa [d, restartFourBranchSelectedData, restartFourExternalRoot] using hnode
    · simpa only [d, d0,
        restartFourBranchSelectedData_thetaDiscriminant] using
          hn.discriminant q hq
    · apply restartFourScalarJacobian_charpoly_eq_expected d q hcrit
      intro g j
      simpa only [d, restartFourBranchSelectedData_alpha,
        restartFourBranchSelectedData_tangent] using
        restartFourBranchSelectedData_tangent_differentiableAt hb hq g j
    · simpa [d, d0] using hn.hopf.derivLower q hq
    · simpa [d, d0] using hn.hopf.derivUpper q hq
  · simpa [d, qStar] using (restartFourSelectedHopfQ_spec hn.hopf).1
  · simpa [d, d0, qStar] using
      (restartFourSelectedHopfQ_endpointMargins hn.hopf).1
  · simpa [d, d0, qStar] using
      (restartFourSelectedHopfQ_endpointMargins hn.hopf).2
  · intro q hq
    simpa [d, d0, qStar] using
      restartFourHopfFunctional_eq_zero_iff_selected hn.hopf hq
  · simpa [d, d0, qStar, omegaStar] using
      (restartFourSelectedHopfThetaIdentities hn.hopf).1
  · simpa [d, d0, qStar, omegaStar] using
      (restartFourSelectedHopfThetaIdentities hn.hopf).2
  · simpa [d, omegaStar] using
      (restartFourSelectedHopfOmega_bounds hn.hopf).1
  · simpa [d, omegaStar] using
      (restartFourSelectedHopfOmega_bounds hn.hopf).2
  · simpa [d, d0, qStar, omegaStar] using
      restartFourSelectedHopf_crossingMagnitude hn.hopf
  · intro u v hnonzero hu hv
    have hqmem := (restartFourSelectedHopfQ_spec hn.hopf).1
    have ha := (restartFourCriticalAlpha_spec hb hqmem).1
    have hcrit := (hbranch.2.2 qStar hqmem).2.1
    have hampPos := (hbranch.2.2 qStar hqmem).2.2.2
    have hk : restartFourKappa d qStar (d.alpha qStar) ≠ 0 := by
      simpa [d, qStar, restartFourBranchSelectedData] using
        restartFourDataOf_kappa_ne_zero_on_alpha
          (restartFourCriticalAlpha hb)
          (restartFourCriticalAmplitudeBranch hb)
          restartFourDirectTangentVector qStar omegaStar hqmem ha
    have hac0 : restartFourJacobianWeightedNormal d qStar 0 ≠ 0 := by
      unfold restartFourJacobianWeightedNormal
      apply mul_ne_zero
      · exact (hampPos 0).ne'
      · change restartFourNormalCoeff
          (restartFourDataOf (restartFourCriticalAlpha hb)
            (restartFourCriticalAmplitudeBranch hb)
            restartFourDirectTangentVector qStar omegaStar)
          qStar (restartFourCriticalAlpha hb qStar) 0 ≠ 0
        rw [← restartFourDirectNormal_eq_data
          (restartFourCriticalAlpha hb)
          (restartFourCriticalAmplitudeBranch hb)
          qStar omegaStar qStar (restartFourCriticalAlpha hb qStar) 0]
        exact (hp.normalZeroNeg qStar hqmem _ ha).ne
    exact restartFourScalarJacobian_visible_of_critical
      d qStar omegaStar hcrit hk hac0 u v hnonzero hu hv

theorem restartFourAlgebraicHopfCertificate_of_reducedBounds
    (hb : RestartFourCriticalAlphaBounds)
    (hp : RestartFourCriticalPositivityBounds)
    (hn : RestartFourRemainingNumericalBounds hb) :
    RestartFourAlgebraicHopfCertificate := by
  exact ⟨restartFourBranchSelectedData hb,
    restartFourBranchSelectedData_isCertificate hb hp hn⟩

end

end ProofProject

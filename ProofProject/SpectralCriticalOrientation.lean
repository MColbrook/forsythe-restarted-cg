module

public import ProofProject.SpectralNormalizedCriticalMap

@[expose] public section


/-!
# Nonsingularity of the normalized critical map

The critical Jacobian is nonsingular because a kernel vector would
produce a kernel vector of the actual scalar Hopf linearization. We make
that reduction without choosing a basis for the `(r+3)`-dimensional state:
the critical variables are embedded as the recovery coordinate, the
factor-normal cancellation, and logarithmic external amplitudes. The
source leading field on this embedded germ is exactly the three critical
equations, with the two rate rows negated.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 1000000

/-- The source (unelevated) map, before replacing its tangent rates
by their normalized analytic extensions. -/
def spectralActualCriticalMap
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SpectralCriticalVariable) : SpectralCriticalVariable :=
  let q := source.parameter
  let a := x 0
  let c := spectralCriticalAmplitudes x
  ![∑ g : Fin 2, c g *
      scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q a g,
    (∑ g : Fin 2, c g *
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q 0
        (source.germ.tangent q a g)) - 2,
    (∑ g : Fin 2, c g *
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q 1
        (source.germ.tangent q a g)) - 2]

/-- Embed critical variables state. The logarithmic
coordinates turn the two positive source amplitudes into the freely varying
amplitudes `c₋,c₊`; the factor-normal coordinate cancels their tangent
columns identically. -/
def spectralCriticalState
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (x : SpectralCriticalVariable) : Fin (r + 3) → ℝ :=
  scalarHopfStateJoin source.restart_ge_two
    (x 0) 0
    (fun j ↦ -∑ g : Fin 2,
      spectralCriticalAmplitudes x g *
        source.germ.tangent source.parameter (x 0) g j)
    (fun g ↦ Real.log
      (spectralCriticalAmplitudes x g /
        source.germ.amplitude source.parameter g))

/-- Decode the three critical variables from a state on the embedded
positive-amplitude germ. -/
def spectralCriticalStateDecode
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (z : Fin (r + 3) → ℝ) : SpectralCriticalVariable :=
  ![scalarHopfStateA z,
    source.germ.amplitude source.parameter 0 *
      Real.exp (scalarHopfStatePhi z 0),
    source.germ.amplitude source.parameter 1 *
      Real.exp (scalarHopfStatePhi z 1)]

/-- Inject the three critical equations back into the full scalar state.
The two logarithmic rows carry the opposite sign. -/
def spectralCriticalOutput
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (y : SpectralCriticalVariable) : Fin (r + 3) → ℝ :=
  scalarHopfStateJoin source.restart_ge_two 0 (y 0) 0
    (fun h ↦ -y (Fin.succ h))

/-- The flattened-state constructor as a continuous linear map. -/
def scalarHopfStateJoinCLM {r : ℕ} (hr : 2 ≤ r) :
    ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) →L[ℝ]
      (Fin (r + 3) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ scalarHopfStateJoin hr
        v.1.1 v.1.2 v.2.1 v.2.2
      map_add' := by
        intro x y
        funext i
        unfold scalarHopfStateJoin
        let k : Fin (2 + ((r - 1) + 2)) := Fin.cast (by omega) i
        change Fin.append ![x.1.1 + y.1.1, x.1.2 + y.1.2]
            (Fin.append (x.2.1 + y.2.1) (x.2.2 + y.2.2))
              k =
          Fin.append ![x.1.1, x.1.2] (Fin.append x.2.1 x.2.2) k +
            Fin.append ![y.1.1, y.1.2] (Fin.append y.2.1 y.2.2) k
        refine Fin.addCases ?_ ?_ k
        · intro j
          fin_cases j <;> simp
        · intro j
          refine Fin.addCases ?_ ?_ j <;> intro h <;> simp
      map_smul' := by
        intro c x
        funext i
        unfold scalarHopfStateJoin
        let k : Fin (2 + ((r - 1) + 2)) := Fin.cast (by omega) i
        change Fin.append ![c * x.1.1, c * x.1.2]
            (Fin.append (c • x.2.1) (c • x.2.2))
              k = c *
          Fin.append ![x.1.1, x.1.2] (Fin.append x.2.1 x.2.2) k
        refine Fin.addCases ?_ ?_ k
        · intro j
          fin_cases j <;> simp
        · intro j
          refine Fin.addCases ?_ ?_ j <;> intro h <;> simp }

@[simp] theorem scalarHopfStateJoinCLM_apply
    {r : ℕ} (hr : 2 ≤ r)
    (v : ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ)))) :
    scalarHopfStateJoinCLM hr v =
      scalarHopfStateJoin hr v.1.1 v.1.2 v.2.1 v.2.2 := rfl

/-- `scalarHopfDApply` is linear on the negative weighted sum of two
tangent columns. -/
theorem scalarHopfDApply_neg_weightedSum
    {r : ℕ} (hr : 2 ≤ r)
    (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (externalRoot : ℝ → Fin 2 → ℝ) (C0 q : ℝ) (h : Fin 2)
    (c : Fin 2 → ℝ) (T : Fin 2 → Fin (r - 1) → ℝ) :
    scalarHopfDApply hr coreRoot externalRoot C0 q h
        (fun j ↦ -∑ g : Fin 2, c g * T g j) =
      -∑ g : Fin 2, c g *
        scalarHopfDApply hr coreRoot externalRoot C0 q h (T g) := by
  have hH : scalarHopfHVariation hr
        (fun j ↦ -∑ g : Fin 2, c g * T g j) =
      -(Polynomial.C (c 0) * scalarHopfHVariation hr (T 0)) -
        Polynomial.C (c 1) * scalarHopfHVariation hr (T 1) := by
    unfold scalarHopfHVariation
    simp only [Fin.sum_univ_two]
    calc
      (∑ j : Fin (r - 2),
          Polynomial.C (-(c 0 * T 0 (scalarHopfHIndex hr j) +
            c 1 * T 1 (scalarHopfHIndex hr j))) * X ^ (j : ℕ)) =
        ∑ j : Fin (r - 2),
          (-(Polynomial.C (c 0) *
              (Polynomial.C (T 0 (scalarHopfHIndex hr j)) * X ^ (j : ℕ))) -
            Polynomial.C (c 1) *
              (Polynomial.C (T 1 (scalarHopfHIndex hr j)) * X ^ (j : ℕ))) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp
          ring
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  unfold scalarHopfDApply
  dsimp only
  rw [hH]
  simp [Fin.sum_univ_two]
  ring

/-- The critical-state embedding is analytic at the certified source
critical point. -/
theorem spectralCriticalState_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralCriticalState source)
      (spectralCriticalVariableValue source) := by
  let x₀ := spectralCriticalVariableValue source
  have hcoord (i : Fin 3) : AnalyticAt ℝ
      (fun x : SpectralCriticalVariable ↦ x i) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x₀
  have ha : AnalyticAt ℝ
      (fun x : SpectralCriticalVariable ↦ x 0) x₀ := by
    exact hcoord 0
  have hc (g : Fin 2) : AnalyticAt ℝ
      (fun x : SpectralCriticalVariable ↦
        spectralCriticalAmplitudes x g) x₀ := by
    fin_cases g
    · simpa [spectralCriticalAmplitudes] using hcoord 1
    · simpa [spectralCriticalAmplitudes] using hcoord 2
  have htangent (g : Fin 2) (j : Fin (r - 1)) : AnalyticAt ℝ
      (fun x : SpectralCriticalVariable ↦
        source.germ.tangent source.parameter (x 0) g j) x₀ := by
    have harg : AnalyticAt ℝ
        (fun x : SpectralCriticalVariable ↦
          (source.parameter, x 0)) x₀ :=
      analyticAt_const.prod ha
    have hout := source.tangent_analyticAt g j
    change AnalyticAt ℝ
      ((fun qa : ℝ × ℝ ↦ source.germ.tangent qa.1 qa.2 g j) ∘
        fun x : SpectralCriticalVariable ↦
          (source.parameter, x 0)) x₀
    exact hout.comp_of_eq harg (by simp [x₀,
      spectralCriticalVariableValue])
  have hB : AnalyticAt ℝ
      (fun x : SpectralCriticalVariable ↦ fun j ↦
        -∑ g : Fin 2, spectralCriticalAmplitudes x g *
          source.germ.tangent source.parameter (x 0) g j) x₀ := by
    apply AnalyticAt.pi
    intro j
    exact (Finset.univ.analyticAt_fun_sum fun g _ ↦
      (hc g).mul (htangent g j)).neg
  have hphi : AnalyticAt ℝ
      (fun x : SpectralCriticalVariable ↦ fun g ↦
        Real.log (spectralCriticalAmplitudes x g /
          source.germ.amplitude source.parameter g)) x₀ := by
    apply AnalyticAt.pi
    intro g
    have hratio := (hc g).div analyticAt_const
      (source.amplitude_pos g).ne'
    have hratioBase : spectralCriticalAmplitudes x₀ g /
        source.germ.amplitude source.parameter g = 1 := by
      fin_cases g <;>
        simp [x₀, spectralCriticalAmplitudes,
          spectralCriticalVariableValue,
          (source.amplitude_pos _).ne']
    have hlog := analyticAt_log (show 0 < (1 : ℝ) by norm_num)
    change AnalyticAt ℝ
      (Real.log ∘ fun x : SpectralCriticalVariable ↦
        spectralCriticalAmplitudes x g /
          source.germ.amplitude source.parameter g) x₀
    exact hlog.comp_of_eq hratio hratioBase
  have hpieces : AnalyticAt ℝ
      (fun x : SpectralCriticalVariable ↦
        ((x 0, (0 : ℝ)),
          ((fun j ↦ -∑ g : Fin 2,
              spectralCriticalAmplitudes x g *
                source.germ.tangent source.parameter (x 0) g j),
            (fun g ↦ Real.log
              (spectralCriticalAmplitudes x g /
                source.germ.amplitude source.parameter g))))) x₀ :=
    (ha.prod analyticAt_const).prod (hB.prod hphi)
  change AnalyticAt ℝ
    (scalarHopfStateJoinCLM source.restart_ge_two ∘
      fun x : SpectralCriticalVariable ↦
        ((x 0, (0 : ℝ)),
          ((fun j ↦ -∑ g : Fin 2,
              spectralCriticalAmplitudes x g *
                source.germ.tangent source.parameter (x 0) g j),
            (fun g ↦ Real.log
              (spectralCriticalAmplitudes x g /
                source.germ.amplitude source.parameter g))))) x₀
  exact ((scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _).comp hpieces

/-- The decoder is analytic at the source equilibrium. -/
theorem spectralCriticalStateDecode_analyticAt
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ (spectralCriticalStateDecode source)
      (source.germ.equilibrium source.restart_ge_two source.parameter) := by
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  have hcoord (i : Fin (r + 3)) : AnalyticAt ℝ
      (fun z : Fin (r + 3) → ℝ ↦ z i) z₀ :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt z₀
  have hA : AnalyticAt ℝ scalarHopfStateA z₀ := by
    change AnalyticAt ℝ (fun z : Fin (r + 3) → ℝ ↦ z 0) z₀
    exact hcoord 0
  have hphi (g : Fin 2) : AnalyticAt ℝ
      (fun z : Fin (r + 3) → ℝ ↦ scalarHopfStatePhi z g) z₀ := by
    simpa [scalarHopfStatePhi] using
      hcoord ⟨r + 1 + (g : ℕ), by omega⟩
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · change AnalyticAt ℝ scalarHopfStateA _
    exact hA
  · change AnalyticAt ℝ
      (fun z ↦ source.germ.amplitude source.parameter 0 *
        Real.exp (scalarHopfStatePhi z 0)) _
    exact analyticAt_const.mul (analyticAt_rexp.comp (hphi 0))
  · change AnalyticAt ℝ
      (fun z ↦ source.germ.amplitude source.parameter 1 *
        Real.exp (scalarHopfStatePhi z 1)) _
    exact analyticAt_const.mul (analyticAt_rexp.comp (hphi 1))

@[simp] theorem spectralCriticalState_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    spectralCriticalState source
        (spectralCriticalVariableValue source) =
      source.germ.equilibrium source.restart_ge_two source.parameter := by
  unfold spectralCriticalState ScalarHopfLeadingGerm.equilibrium
  congr 1
  funext g
  fin_cases g
  · change Real.log
      (source.germ.amplitude source.parameter 0 /
        source.germ.amplitude source.parameter 0) = 0
    rw [div_self (source.amplitude_pos 0).ne', Real.log_one]
  · change Real.log
      (source.germ.amplitude source.parameter 1 /
        source.germ.amplitude source.parameter 1) = 0
    rw [div_self (source.amplitude_pos 1).ne', Real.log_one]

/-- The decoder is a local left inverse of the critical-state embedding. -/
theorem spectralCriticalStateDecode_comp_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun x ↦ spectralCriticalStateDecode source
        (spectralCriticalState source x)) =ᶠ[
      nhds (spectralCriticalVariableValue source)] id := by
  have hpositive : ∀ᶠ x in nhds (spectralCriticalVariableValue source),
      ∀ g : Fin 2, 0 < spectralCriticalAmplitudes x g := by
    rw [Filter.eventually_all]
    intro g
    have hcont : ContinuousAt
        (fun x : SpectralCriticalVariable ↦
          spectralCriticalAmplitudes x g)
        (spectralCriticalVariableValue source) := by
      have hcoord (i : Fin 3) : ContinuousAt
          (fun x : SpectralCriticalVariable ↦ x i)
          (spectralCriticalVariableValue source) :=
        (ContinuousLinearMap.proj (R := ℝ) i).continuous.continuousAt
      fin_cases g
      · simpa [spectralCriticalAmplitudes] using hcoord 1
      · simpa [spectralCriticalAmplitudes] using hcoord 2
    have hbase : 0 < spectralCriticalAmplitudes
        (spectralCriticalVariableValue source) g := by
      fin_cases g
      · simpa [spectralCriticalAmplitudes,
          spectralCriticalVariableValue] using source.amplitude_pos (0 : Fin 2)
      · simpa [spectralCriticalAmplitudes,
          spectralCriticalVariableValue] using source.amplitude_pos (1 : Fin 2)
    exact hcont.eventually (isOpen_Ioi.mem_nhds hbase)
  filter_upwards [hpositive] with x hx
  funext i
  fin_cases i
  · simp [spectralCriticalStateDecode, spectralCriticalState]
  · simp only [spectralCriticalStateDecode,
      spectralCriticalState, scalarHopfStatePhi_stateJoin]
    rw [Real.exp_log (div_pos (hx 0) (source.amplitude_pos 0))]
    change source.germ.amplitude source.parameter 0 *
        (x 1 / source.germ.amplitude source.parameter 0) = x 1
    field_simp [(source.amplitude_pos 0).ne']
  · simp only [spectralCriticalStateDecode,
      spectralCriticalState, scalarHopfStatePhi_stateJoin]
    rw [Real.exp_log (div_pos (hx 1) (source.amplitude_pos 1))]
    change source.germ.amplitude source.parameter 1 *
        (x 2 / source.germ.amplitude source.parameter 1) = x 2
    field_simp [(source.amplitude_pos 1).ne']

/-- On the zero-elevation slice, the normalized critical map is the actual
source critical map as a germ in the three critical variables. -/
theorem spectralNormalizedCriticalMap_zeroSlice_eventuallyEq_actual
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (fun x ↦ spectralNormalizedCriticalMap carrier
        ((source.parameter, 0), x)) =ᶠ[
      nhds (spectralCriticalVariableValue source)]
      spectralActualCriticalMap source := by
  have hqa : Tendsto
      (fun x : SpectralCriticalVariable ↦ (source.parameter, x 0))
      (nhds (spectralCriticalVariableValue source))
      (nhds (source.parameter, source.germ.recovery source.parameter)) := by
    have ha : ContinuousAt
        (fun x : SpectralCriticalVariable ↦ x 0)
        (spectralCriticalVariableValue source) :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).continuous.continuousAt
    have hconst : ContinuousAt
        (fun _ : SpectralCriticalVariable ↦ source.parameter)
        (spectralCriticalVariableValue source) := continuousAt_const
    have hpair := hconst.prodMk ha
    simpa [spectralCriticalVariableValue] using hpair.tendsto
  have hrate := hqa.eventually carrier.rate_zeroSlice_eventually
  have hroot :=
    spectralParametricExternalRoot_zeroSlice_eventuallyEq source
      |>.self_of_nhds
  filter_upwards [hrate] with x hx
  funext i
  fin_cases i
  · simp [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralActualCriticalMap, spectralCriticalQAE,
      spectralCriticalAmplitudes,
      spectralParametricNormalizedNormalCoeff_zero_of_externalRoot_eq,
      hroot]
  · simp [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralActualCriticalMap, spectralCriticalQAE,
      spectralCriticalAmplitudes, hx]
  · simp [spectralNormalizedCriticalMap,
      spectralNormalizedCriticalMapValue,
      spectralActualCriticalMap, spectralCriticalQAE,
      spectralCriticalAmplitudes, hx]

/-- The full source leading field restricted to the critical-state germ is
exactly the three actual critical equations. -/
theorem spectralLeadingField_comp_criticalState_eventuallyEq
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun x ↦ scalarHopfLeadingField source.restart_ge_two
        source.P source.Q source.C0 source.germ
        (source.parameter, spectralCriticalState source x)) =ᶠ[
      nhds (spectralCriticalVariableValue source)]
      fun x ↦ spectralCriticalOutput source
        (spectralActualCriticalMap source x) := by
  have hpositive : ∀ᶠ x in nhds (spectralCriticalVariableValue source),
      ∀ g : Fin 2, 0 < spectralCriticalAmplitudes x g := by
    rw [Filter.eventually_all]
    intro g
    have hcont : ContinuousAt
        (fun x : SpectralCriticalVariable ↦
          spectralCriticalAmplitudes x g)
        (spectralCriticalVariableValue source) := by
      have hcoord (i : Fin 3) : ContinuousAt
          (fun x : SpectralCriticalVariable ↦ x i)
          (spectralCriticalVariableValue source) :=
        (ContinuousLinearMap.proj (R := ℝ) i).continuous.continuousAt
      fin_cases g
      · simpa [spectralCriticalAmplitudes] using hcoord 1
      · simpa [spectralCriticalAmplitudes] using hcoord 2
    have hbase : 0 < spectralCriticalAmplitudes
        (spectralCriticalVariableValue source) g := by
      fin_cases g
      · simpa [spectralCriticalAmplitudes,
          spectralCriticalVariableValue] using source.amplitude_pos (0 : Fin 2)
      · simpa [spectralCriticalAmplitudes,
          spectralCriticalVariableValue] using source.amplitude_pos (1 : Fin 2)
    exact hcont.eventually (isOpen_Ioi.mem_nhds hbase)
  filter_upwards [hpositive] with x hx
  have hexp (g : Fin 2) :
      source.germ.amplitude source.parameter g *
          Real.exp (Real.log
            (spectralCriticalAmplitudes x g /
              source.germ.amplitude source.parameter g)) =
        spectralCriticalAmplitudes x g := by
    rw [Real.exp_log]
    · field_simp [(source.amplitude_pos g).ne']
    · exact div_pos (hx g) (source.amplitude_pos g)
  -- The factor-normal rows cancel by construction; the other three rows
  -- are the critical equations (the rate rows with opposite sign).
  simp only [scalarHopfLeadingField, spectralCriticalState,
    scalarHopfStateA_stateJoin, scalarHopfStateU_stateJoin,
    scalarHopfStateB_stateJoin, scalarHopfStatePhi_stateJoin]
  unfold spectralCriticalOutput spectralActualCriticalMap
  congr 1
  · simp
  · simp_rw [hexp]
    simp
  · funext j
    simp_rw [hexp]
    change _ = (0 : ℝ)
    ring
  · funext h
    rw [scalarHopfDApply_neg_weightedSum]
    fin_cases h <;> simp <;> ring

/-- The source Hopf linearization has no zero eigenvalue.  This uses only
the retained characteristic identity and the strict negativity of its
quadratic discriminant. -/
theorem SpectralElevatableHopfConfiguration.linearization_det_ne_zero
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (source.hopfCharacteristic.linearization 0).det ≠ 0 := by
  have hconstant : 0 < source.hopfCharacteristic.thetaConstant 0 := by
    have hsq : 0 ≤ source.hopfCharacteristic.thetaTrace 0 ^ 2 := sq_nonneg _
    have hdisc := source.hopfCharacteristic.discriminant_neg
    unfold scalarHopfThetaDiscriminant at hdisc
    linarith
  have hchar := source.hopfCharacteristic.characteristic_eventuallyEq.self_of_nhds
  have heval :
      (source.hopfCharacteristic.linearization 0).charpoly.eval 0 ≠ 0 := by
    rw [hchar]
    simp [scalarHopfExpectedCharpoly, hconstant.ne']
  rw [Matrix.det_eq_sign_charpoly_coeff]
  exact mul_ne_zero (by simp)
    (by simpa [Polynomial.coeff_zero_eq_eval_zero] using heval)

/-- Consequently the actual state derivative field is
injective at its equilibrium. -/
theorem SpectralElevatableHopfConfiguration.stateDerivative_injective
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Function.Injective
      (((source.hopfFamily.linearData.linearization).toLin'
        ).toContinuousLinearMap) := by
  have hmatrix : source.hopfCharacteristic.linearization 0 =
      source.hopfFamily.linearData.linearization :=
    source.hopfCharacteristic.linearization_zero
  have hdet : source.hopfFamily.linearData.linearization.det ≠ 0 := by
    rw [← hmatrix]
    exact source.linearization_det_ne_zero
  intro x y hxy
  apply source.hopfFamily.linearData.linearization.mulVec_injective_of_det_ne_zero hdet
  simpa [LinearMap.coe_toContinuousLinearMap'] using hxy

/-- The critical-output inclusion as a continuous linear map. -/
def spectralCriticalOutputCLM
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    SpectralCriticalVariable →L[ℝ] (Fin (r + 3) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := spectralCriticalOutput source
      map_add' := by
        intro x y
        funext i
        unfold spectralCriticalOutput scalarHopfStateJoin
        let k : Fin (2 + ((r - 1) + 2)) := Fin.cast (by
          have := source.restart_ge_two
          omega) i
        change Fin.append ![(0 : ℝ), x 0 + y 0]
            (Fin.append 0 (fun h ↦ -(x + y) h.succ))
              k =
          Fin.append ![(0 : ℝ), x 0]
              (Fin.append 0 (fun h ↦ -x h.succ)) k +
            Fin.append ![(0 : ℝ), y 0]
              (Fin.append 0 (fun h ↦ -y h.succ)) k
        refine Fin.addCases ?_ ?_ k
        · intro j
          fin_cases j <;> simp
        · intro j
          refine Fin.addCases ?_ ?_ j <;> intro h <;> simp <;> ring
      map_smul' := by
        intro c x
        funext i
        unfold spectralCriticalOutput scalarHopfStateJoin
        let k : Fin (2 + ((r - 1) + 2)) := Fin.cast (by
          have := source.restart_ge_two
          omega) i
        change Fin.append ![(0 : ℝ), c * x 0]
            (Fin.append 0 (fun h ↦ -(c • x) h.succ))
              k = c *
          Fin.append ![(0 : ℝ), x 0]
            (Fin.append 0 (fun h ↦ -x h.succ)) k
        refine Fin.addCases ?_ ?_ k
        · intro j
          fin_cases j <;> simp
        · intro j
          refine Fin.addCases ?_ ?_ j <;> intro h <;> simp }

@[simp] theorem spectralCriticalOutputCLM_apply
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (y : SpectralCriticalVariable) :
    spectralCriticalOutputCLM source y =
      spectralCriticalOutput source y := rfl

/-- The derivative of the critical-state embedding has a local left
inverse and is therefore injective. -/
theorem spectralCriticalState_fderiv_injective
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    Function.Injective
      (fderiv ℝ (spectralCriticalState source)
        (spectralCriticalVariableValue source)) := by
  let x₀ := spectralCriticalVariableValue source
  let E := spectralCriticalState source
  let D := spectralCriticalStateDecode source
  have hE : AnalyticAt ℝ E x₀ :=
    spectralCriticalState_analyticAt source
  have hEbase : E x₀ =
      source.germ.equilibrium source.restart_ge_two source.parameter := by
    simpa [E, x₀] using spectralCriticalState_base source
  have hD : AnalyticAt ℝ D (E x₀) := by
    rw [hEbase]
    exact spectralCriticalStateDecode_analyticAt source
  have hchain : HasFDerivAt (D ∘ E)
      (fderiv ℝ D (E x₀) ∘L fderiv ℝ E x₀) x₀ :=
    hD.differentiableAt.hasFDerivAt.comp x₀
      hE.differentiableAt.hasFDerivAt
  have heventual : (D ∘ E) =ᶠ[nhds x₀] id := by
    simpa [D, E, x₀, Function.comp_def] using
      spectralCriticalStateDecode_comp_eventuallyEq source
  have hleftInverse :
      fderiv ℝ D (E x₀) ∘L fderiv ℝ E x₀ =
        ContinuousLinearMap.id ℝ SpectralCriticalVariable := by
    have hid : HasFDerivAt
        (id : SpectralCriticalVariable → SpectralCriticalVariable)
        (ContinuousLinearMap.id ℝ SpectralCriticalVariable) x₀ :=
      hasFDerivAt_id x₀
    exact hchain.unique (hid.congr_of_eventuallyEq heventual)
  intro x y hxy
  have hdecoded := congrArg (fun z ↦ fderiv ℝ D (E x₀) z) hxy
  have hcompX :
      fderiv ℝ D (E x₀) (fderiv ℝ E x₀ x) = x := by
    have := congrArg (fun L : SpectralCriticalVariable →L[ℝ]
        SpectralCriticalVariable ↦ L x) hleftInverse
    simpa using this
  have hcompY :
      fderiv ℝ D (E x₀) (fderiv ℝ E x₀ y) = y := by
    have := congrArg (fun L : SpectralCriticalVariable →L[ℝ]
        SpectralCriticalVariable ↦ L y) hleftInverse
    simpa using this
  rwa [hcompX, hcompY] at hdecoded

/-- The Jacobian of the critical equations is nonsingular.  A kernel vector
would, through the critical-state embedding, give a kernel vector of the
Hopf linearization, contrary to the factorization of its characteristic polynomial. -/
theorem spectralNormalizedCriticalSlice_fderiv_isInvertible
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (fderiv ℝ
      (fun x ↦ spectralNormalizedCriticalMap carrier
        ((source.parameter, 0), x))
      (spectralCriticalVariableValue source)).IsInvertible := by
  let x₀ := spectralCriticalVariableValue source
  let E := spectralCriticalState source
  let N := fun x ↦ spectralNormalizedCriticalMap carrier
    ((source.parameter, (0 : ℝ)), x)
  let A := spectralActualCriticalMap source
  let K := spectralCriticalOutputCLM source
  let fieldAt := fun z ↦ scalarHopfLeadingField source.restart_ge_two
    source.P source.Q source.C0 source.germ (source.parameter, z)
  let L : (Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ) :=
    ((source.hopfFamily.linearData.linearization).toLin'
      ).toContinuousLinearMap
  have hE : AnalyticAt ℝ E x₀ :=
    spectralCriticalState_analyticAt source
  have hEbase : E x₀ =
      source.germ.equilibrium source.restart_ge_two source.parameter := by
    simpa [E, x₀] using spectralCriticalState_base source
  have hN : AnalyticAt ℝ N x₀ := by
    have hfull := spectralNormalizedCriticalMap_analyticAt carrier
    have hinsert : AnalyticAt ℝ
        (fun x : SpectralCriticalVariable ↦
          ((source.parameter, (0 : ℝ)), x)) x₀ :=
      analyticAt_const.prod analyticAt_id
    change AnalyticAt ℝ
      (spectralNormalizedCriticalMap carrier ∘
        fun x : SpectralCriticalVariable ↦
          ((source.parameter, (0 : ℝ)), x)) x₀
    exact hfull.comp hinsert
  have hNA : N =ᶠ[nhds x₀] A := by
    simpa [N, A, x₀] using
      spectralNormalizedCriticalMap_zeroSlice_eventuallyEq_actual carrier
  have hfieldA : (fieldAt ∘ E) =ᶠ[nhds x₀]
      fun x ↦ K (A x) := by
    simpa [fieldAt, E, K, A, x₀, Function.comp_def] using
      spectralLeadingField_comp_criticalState_eventuallyEq source
  have hfieldN : (fieldAt ∘ E) =ᶠ[nhds x₀]
      fun x ↦ K (N x) := by
    filter_upwards [hfieldA, hNA] with x hx hna
    rw [hx, hna]
  have hL : HasFDerivAt fieldAt L (E x₀) := by
    have hsource := source.hopfFamily.hasFDerivAt_state
    rw [hEbase]
    simpa [fieldAt, L, source.hopf_parameter,
      source.hopf_field_eq, source.hopf_equilibrium_eq] using hsource
  have hleft : HasFDerivAt (fieldAt ∘ E)
      (L ∘L fderiv ℝ E x₀) x₀ :=
    hL.comp x₀ hE.differentiableAt.hasFDerivAt
  have hright : HasFDerivAt (fun x ↦ K (N x))
      (K ∘L fderiv ℝ N x₀) x₀ :=
    K.hasFDerivAt.comp x₀ hN.differentiableAt.hasFDerivAt
  have hderivative : L ∘L fderiv ℝ E x₀ =
      K ∘L fderiv ℝ N x₀ :=
    hleft.unique (hright.congr_of_eventuallyEq hfieldN)
  have hJinjective : Function.Injective (fderiv ℝ N x₀) := by
    intro x y hxy
    have hKxy := congrArg K hxy
    have hLxy : L (fderiv ℝ E x₀ x) =
        L (fderiv ℝ E x₀ y) := by
      have hx := congrArg
        (fun T : SpectralCriticalVariable →L[ℝ]
          (Fin (r + 3) → ℝ) ↦ T x) hderivative
      have hy := congrArg
        (fun T : SpectralCriticalVariable →L[ℝ]
          (Fin (r + 3) → ℝ) ↦ T y) hderivative
      simpa only [ContinuousLinearMap.comp_apply] using hx.trans (hKxy.trans hy.symm)
    have hExy := source.stateDerivative_injective hLxy
    exact spectralCriticalState_fderiv_injective source hExy
  have hsurj : Function.Surjective (fderiv ℝ N x₀) :=
    (fderiv ℝ N x₀).toLinearMap.surjective_of_injective hJinjective
  let e : SpectralCriticalVariable ≃L[ℝ]
      SpectralCriticalVariable :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ N x₀)
      (LinearMap.ker_eq_bot.mpr hJinjective)
      (LinearMap.range_eq_top.mpr hsurj)
  exact ⟨e, rfl⟩

/-- The partial derivative used by the product-space implicit-function
theorem is therefore invertible, with no extra determinant premise. -/
theorem spectralNormalizedCriticalMap_partial_isInvertible
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    (fderiv ℝ (spectralNormalizedCriticalMap carrier)
          ((source.parameter, 0), spectralCriticalVariableValue source) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ)
          SpectralCriticalVariable).IsInvertible := by
  let x₀ := spectralCriticalVariableValue source
  let insert := fun x : SpectralCriticalVariable ↦
    ((source.parameter, (0 : ℝ)), x)
  have hfull :=
    (spectralNormalizedCriticalMap_analyticAt carrier).differentiableAt.hasFDerivAt
  have hinsert : HasFDerivAt insert
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ)
        SpectralCriticalVariable) x₀ := by
    exact (hasFDerivAt_const (x := x₀)
      (c := (source.parameter, (0 : ℝ)))).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) x₀)
  have hslice := hfull.comp x₀ hinsert
  have heq : fderiv ℝ
      (fun x ↦ spectralNormalizedCriticalMap carrier
        ((source.parameter, 0), x)) x₀ =
      fderiv ℝ (spectralNormalizedCriticalMap carrier)
          ((source.parameter, 0), x₀) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ)
          SpectralCriticalVariable := by
    simpa [insert, Function.comp_def] using hslice.fderiv
  rw [← heq]
  exact spectralNormalizedCriticalSlice_fderiv_isInvertible carrier

/-- Unconditional normalized critical-branch persistence from a tangent-jet
carrier. -/
theorem exists_spectralNormalizedCriticalBranch_of_tangentCarrier'
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    (carrier : SpectralNormalizedTangentJetCarrier source) :
    ∃ critical : ℝ × ℝ → SpectralCriticalVariable,
      critical (source.parameter, 0) =
          spectralCriticalVariableValue source ∧
      AnalyticAt ℝ critical (source.parameter, 0) ∧
      ∀ᶠ p in nhds (source.parameter, 0),
        spectralNormalizedCriticalMap carrier (p, critical p) = 0 :=
  exists_spectralNormalizedCriticalBranch_of_tangentCarrier carrier
    (spectralNormalizedCriticalMap_partial_isInvertible carrier)

end

end ProofProject

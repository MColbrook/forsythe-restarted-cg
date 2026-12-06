module

public import ProofProject.TwoRestartCurrentRegularTube
public import ProofProject.AnalyticHadamardFirstDivisionAt

@[expose] public section


/-!
# Analytic first-order visible-weight defect

The nonlinear chart agrees with the phase-`P` pivot on the entire moving
zero-scale face, but not away from it. Analytic Hadamard division therefore
gives exactly the `O(t)` defect used by the interface.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

local notation "TwoRestartState" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "TwoRestartPassive" =>
  (fun r : ℕ ↦ (ℝ × TwoRestartState r))

/-- Difference between the nonlinear visible weight and its moving
fixed-sheet phase-`P` value. -/
def twoRestartCurrentVisibleWeightDefect
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (x : TwoRestartPassive r × ℝ) : ℝ :=
  twoRestartCurrentRealScaledInputWeight configuration x
      (spectralCoreSpectrumIndex (0 : Fin (r + 2))) -
    twoRestartPhasePWeight configuration.source x.1.1
      (scalarHopfStateA x.1.2) 0

private theorem twoRestartPhasePVisible_joint_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun x : TwoRestartPassive r × ℝ ↦
        twoRestartPhasePWeight source x.1.1
          (scalarHopfStateA x.1.2) 0)
      ((source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter), 0) := by
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let p : TwoRestartPassive r × ℝ :=
    ((source.parameter, z₀), 0)
  let i : Fin (r + 2) := 0
  have hq : AnalyticAt ℝ
      (fun x : TwoRestartPassive r × ℝ ↦ x.1.1) p :=
    analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun x : TwoRestartPassive r × ℝ ↦
        scalarHopfStateA x.1.2) p := by
    let proj : TwoRestartState r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 3))
    change AnalyticAt ℝ (proj ∘ fun x : TwoRestartPassive r × ℝ ↦ x.1.2) p
    exact (proj.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)
  have hxi : AnalyticAt ℝ
      (fun x : TwoRestartPassive r × ℝ ↦
        source.germ.coreRoot x.1.1 i) p :=
    by
      change AnalyticAt ℝ
        ((fun q ↦ source.germ.coreRoot q i) ∘
          fun x : TwoRestartPassive r × ℝ ↦ x.1.1) p
      exact (source.coreRoot_analyticAt i).comp
        (f := fun x : TwoRestartPassive r × ℝ ↦ x.1.1) hq
  have hQeval : AnalyticAt ℝ
      (fun x : TwoRestartPassive r × ℝ ↦
        (source.Q x.1.1).eval (source.germ.coreRoot x.1.1 i)) p := by
    exact (source.evalQ_analyticAt (source.germ.coreRoot source.parameter i)).comp_of_eq
      (hq.prod hxi) rfl
  have hdelta : AnalyticAt ℝ
      (fun x : TwoRestartPassive r × ℝ ↦
        (scalarHopfDelta source.germ.coreRoot x.1.1).derivative.eval
          (source.germ.coreRoot x.1.1 i)) p := by
    rw [show (fun x : TwoRestartPassive r × ℝ ↦
        (scalarHopfDelta source.germ.coreRoot x.1.1).derivative.eval
          (source.germ.coreRoot x.1.1 i)) =
      fun x ↦ ∏ j ∈ (Finset.univ.erase i),
        (source.germ.coreRoot x.1.1 i - source.germ.coreRoot x.1.1 j) by
      funext x
      simpa only [scalarHopfDelta, Lagrange.nodal, eval_prod, eval_sub,
        eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin (r + 2))))
          (v := source.germ.coreRoot x.1.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    have hj : AnalyticAt ℝ
        (fun x : TwoRestartPassive r × ℝ ↦
          source.germ.coreRoot x.1.1 j) p := by
      change AnalyticAt ℝ
        ((fun q ↦ source.germ.coreRoot q j) ∘
          fun x : TwoRestartPassive r × ℝ ↦ x.1.1) p
      exact (source.coreRoot_analyticAt j).comp
        (f := fun x : TwoRestartPassive r × ℝ ↦ x.1.1) hq
    exact hxi.sub hj
  unfold twoRestartPhasePWeight scalarHopfPhaseWeightP
  exact ((hxi.sub ha).mul hQeval).div hdelta
    (source.core_delta_derivative_ne_zero source.parameter_mem i)

/-- The visible defect is analytic at the retained zero-scale point. -/
theorem twoRestartCurrentVisibleWeightDefect_analyticAt_base
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    AnalyticAt ℝ
      (twoRestartCurrentVisibleWeightDefect configuration)
      ((configuration.source.parameter,
        configuration.source.germ.equilibrium
          configuration.source.restart_ge_two
          configuration.source.parameter), 0) := by
  let source := configuration.source
  let p : TwoRestartPassive r × ℝ :=
    ((source.parameter,
      source.germ.equilibrium source.restart_ge_two source.parameter), 0)
  have hw := twoRestartCurrentRealScaledInputWeight_analyticAt_base
    configuration
  let proj : (Fin (r + 4) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ)
      (spectralCoreSpectrumIndex (0 : Fin (r + 2)))
  have hpivot : AnalyticAt ℝ
      (fun x : TwoRestartPassive r × ℝ ↦
        twoRestartCurrentRealScaledInputWeight configuration x
          (spectralCoreSpectrumIndex (0 : Fin (r + 2)))) p := by
    change AnalyticAt ℝ
      (proj ∘ twoRestartCurrentRealScaledInputWeight configuration) p
    exact (proj.analyticAt _).comp (by simpa only [p, source] using hw)
  exact hpivot.sub (by
    simpa only [p, source] using
      twoRestartPhasePVisible_joint_analyticAt_base source)

private theorem twoRestartPhaseQWeight_passive_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦
        scalarHopfPhaseWeightQ source.P source.germ.coreRoot qz.1
          (scalarHopfStateA qz.2))
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let p : TwoRestartPassive r := (source.parameter, z₀)
  have hq : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦ qz.1) p := analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦ scalarHopfStateA qz.2) p := by
    let proj : TwoRestartState r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 3))
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hlam (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦
        source.germ.coreRoot qz.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.coreRoot q i) ∘
        fun qz : TwoRestartPassive r ↦ qz.1) p
    exact (source.coreRoot_analyticAt i).comp
      (f := fun qz : TwoRestartPassive r ↦ qz.1) hq
  have hP (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦
        (source.P qz.1).eval (source.germ.coreRoot qz.1 i)) p := by
    exact (source.evalP_analyticAt (source.germ.coreRoot source.parameter i)
      ).comp_of_eq (hq.prod (hlam i)) rfl
  have hdelta (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦
        (scalarHopfDelta source.germ.coreRoot qz.1).derivative.eval
          (source.germ.coreRoot qz.1 i)) p := by
    rw [show (fun qz : TwoRestartPassive r ↦
        (scalarHopfDelta source.germ.coreRoot qz.1).derivative.eval
          (source.germ.coreRoot qz.1 i)) =
      fun qz ↦ ∏ j ∈ (Finset.univ.erase i),
        (source.germ.coreRoot qz.1 i - source.germ.coreRoot qz.1 j) by
      funext qz
      simpa only [scalarHopfDelta, Lagrange.nodal, eval_prod, eval_sub,
        eval_X, eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq
          (R := ℝ) (s := (Finset.univ : Finset (Fin (r + 2))))
          (v := source.germ.coreRoot qz.1) (Finset.mem_univ i))]
    apply Finset.analyticAt_fun_prod
    intro j _
    exact (hlam i).sub (hlam j)
  apply AnalyticAt.pi
  intro i
  unfold scalarHopfPhaseWeightQ
  exact (((hlam i).sub ha).mul (hP i)).div (hdelta i)
    (source.core_delta_derivative_ne_zero source.parameter_mem i)

private theorem twoRestartPhaseCoefficientBase_passive_analyticAt_base
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦
        twoRestartPhaseCoefficientBase source qz.1
          (scalarHopfStateA qz.2))
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let p : TwoRestartPassive r := (source.parameter, z₀)
  have hq : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦ qz.1) p := analyticAt_fst
  have ha : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦ scalarHopfStateA qz.2) p := by
    let proj : TwoRestartState r →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin (r + 3))
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt _).comp analyticAt_snd
  have hcoeffAt (j : ℕ) : AnalyticAt ℝ
      (fun q ↦ (source.P q).coeff j) source.parameter := by
    apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation r j
      (fun t ↦ by
        have hcurve : AnalyticAt ℝ (fun q : ℝ ↦ (q, t)) source.parameter :=
          analyticAt_id.prod analyticAt_const
        change AnalyticAt ℝ
          (parameterizedPolynomialEval source.P ∘ fun q : ℝ ↦ (q, t))
            source.parameter
        exact (source.evalP_analyticAt t).comp
          (f := fun q : ℝ ↦ (q, t)) hcurve)
    filter_upwards [source.parameterDomain_mem_nhds] with q hq'
    exact (source.P_monic_on q hq').natDegree_eq.le
  have hcoeff : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦
        fun j : Fin r ↦ (source.P qz.1).coeff (j : ℕ)) p := by
    apply AnalyticAt.pi
    intro j
    change AnalyticAt ℝ
      ((fun q ↦ (source.P q).coeff (j : ℕ)) ∘
        fun qz : TwoRestartPassive r ↦ qz.1) p
    exact (hcoeffAt (j : ℕ)).comp
      (f := fun qz : TwoRestartPassive r ↦ qz.1) hq
  exact ha.prod hcoeff

/-- The defect vanishes throughout a neighborhood of the moving zero-scale
face, not merely at the retained point. -/
theorem twoRestartCurrentVisibleWeightDefect_face_eventually
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∀ᶠ qz in nhds
        (configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter),
      twoRestartCurrentVisibleWeightDefect configuration (qz, 0) = 0 := by
  let source := configuration.source
  let z₀ := source.germ.equilibrium source.restart_ge_two source.parameter
  let p : TwoRestartPassive r := (source.parameter, z₀)
  let phaseQ : TwoRestartPassive r → Fin (r + 2) → ℝ :=
    fun qz ↦ scalarHopfPhaseWeightQ source.P source.germ.coreRoot qz.1
      (scalarHopfStateA qz.2)
  have hq : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦ qz.1) p := analyticAt_fst
  have hlam (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦
        source.germ.coreRoot qz.1 i) p := by
    change AnalyticAt ℝ
      ((fun q ↦ source.germ.coreRoot q i) ∘
        fun qz : TwoRestartPassive r ↦ qz.1) p
    exact (source.coreRoot_analyticAt i).comp
      (f := fun qz : TwoRestartPassive r ↦ qz.1) hq
  have hphaseQ : AnalyticAt ℝ phaseQ p := by
    simpa only [phaseQ, p, z₀] using
      twoRestartPhaseQWeight_passive_analyticAt_base source
  have hphaseQCoord (i : Fin (r + 2)) : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦ phaseQ qz i) p := by
    let proj : (Fin (r + 2) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ phaseQ) p
    exact (proj.analyticAt _).comp hphaseQ
  have hdet : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦
        (finiteMomentGram r (source.germ.coreRoot qz.1)
          (phaseQ qz)).det) p :=
    analyticAt_finiteMomentGram_comp_det r
      (fun qz : TwoRestartPassive r ↦ source.germ.coreRoot qz.1)
      phaseQ hlam hphaseQCoord
  have eDet : ∀ᶠ qz in nhds p,
      (finiteMomentGram r (source.germ.coreRoot qz.1)
        (phaseQ qz)).det ≠ 0 := by
    apply hdet.continuousAt.eventually_ne
    simpa only [p, z₀, phaseQ, ScalarHopfLeadingGerm.equilibrium,
      scalarHopfStateA_stateJoin] using
      twoRestartPhasePartner_base_det_ne_zero source
  have hcoefficient :=
    twoRestartPhaseCoefficientBase_passive_analyticAt_base source
  have hpair : AnalyticAt ℝ
      (fun qz : TwoRestartPassive r ↦
        (qz.1, twoRestartPhaseCoefficientBase source qz.1
          (scalarHopfStateA qz.2))) p := by
    exact hq.prod (by simpa only [p, z₀] using hcoefficient)
  have eSource : ∀ᶠ qz in nhds p,
      (qz.1, twoRestartPhaseCoefficientBase source qz.1
          (scalarHopfStateA qz.2)) ∈
        (twoRestartPhaseCoordinateJointHomeomorph source
          configuration.phase_coprime).source := by
    exact hpair.continuousAt.eventually
      ((twoRestartPhaseCoordinateJointHomeomorph source
        configuration.phase_coprime).open_source.mem_nhds (by
          simpa only [p, z₀, ScalarHopfLeadingGerm.equilibrium,
            scalarHopfStateA_stateJoin] using
            twoRestartPhaseCoordinateJointBase_mem_source source
              configuration.phase_coprime))
  have eDomain : ∀ᶠ qz in nhds p, qz.1 ∈ source.parameterDomain :=
    hq.continuousAt.eventually source.parameterDomain_mem_nhds
  change ∀ᶠ qz in nhds p, _
  filter_upwards [eDomain, eDet, eSource] with qz hdomain hdet' hsource
  unfold twoRestartCurrentVisibleWeightDefect
    twoRestartCurrentRealScaledInputWeight
  rw [twoRestartCurrentRealPhysicalScaleState_zero,
    twoRestartCurrentIntrinsicChartToWeight_fixedSheet_visible
      source configuration.phase_coprime hdomain (by
        simpa only [phaseQ] using hdet') hsource]
  exact sub_self _

/-- The moving-face visible defect has an analytic factor of the real scale at the retained parameter-state base. -/
theorem twoRestartCurrentVisibleWeightDefect_exists_analytic_factor
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∃ quotient : TwoRestartPassive r × ℝ → ℝ,
      AnalyticAt ℝ quotient
        ((configuration.source.parameter,
          configuration.source.germ.equilibrium
            configuration.source.restart_ge_two
            configuration.source.parameter), 0) ∧
      ∀ᶠ x in nhds
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              configuration.source.parameter), 0),
        twoRestartCurrentVisibleWeightDefect configuration x =
          x.2 * quotient x := by
  exact exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero_at
    (twoRestartCurrentVisibleWeightDefect_analyticAt_base configuration)
    (twoRestartCurrentVisibleWeightDefect_face_eventually configuration)

/-- One parameter-state-scale ball controls the visible error by a uniform
constant times the physical scale. -/
theorem twoRestartCurrentVisibleWeightDefect_closedBall_bound
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall
          ((configuration.source.parameter,
            configuration.source.germ.equilibrium
              configuration.source.restart_ge_two
              configuration.source.parameter), 0) ρ,
        |twoRestartCurrentVisibleWeightDefect configuration x| ≤
          C * |x.2| := by
  exact exists_closedBall_abs_le_const_mul_last_of_analyticAt_face_zero
    (twoRestartCurrentVisibleWeightDefect_analyticAt_base configuration)
    (twoRestartCurrentVisibleWeightDefect_face_eventually configuration)

end

end ProofProject

module

public import RestartedCG.SourceWeightedExpansionStatement
public import RestartedCG.WeightedJetsFromActualReturn
public import RestartedCG.QuadraticInsertionPreservesJet
public import RestartedCG.PureCoreQuadraticJet
public import RestartedCG.ExternalMassDirectionalJet
public import RestartedCG.GenericWeightedReturnCompactDomain

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem sourceWeightedExpansion : SourceWeightedExpansion := by
  intro s hs Δ η c P Q F M K iU g raw hK hLocal
  apply genericWeightedReturnCompactDomain s raw g K hK
  intro y₀ hy₀
  let Y := ℝ × GenericWeightedState s
  let E := GenericWeightedPoint s
  let p (y : Y) : RawCoreChart s := ((y.1,y.2.1),0)
  let base : E := (y₀,0)
  let core (x : E) : RawCoreChart s := ((x.1.1,x.1.2.1),x.2 • x.1.2.2.1)
  let input (x : E × ℝ) : RawRestartInput s := (core x.1,x.2 • x.1.1.2.2.2)
  let F₁ (x : E × ℝ) := F (input x)
  let M₁ (x : E × ℝ) := M (input x)
  obtain ⟨RA,RB,hF,hM,hRA,hRB,hPure,hMass,hJet⟩ := hLocal y₀ hy₀
  let pure (x : E) : ℝ × (Fin s → ℝ) :=
    (x.1.2.2.1 iU * RA (core x),(x.1.2.2.1 iU)^2 • RB (core x))
  let scale (x : E) := (x,x.2^2)
  have hCore : AnalyticAt ℝ core base :=
    ((analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst))).prod
      (analyticAt_snd.smul (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))))
  have hCore₀ : core base = p y₀ := by simp [core,p,base]
  have hFst : AnalyticAt ℝ (Prod.fst : E × ℝ → E) (base,(0 : ℝ)) := analyticAt_fst
  have hInput : AnalyticAt ℝ input (base,0) :=
    (hCore.comp_of_eq hFst rfl).prod
      (analyticAt_snd.smul (analyticAt_snd.comp (analyticAt_snd.comp
        (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)))))
  have hInput₀ : input (base,0) = (p y₀,0) := by simp [input,hCore₀]
  have hF₁ : AnalyticAt ℝ F₁ (base,0) := hF.comp_of_eq hInput hInput₀
  have hM₁ : AnalyticAt ℝ M₁ (base,0) := hM.comp_of_eq hInput hInput₀
  have hU : AnalyticAt ℝ (fun x : E ↦ x.1.2.2.1 iU) base :=
    (analyticAt_pi_iff.mp
      (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))) iU
  have hPureAn : AnalyticAt ℝ pure base :=
    (hU.mul (hRA.comp_of_eq hCore hCore₀)).prod
      ((hU.pow 2).smul (hRB.comp_of_eq hCore hCore₀))
  have hPullPure : ∀ᶠ x in 𝓝 base, (F₁ (x,0)).1 = x.1.2.1+x.2*(pure x).1 ∧
    (F₁ (x,0)).2.1 = x.2 • x.1.2.2.1+x.2^2 • (pure x).2 := by
    filter_upwards [hCore.continuousAt.eventually (show ∀ᶠ x in 𝓝 (core base), _ from
      by rw [hCore₀]; exact hPure)] with x hx
    have hZ : input (x,0) = (core x,0) := by simp [input]
    simp only [F₁,hZ,pure]
    constructor
    · rw [hx.1]
      dsimp only [core,Pi.smul_apply,smul_eq_mul]
      ring
    · rw [hx.2]
      funext j
      simp only [core,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
  have hPullM : ∀ᶠ x in 𝓝 (base,(0 : ℝ)), ∀ h,
      (F₁ x).2.2 h = x.2*x.1.1.2.2.2 h*M₁ x h := by
    filter_upwards [hInput.continuousAt.eventually (show ∀ᶠ x in 𝓝 (input (base,0)), _ from
      hInput₀.symm ▸ hMass)] with x hx h
    exact hx h
  have hZeroInput (y : Y) : input ((y,0),0) = (p y,0) := by simp [input,core,p]
  have hZero : ∀ᶠ y in 𝓝 y₀, ∀ h, M₁ ((y,0),0) h = 1 := by
    filter_upwards [hJet] with y hy h
    exact (congrArg (fun z ↦ M z h) (hZeroInput y)).trans (hy.2.2 h).1
  obtain ⟨g₀,_,hGjets,hEstimate⟩ := weightedJetsFromActualReturn s y₀.1 y₀.2 F₁ pure M₁
    hF₁ hPureAn hM₁ hPullPure hPullM hZero
  have hp : ContinuousAt p y₀ := (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd)).prodMk continuous_const |>.continuousAt
  have hpE : ContinuousAt (fun y : Y ↦ (p y,(0 : Fin 2 → ℝ))) y₀ :=
    hp.prodMk continuousAt_const
  obtain ⟨O,hO,hOpen,hMem⟩ := eventually_nhds_iff.mp hPure
  have hPO : ∀ᶠ y in 𝓝 y₀, p y ∈ O := hp.eventually (hOpen.mem_nhds hMem)
  have hRBnear := hp.eventually hRB.eventually_analyticAt
  have hFnear := hpE.eventually hF.eventually_analyticAt
  have hMnear := hpE.eventually hM.eventually_analyticAt
  have hField : g₀ =ᶠ[𝓝 y₀] g := by
    filter_upwards [hGjets,hJet,hPO,hRBnear,hFnear,hMnear] with y hy hsrc hpo hban hfan hman
    let B := y.2.2.1
    let e := y.2.2.2
    let u := B iU
    let q := y.1
    let a := y.2.1
    let normal (t : ℝ) : RawCoreChart s := ((q,a),fun j ↦ if j = iU then t else 0)
    have hNormalZero : normal 0 = p y := by
      apply Prod.ext
      · rfl
      · funext j
        by_cases hj : j = iU <;> simp [normal,p,hj]
    have hNormal : AnalyticAt ℝ normal 0 := analyticAt_const.prod
      (analyticAt_pi_iff.mpr fun j ↦ by
        by_cases hj : j = iU
        · simp only [if_pos hj]
          exact analyticAt_id
        · simpa [hj] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0))
    have hNormalLocal : ∀ᶠ t in 𝓝 (0 : ℝ), normal t ∈ O :=
      hNormal.continuousAt.eventually (hNormalZero.symm ▸ hOpen.mem_nhds hpo)
    have hCoeff (j : Fin s) : weightedPureCoefficient s iU F q a j = RB (p y) j := by
      let R (t : ℝ) := RB (normal t) j
      have hR : AnalyticAt ℝ R 0 := (analyticAt_pi_iff.mp (hban.comp_of_eq hNormal hNormalZero)) j
      have hEq : ∀ᶠ t in 𝓝 (0 : ℝ), weightedPureNormal s iU F q a t j =
          0 + (if j = iU then 1 else 0)*t + t^2*R t := by
        filter_upwards [hNormalLocal] with t ht
        have hh := congrFun (hO (normal t) ht).2 j
        change (F (normal t,0)).2.1 j = (normal t).2 j + ((normal t).2 iU)^2*RB (normal t) j at hh
        have htU : (normal t).2 iU = t := by simp [normal]
        rw [htU] at hh
        by_cases hj : j = iU <;>
          simpa [weightedPureNormal,normal,R,hj,Pi.smul_apply,smul_eq_mul] using hh
      have h := pureCoreQuadraticJet (fun t ↦ weightedPureNormal s iU F q a t j) R 0
        (if j = iU then 1 else 0) hR hEq
      change deriv (deriv (fun t ↦ weightedPureNormal s iU F q a t j)) 0/2 = _
      rw [h.deriv]
      change 2*RB (normal 0) j/2 = _
      rw [hNormalZero]
      ring
    let col (k : Fin 2) (j : Fin s) := if j.val = 0 then externalFactorSlope
      (P (q,a)) (Q (q,a)) (η q k) a else deriv (fun t ↦ weightedExternalAxis s F q a k t j) 0
    have hDirection (j : Fin s) : HasDerivAt (fun r ↦ (F₁ ((y,0),r)).2.1 j)
        (∑ k, e k*col k j) 0 := by
      let f (z : Fin 2 → ℝ) := (F (p y,z)).2.1 j
      have hAna : AnalyticAt ℝ f 0 :=
        (analyticAt_pi_iff.mp (analyticAt_fst.comp (analyticAt_snd.comp
          (hfan.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)))) j
      have hAxis (k : Fin 2) : AnalyticAt ℝ (fun t ↦ f (fun h ↦ if h = k then t else 0)) 0 := by
        have hl : AnalyticAt ℝ (fun t : ℝ ↦ fun h : Fin 2 ↦ if h = k then t else 0) 0 :=
          analyticAt_pi_iff.mpr fun h ↦ by
            by_cases hh : h = k
            · simp only [if_pos hh]
              exact analyticAt_id
            · simpa [hh] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0)
        exact hAna.comp_of_eq hl (by ext h; by_cases hh : h = k <;> simp [hh])
      have hCol (k : Fin 2) : HasDerivAt (fun t ↦ f (fun h ↦ if h = k then t else 0)) (col k j) 0 := by
        by_cases hj : j.val = 0
        · have hji : j = iU := Fin.ext hj
          subst j
          change HasDerivAt (fun t ↦ weightedExternalAxis s F q a k t iU)
            (externalFactorSlope (P (q,a)) (Q (q,a)) (η q k) a) 0
          exact hsrc.2.1 k
        · unfold col
          rw [if_neg hj]
          change HasDerivAt (fun t ↦ f (fun h ↦ if h = k then t else 0))
            (deriv (fun t ↦ f (fun h ↦ if h = k then t else 0)) 0) 0
          exact (hAxis k).differentiableAt.hasDerivAt
      have hh := externalMassDirectionalJet f (fun k ↦ col k j) e hAna.differentiableAt hCol
      change HasDerivAt (fun r ↦ (F (core (y,0),r • e)).2.1 j) _ 0
      rw [show core (y,0) = p y by simp [core,p]]
      exact hh
    have hMultiplier (h : Fin 2) :
        HasDerivAt (fun t ↦ M₁ (scale (y,t)) h)
          (weightedLogNormal (Δ q) (c q) a (η q h)*u +
            weightedLogTangential s hs (Δ q) (c q) (η q h) B) 0 := by
      let path (r : ℝ × ℝ) : RawRestartInput s := (((q,a),r.1 • B),r.2 • e)
      have hPath : AnalyticAt ℝ path (0,0) :=
        (analyticAt_const.prod (analyticAt_fst.smul analyticAt_const)).prod
          (analyticAt_snd.smul analyticAt_const)
      have hPath₀ : path (0,0) = (p y,0) := by simp [path,p,q,a]
      have hMan : AnalyticAt ℝ (fun r ↦ M (path r) h) (0,0) :=
        (analyticAt_pi_iff.mp (hman.comp_of_eq hPath hPath₀)) h
      have hh := quadraticInsertionPreservesJet (fun r ↦ M (path r) h) _ hMan
        (by simpa only [path,zero_smul] using (hsrc.2.2 h).2)
      exact hh
    have hpure (j : Fin s) : (pure (y,0)).2 j = u^2*RB (p y) j := by
      simp [pure,core,p,u,B,Pi.smul_apply,smul_eq_mul]
    change g₀ y = g y
    apply Prod.ext
    · rw [hy.1]
      change u * RA (core (y,0)) = _
      have hC : core (y,0) = p y := by simp [core,p]
      rw [hC,hsrc.1]
      simp [g,sourceWeightedRestartField,u,B,iU,mul_comm]
    · apply Prod.ext
      · funext j
        have heq := (hy.2.1 j).unique (hDirection j)
        change (g₀ y).2.1 j = weightedPureCoefficient s iU F q a j*u^2 + ∑ k, e k*col k j
        rw [hCoeff]
        rw [hpure] at heq
        linarith only [heq]
      · funext h
        obtain ⟨md,hmd,hgmd⟩ := hy.2.2 h
        rw [hmd.unique (hMultiplier h)] at hgmd
        exact hgmd
  obtain ⟨ρ,C,N,hρ,hC,hN,hEstimate⟩ := hEstimate
  obtain ⟨δ,hδ,hEqOn⟩ := Metric.eventually_nhds_iff_ball.mp hField
  let r := min ρ (δ/2)
  have hr : 0 < r := lt_min hρ (by positivity)
  refine ⟨r,C,N,hr,hC,hN,?_⟩
  intro n hn y hy
  have hyl : y ∈ Metric.closedBall y₀ ρ := Metric.closedBall_subset_closedBall (min_le_left _ _) hy
  have hyOpen : y ∈ Metric.ball y₀ δ :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt
      ((min_le_right _ _).trans_lt (by linarith)))
  obtain ⟨han,hval,hder⟩ := hEstimate n hn y hyl
  have hRaw : raw = F₁ ∘ scale := rfl
  have hAgree : genericWeightedDefect s (F₁ ∘ scale) g₀ n =ᶠ[𝓝 y]
      genericWeightedDefect s raw g n := by
    have hBall : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball y₀ δ := Metric.isOpen_ball.mem_nhds hyOpen
    filter_upwards [hBall] with z hz
    simp only [hRaw,genericWeightedDefect,genericWeightedLeading,hEqOn z hz]
  have hD : fderiv ℝ (genericWeightedDefect s (F₁ ∘ scale) g₀ n) y =
      fderiv ℝ (genericWeightedDefect s raw g n) y := hAgree.fderiv_eq
  exact ⟨han.congr hAgree, hAgree.self_of_nhds ▸ hval, hD ▸ hder⟩

end RestartedCG

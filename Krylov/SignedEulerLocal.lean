module

public import RestartedCG.BareRawLocalSourceDataStatement
public import RestartedCG.BareRawChartFromFamily
public import RestartedCG.BarePureCoreReturnRemainders
public import RestartedCG.BareAffineMultiplierJet
public import RestartedCG.BareExternalColumnAtCycle

/-! Signed variant of RestartedCG.BareRawLocalSourceData from forsythe-restarted-cg. The two Gram determinants and positive cycle energy suffice for each differentiated return identity. -/
@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- Local coefficients of the return in the unscaled chart of a regular core family. -/
def SignedLocalSourceData : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (y₀ : ℝ × GenericWeightedState s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → ℝ[X])
    (w : RawCoreChart s → Fin (s+2) → ℝ),
    let p₀ : RawCoreChart s := ((y₀.1,y₀.2.1),0)
    let p (y : ℝ × GenericWeightedState s) : RawCoreChart s := ((y.1,y.2.1),0)
    let iU : Fin s := ⟨0,by omega⟩
    let Δ (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
    let w₁ (x : RawCoreChart s) := generalMonicSquaredWeightMap s (ξ x.1.1) (w x)
    let P (x : RawCoreChart s) := canonicalMonicPolynomial s (ξ x.1.1) (w x)
    let Q (x : RawCoreChart s) := canonicalMonicPolynomial s (ξ x.1.1) (w₁ x)
    let cRaw := bareRawFactorC s hs c
    let hRaw := bareRawFactorH s hs H
    let F := bareRawRestart s hs ξ η c H w
    let M := bareRawRestartMultiplier s ξ η w
    (∀ i, AnalyticAt ℝ (fun q ↦ ξ q i) y₀.1) → (∀ h, AnalyticAt ℝ (fun q ↦ η q h) y₀.1) →
    AnalyticAt ℝ c y₀.1 → SpectralPolynomialCoeffAnalyticAt H y₀.1 →
    AnalyticAt ℝ w p₀ →
    (∀ᶠ x in 𝓝 p₀,
        (∑ i,w x i) = 1 ∧
        (finiteMomentGram s (ξ x.1.1) (w x)).det ≠ 0 ∧
        (finiteMomentGram s (ξ x.1.1) (w₁ x)).det ≠ 0 ∧
        P x * Q x = bareCoreFactorProduct s (ξ x.1.1) x.1.2 (x.2 iU) (cRaw x) (hRaw x) ∧
        bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x.1.1) (w x) =
          bareCoreFactorState s x.1.2 (x.2 iU) (cRaw x) (hRaw x)) →
    (∀ᶠ y in 𝓝 y₀, Function.Injective (ξ y.1) ∧ 0 < c y.1 ∧
       (∀ i, ξ y.1 i ≠ y.2.1) ∧ (∀ i h, ξ y.1 i ≠ η y.1 h) ∧ (∀ h, η y.1 h ≠ y.2.1) ∧
       (P (p y)).eval y.2.1 ≠ 0 ∧ (Q (p y)).eval y.2.1 ≠ 0 ∧
       (∀ h, (C (c y.1) + Δ y.1*H y.1).eval (η y.1 h) = -c y.1)) →
    SourceWeightedLocalData s hs Δ η c (fun qa ↦ P (qa,0)) (fun qa ↦ Q (qa,0)) F M y₀

private theorem canonicalSecondEnergyCoordinate (s : ℕ) (hs : 4 ≤ s) (ξ w : Fin (s+2) → ℝ)
    (hξ : Function.Injective ξ)
    (hG : (finiteMomentGram s ξ w).det ≠ 0)
    (hG₁ : (finiteMomentGram s ξ (generalMonicSquaredWeightMap s ξ w)).det ≠ 0)
    (hE : 0 < canonicalMonicEnergy s ξ w)
    (hE₁ : 0 < canonicalMonicEnergy s ξ (generalMonicSquaredWeightMap s ξ w)) :
    (bareCoreFactorCoordinates s (by omega : 2 ≤ s) ξ w).2 ⟨1,by omega⟩ =
      canonicalMonicEnergy s ξ (generalMonicSquaredWeightMap s ξ w) := by
  let w₁ := generalMonicSquaredWeightMap s ξ w
  let P := canonicalMonicPolynomial s ξ w
  let Q := canonicalMonicPolynomial s ξ w₁
  let a := bareCoreRecoveryRoot s ξ w
  let a₁ := bareCoreRecoveryRoot s ξ w₁
  let E := canonicalMonicEnergy s ξ w
  let E₁ := canonicalMonicEnergy s ξ w₁
  have hMom₀ := bareCoreCanonicalMoment s ξ w (by omega) hξ hG hE
  have hMom₁ := bareCoreCanonicalMoment s ξ w₁ (by omega) hξ hG₁ hE₁
  have hStep (i : Fin (s+2)) : w₁ i = w i*(P.eval (ξ i))^2/E := rfl
  have h := (genericCoreDivision s ξ w w₁ P Q a a₁ E E₁ hs hξ
      (generalMonicPolynomial_isMonicOfDegree (by omega) _)
      (generalMonicPolynomial_isMonicOfDegree (by omega) _)
      hE hE₁ hMom₀ hStep hMom₁).1
  simp only [bareCoreFactorCoordinates,twoRestartPhaseFactorCoordinates_one,
    twoRestartPhaseFactorC,twoRestartPhaseFactorRemainder,
    twoRestartPhaseFactorProduct]
  change (((X - C a)*P*Q) %ₘ Lagrange.nodal Finset.univ ξ).coeff 1 = E₁
  rw [h]
  simp [mul_sub]

theorem signedLocalSourceData : SignedLocalSourceData := by
  intro s hs y₀ ξ η c H w p₀ p iU Δ w₁ P Q cRaw hRaw F M hξ hη hc hH hw hInv hGeometry
  let E := RawCoreChart s
  let Y := ℝ × GenericWeightedState s
  let q (x : E) := x.1.1
  let a (x : E) := x.1.2
  let iC : Fin s := ⟨1,by omega⟩
  have hq : AnalyticAt ℝ q p₀ := analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ a p₀ := analyticAt_snd.comp analyticAt_fst
  have hp : ContinuousAt p y₀ := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    continuous_const |>.continuousAt
  have hξq (i : Fin (s+2)) : AnalyticAt ℝ (fun x : E ↦ ξ (q x) i) p₀ := (hξ i).comp_of_eq hq rfl
  have hηq (h : Fin 2) : AnalyticAt ℝ (fun x : E ↦ η (q x) h) p₀ := (hη h).comp_of_eq hq rfl
  have hFaceProd : ∀ᶠ y in 𝓝 y₀, P (p y)*Q (p y) = C (c y.1)+Δ y.1*H y.1 := by
    filter_upwards [hp.eventually hInv] with y hy
    have h := hy.2.2.2.1
    change P (p y)*Q (p y) = bareCoreFactorProduct s (ξ y.1) y.2.1 0 (cRaw (p y)) (hRaw (p y)) at h
    simpa [bareCoreFactorProduct,cRaw,hRaw,bareRawFactorC,bareRawFactorH,p,Δ,
      twoRestartLowerVariationPolynomial] using h
  have hCore : ∀ᶠ y in 𝓝 y₀, ∀ i, (P (p y)).eval (ξ y.1 i)*(Q (p y)).eval (ξ y.1 i) = c y.1 := by
    filter_upwards [hFaceProd] with y hy i
    have h := congrArg (fun B : ℝ[X] ↦ B.eval (ξ y.1 i)) hy
    have hZero : (Δ y.1).eval (ξ y.1 i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    simpa only [eval_mul,eval_add,eval_C,hZero,zero_mul,add_zero] using h
  have hExt : ∀ᶠ y in 𝓝 y₀, ∀ h, (P (p y)).eval (η y.1 h)*(Q (p y)).eval (η y.1 h) = -c y.1 := by
    filter_upwards [hFaceProd,hGeometry] with y hp hg h
    rw [← eval_mul,hp]
    exact hg.2.2.2.2.2.2.2 h
  obtain ⟨hMass,hG,hG₁,_,_⟩ := hInv.self_of_nhds
  obtain ⟨hDistinct,hPos,_,_,_,_,_,_⟩ := hGeometry.self_of_nhds
  have hCore₀ := hCore.self_of_nhds
  have hExt₀ := hExt.self_of_nhds
  obtain ⟨hE,hE₁,_⟩ := bareCoreTwoCycle s (ξ y₀.1) (w p₀) (c y₀.1)
    (by omega) hPos.ne' hMass hG hG₁ hCore₀
  have hPr : AnalyticAt ℝ (Prod.fst : RawRestartInput s → E) (p₀,0) := analyticAt_fst
  obtain ⟨hGmap,_,hMmap⟩ := bareFullReturnAnalyticAtCore (RawRestartInput s) s (by omega)
    (fun x ↦ ξ (q x.1)) (w ∘ Prod.fst) (fun x ↦ η (q x.1)) Prod.snd (p₀,0) (c y₀.1)
    (fun i ↦ (hξq i).comp_of_eq hPr rfl)
    (analyticAt_pi_iff.mp (hw.comp_of_eq hPr rfl))
    (fun h ↦ (hηq h).comp_of_eq hPr rfl) (analyticAt_pi_iff.mp analyticAt_snd)
    rfl hMass hPos.ne' hG hG₁ hCore₀ hExt₀
  have hBaseline : AnalyticAt ℝ (bareRawBaseline s c H) y₀.1 := analyticAt_pi_iff.mpr fun j ↦ by
    unfold bareRawBaseline bareCoreFactorState
    by_cases h0 : j.val = 0
    · simp only [h0,if_pos]
      exact analyticAt_const
    by_cases h1 : j.val = 1
    · simpa only [if_neg h0,if_pos h1] using hc
    · simpa only [if_neg h0,if_neg h1] using hH (j.val-2)
  have hFAn : AnalyticAt ℝ F (p₀,0) :=
    (analyticAt_fst.comp (analyticAt_fst.comp hGmap)).prod
      (((analyticAt_snd.comp (analyticAt_fst.comp hGmap)).sub
        (hBaseline.comp_of_eq (hq.comp_of_eq hPr rfl) rfl)).prod (analyticAt_snd.comp hGmap))
  have hMAn : AnalyticAt ℝ M (p₀,0) := analyticAt_pi_iff.mpr fun h ↦ (hMmap h).1
  let C₁ (x : E) := canonicalMonicEnergy s (ξ (q x)) (w₁ x)
  have hEne : canonicalMonicEnergy s (ξ y₀.1) (w p₀) ≠ 0 := hE.symm ▸ hPos.ne'
  have hE₁ne : C₁ p₀ ≠ 0 := by
    rw [show C₁ p₀ = c y₀.1 from hE₁]
    exact hPos.ne'
  obtain ⟨_,hw₁⟩ := bareMonicEnergyAndWeightAnalytic s (ξ ∘ q) w p₀ hξq (analyticAt_pi_iff.mp hw) hG hEne
  obtain ⟨hC₁,_⟩ := bareMonicEnergyAndWeightAnalytic s (ξ ∘ q) w₁ p₀ hξq (analyticAt_pi_iff.mp hw₁) hG₁ hE₁ne
  have hΔFam : SpectralPolynomialCoeffAnalyticAt (fun x : E ↦ Δ (q x)) p₀ :=
    fun j ↦ analyticAt_coeff_prod_X_sub_C hξq j
  have hDeg : ∀ᶠ x : E in 𝓝 p₀, (Δ (q x)).natDegree < s+3 :=
    Filter.Eventually.of_forall fun x ↦ by simp [Δ] <;> omega
  have hΔEval := hΔFam.eval hDeg ha
  obtain ⟨R₀,RB,hR₀,hRB,hPure⟩ :=
    barePureCoreReturnRemainders E s hs (ξ ∘ q) w (η ∘ q) p₀ (c y₀.1)
      hξq (analyticAt_pi_iff.mp hw) hDistinct hMass hPos hG hG₁ hCore₀
  let RA (x : E) := 2*(Δ (q x)).eval (a x)/C₁ x+x.2 iU*R₀ x
  have hRA : AnalyticAt ℝ RA p₀ :=
    (((analyticAt_const.mul hΔEval).div hC₁ hE₁ne).add
      (((analyticAt_pi_iff.mp analyticAt_snd) iU).mul hR₀))
  refine ⟨RA,RB,hFAn,hMAn,hRA,hRB,?_,?_,?_⟩
  · filter_upwards [hPure,hInv] with x hx hi
    let chart := bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ (q x)) (w x)
    let G := bareFullFactorReturn s (by omega : 2 ≤ s) (ξ (q x)) (w x) (η (q x)) 0
    change G.1.1 = chart.1 + 2*chart.2 iU*(Δ (q x)).eval chart.1/C₁ x + (chart.2 iU)^2*R₀ x ∧
      G.1.2 = chart.2+(chart.2 iU)^2 • RB x ∧ G.2 = 0 at hx
    have hZ : chart = bareCoreFactorState s (a x) (x.2 iU) (cRaw x) (hRaw x) := hi.2.2.2.2
    rw [hZ] at hx
    have hAff : (bareCoreFactorState s (a x) (x.2 iU) (cRaw x) (hRaw x)).2 =
        bareRawBaseline s c H (q x)+x.2 := bareRawAffineFactorState s hs c H x
    constructor
    · change G.1.1 = _
      rw [hx.1]
      change a x+2*x.2 iU*(Δ (q x)).eval (a x)/C₁ x+(x.2 iU)^2*R₀ x = _
      dsimp only [RA,a]
      ring
    · change G.1.2-bareRawBaseline s c H (q x) = _
      rw [hx.2.1,hAff]
      funext j
      have hBaselineU : bareRawBaseline s c H (q x) iU = 0 := rfl
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hBaselineU,zero_add]
      ring
  · exact Filter.Eventually.of_forall fun x h ↦ bareExternalMassMultiplier_identity s (by omega)
      (ξ (q x.1)) (w x.1) (η (q x.1)) x.2 h
  · obtain ⟨O,hO,hOn,hO₀⟩ := eventually_nhds_iff.mp hInv
    have hPO := hp.eventually (hOn.mem_nhds hO₀)
    have hWnear := hp.eventually hw.eventually_analyticAt
    filter_upwards [hPO,hWnear,hGeometry,hCore,hExt] with y hpo hWan hGeom hcy hNeut
    obtain ⟨hinj,hcpos,haξ,hηξ,hηa,hPa,hQa,_⟩ := hGeom
    obtain ⟨hm,hg,hg₁,hprod,hcoord⟩ := hO (p y) hpo
    have hFaceC : cRaw (p y) = c y.1 := by simp [cRaw,bareRawFactorC,p]
    have hFaceH : hRaw (p y) = H y.1 := by
      simp [hRaw,bareRawFactorH,p,twoRestartLowerVariationPolynomial]
    have hcoord' : bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ y.1) (w (p y)) =
        bareCoreFactorState s y.2.1 0 (c y.1) (H y.1) := by
      rw [hFaceC,hFaceH] at hcoord
      exact hcoord
    obtain ⟨he₀,he₁,_⟩ := bareCoreTwoCycle s (ξ y.1) (w (p y)) (c y.1) (by omega)
      hcpos.ne' hm hg hg₁ hcy
    refine ⟨?_,?_,?_⟩
    · change 2*(Δ y.1).eval y.2.1/C₁ (p y) + 0*R₀ (p y) = _
      rw [show C₁ (p y) = c y.1 from he₁,zero_mul,add_zero]
    · intro g
      have hDeriv := bareExternalColumnAtCycle s hs (ξ y.1) (w (p y)) (η y.1) g y.2.1 (c y.1) (H y.1)
        hinj hcpos hm hg hg₁ haξ (fun i ↦ hηξ i g) (hηa g) hPa hQa hcy hNeut hcoord'
      let G (t : ℝ) := bareFullFactorReturn s (by omega : 2 ≤ s) (ξ y.1) (w (p y)) (η y.1)
        (fun h ↦ if h = g then t else 0)
      have hLine : (fun t ↦ weightedExternalAxis s F y.1 y.2.1 g t iU) = fun t ↦ (G t).1.2 iU := by
        funext t
        change (G t).1.2 iU - bareRawBaseline s c H y.1 iU = _
        have hz : bareRawBaseline s c H y.1 iU = 0 := rfl
        rw [hz,sub_zero]
      rw [hLine]
      exact hDeriv
    · intro h
      have hM0 : M (p y,0) h = 1 := by
        change bareExternalMassMultiplier s (ξ y.1) (w (p y)) (η y.1) 0 h = _
        rw [bareExternalMassMultiplier_zero]
        change (((P (p y)).eval (η y.1 h))*((Q (p y)).eval (η y.1 h)))^2 /
          (canonicalMonicEnergy s (ξ y.1) (w (p y))*canonicalMonicEnergy s (ξ y.1) (w₁ (p y))) = _
        rw [hNeut h,he₀,he₁,neg_sq,sq,div_self (mul_ne_zero hcpos.ne' hcpos.ne')]
      refine ⟨hM0,?_⟩
      let B := y.2.2.1
      let axis (t : ℝ) : E := ((y.1,y.2.1),t • B)
      have hAxis₀ : axis 0 = p y := by simp [axis,p]
      have hAxis : AnalyticAt ℝ axis 0 := analyticAt_const.prod (analyticAt_id.smul analyticAt_const)
      have hWave : AnalyticAt ℝ (w ∘ axis) 0 := hWan.comp_of_eq hAxis hAxis₀
      have hAxisO : ∀ᶠ t in 𝓝 (0 : ℝ), axis t ∈ O :=
        hAxis.continuousAt.eventually (hAxis₀.symm ▸ hOn.mem_nhds hpo)
      have hAxisGram : (finiteMomentGram s (ξ y.1) (w (axis 0))).det ≠ 0 := by
        rw [hAxis₀]
        exact hg
      have hAxisE : canonicalMonicEnergy s (ξ y.1) (w (axis 0)) = c y.1 := by
        rw [hAxis₀]
        exact he₀
      have hAxisEne : canonicalMonicEnergy s (ξ y.1) (w (axis 0)) ≠ 0 := hAxisE.symm ▸ hcpos.ne'
      have hAxisNeg : (P (axis 0)).eval (η y.1 h)*(Q (axis 0)).eval (η y.1 h) = -c y.1 := by
        rw [hAxis₀]
        exact hNeut h
      obtain ⟨hEnergy,hStepAxis⟩ := bareMonicEnergyAndWeightAnalytic s (fun _ : ℝ ↦ ξ y.1) (w ∘ axis) 0
        (fun _ ↦ analyticAt_const) (analyticAt_pi_iff.mp hWave) hAxisGram hAxisEne
      have hAxisGram₁ : (finiteMomentGram s (ξ y.1) (w₁ (axis 0))).det ≠ 0 := by
        rw [hAxis₀]
        exact hg₁
      have hAxisE₁ : canonicalMonicEnergy s (ξ y.1) (w₁ (axis 0)) = c y.1 := by
        rw [hAxis₀]
        exact he₁
      have hAxisE₁ne : canonicalMonicEnergy s (ξ y.1) (w₁ (axis 0)) ≠ 0 := hAxisE₁.symm ▸ hcpos.ne'
      obtain ⟨hEnergy₁,_⟩ := bareMonicEnergyAndWeightAnalytic s (fun _ : ℝ ↦ ξ y.1) (w₁ ∘ axis) 0
        (fun _ ↦ analyticAt_const) (analyticAt_pi_iff.mp hStepAxis) hAxisGram₁ hAxisE₁ne
      have hAxisPos : 0 < canonicalMonicEnergy s (ξ y.1) (w (axis 0)) := by
        rw [hAxisE]
        exact hcpos
      have hAxisPos₁ : 0 < canonicalMonicEnergy s (ξ y.1) (w₁ (axis 0)) := by
        rw [hAxisE₁]
        exact hcpos
      have hEn : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < canonicalMonicEnergy s (ξ y.1) (w (axis t)) :=
        hEnergy.continuousAt.eventually (lt_mem_nhds hAxisPos)
      have hEn₁ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < canonicalMonicEnergy s (ξ y.1) (w₁ (axis t)) :=
        hEnergy₁.continuousAt.eventually (lt_mem_nhds hAxisPos₁)
      exact (bareAffineMultiplierJet s hs (ξ y.1) (η y.1) h (w ∘ axis) y.2.1 (c y.1) (H y.1) B
        hcpos hWave hAxisE hAxisNeg (by
          filter_upwards [hAxisO,hEn,hEn₁] with t ht hEt hEt₁
          obtain ⟨hmT,hgT,hgT₁,hpT,hChartT⟩ := hO (axis t) ht
          refine ⟨hgT,hEt.ne',hmT,?_,?_⟩
          · have hC := canonicalSecondEnergyCoordinate s hs (ξ y.1) (w (axis t)) hinj hgT hgT₁ hEt hEt₁
            have hz := congrArg (fun z : ℝ × (Fin s → ℝ) ↦ z.2 iC) hChartT
            change (bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ y.1) (w (axis t))).2 iC =
              cRaw (axis t) at hz
            exact hC.symm.trans hz
          · have hHsubst : hRaw (axis t) = H y.1 +
              C t*twoRestartLowerVariationPolynomial (fun j : Fin (s-2) ↦ B ⟨j.val+2,by omega⟩) :=
              congrArg (H y.1 + ·) (bareRawPolynomialVariation_smul s hs t B)
            rw [hHsubst] at hpT
            exact hpT)).1

end RestartedCG

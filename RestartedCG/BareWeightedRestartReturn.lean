module

public import RestartedCG.BareWeightedRestartReturnStatement
public import RestartedCG.BareCoreInverseChart
public import RestartedCG.BareFullReturnAnalyticAtCore
public import RestartedCG.BarePureCoreReturnRemainders
public import RestartedCG.WeightedJetsFromActualReturn
public import RestartedCG.BareCoreFactorTargetAnalytic

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareWeightedRestartReturn : BareWeightedRestartReturn := by
  intro s hs q₀ z₀ ξ η Craw Hraw bstar P Q base iU q a U Δ T hξ hη hc hH hb hEncode
    hP hQ hPQ hT hInj hcPos hPe hWeight hNeg
  let E := GenericWeightedPoint s
  let Y := ℝ × GenericWeightedState s
  let y₀ : Y := (q₀,z₀)
  let face (y : Y) : E := (y,0)
  let u (x : E) := x.1.2.2.1 iU
  have hq : AnalyticAt ℝ q base := analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ a base := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hu : AnalyticAt ℝ u base := (analyticAt_pi_iff.mp
    (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)))) iU
  have hU : AnalyticAt ℝ U base := analyticAt_snd.mul hu
  have hξq (i : Fin (s+2)) : AnalyticAt ℝ (fun x ↦ ξ (q x) i) base := (hξ i).comp_of_eq hq rfl
  have hηq (h : Fin 2) : AnalyticAt ℝ (fun x ↦ η (q x) h) base := (hη h).comp_of_eq hq rfl
  have hFace : AnalyticAt ℝ face y₀ := analyticAt_id.prod analyticAt_const
  obtain ⟨D,DPlus,hD₀,hDPlus₀,_,_,hW,hInv,_⟩ :=
    bareCoreInverseChart E s hs (ξ ∘ q) a U Craw Hraw P Q base hξq ha hU hc hH
      (hEncode.mono fun _ h ↦ h.1) hP hQ hPQ hT hInj hcPos hPe hWeight
  let w (x : E) := bareCoreReconstructedWeights s (ξ (q x)) (a x) (D x)
  let step (x : E) := generalMonicSquaredWeightMap s (ξ (q x))
  let w₁ (x : E) := step x (w x)
  let κ (x : E) := canonicalMonicEnergy s (ξ (q x)) (w₁ x)
  let cp (x : E) := canonicalMonicPolynomial s (ξ (q x)) (w x)
  let cq (x : E) := canonicalMonicPolynomial s (ξ (q x)) (w₁ x)
  have hFaceProduct : ∀ᶠ y in 𝓝 y₀, cp (face y)*cq (face y) =
      C (Craw (face y)) + Δ y.1 * Hraw (face y) := by
    filter_upwards [hFace.continuousAt.eventually hInv] with y hy
    rw [show cp (face y) = D (face y) from hy.2.2.2.2.2.1,
        show cq (face y) = DPlus (face y) from hy.2.2.2.2.2.2.1,hy.1]
    simp [bareCoreFactorProduct,face,U,q,Δ]
  have hFaceCore : ∀ᶠ y in 𝓝 y₀, ∀ i, (cp (face y)).eval (ξ y.1 i) *
      (cq (face y)).eval (ξ y.1 i) = Craw (face y) := by
    filter_upwards [hFaceProduct] with y hy i
    have hv := congrArg (fun R : ℝ[X] ↦ R.eval (ξ y.1 i)) hy
    have hz : (Δ y.1).eval (ξ y.1 i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    simpa only [eval_mul,eval_add,eval_C,hz,zero_mul,add_zero] using hv
  have hFaceExt : ∀ᶠ y in 𝓝 y₀, ∀ h, (cp (face y)).eval (η y.1 h) *
      (cq (face y)).eval (η y.1 h) = -Craw (face y) := by
    filter_upwards [hFace.continuousAt.eventually hInv,hNeg] with y hy hn h
    change (cp (face y)).eval (η y.1 h) * (cq (face y)).eval (η y.1 h) = _
    rw [← eval_mul,
      show cp (face y) = D (face y) from hy.2.2.2.2.2.1,
      show cq (face y) = DPlus (face y) from hy.2.2.2.2.2.2.1,hy.1]
    exact hn h
  have hCore₀ := hFaceCore.self_of_nhds
  have hExt₀ := hFaceExt.self_of_nhds
  obtain ⟨_,hMass,_,hG,hG₁,_,_,_⟩ := hInv.self_of_nhds
  obtain ⟨hE,hE₁,_⟩ := bareCoreTwoCycle s (ξ q₀) (w base) (Craw base) (by omega)
    hcPos.ne' hMass hG hG₁ hCore₀
  let ext (x : E × ℝ) (h : Fin 2) := x.2*x.1.1.2.2.2 h
  let G (x : E × ℝ) := bareFullFactorReturn s (by omega : 2 ≤ s)
    (ξ (q x.1)) (w x.1) (η (q x.1)) (ext x)
  let F (x : E × ℝ) : GenericWeightedState s := ((G x).1.1,(G x).1.2-bstar (q x.1),(G x).2)
  let M (x : E × ℝ) (h : Fin 2) := bareExternalMassMultiplier s
    (ξ (q x.1)) (w x.1) (η (q x.1)) (ext x) h
  let scale (x : E) : E × ℝ := (x,x.2^2)
  have hExt (h : Fin 2) : AnalyticAt ℝ (fun x ↦ ext x h) (base,0) :=
    analyticAt_snd.mul ((analyticAt_pi_iff.mp
      (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst))))) h)
  have hExtZ : ext (base,0) = 0 := by ext h; simp [ext]
  have hPr : AnalyticAt ℝ (Prod.fst : E × ℝ → E) (base,(0 : ℝ)) := analyticAt_fst
  obtain ⟨hGmap,_,hMana⟩ :=
    bareFullReturnAnalyticAtCore (E × ℝ) s (by omega)
      (fun x ↦ ξ (q x.1)) (w ∘ Prod.fst) (fun x ↦ η (q x.1)) ext (base,0) (Craw base)
      (fun i ↦ (hξq i).comp_of_eq hPr rfl)
      (analyticAt_pi_iff.mp (hW.comp_of_eq hPr rfl))
      (fun h ↦ (hηq h).comp_of_eq hPr rfl) hExt hExtZ hMass hcPos.ne' hG hG₁ hCore₀ hExt₀
  have hF : AnalyticAt ℝ F (base,0) :=
    (analyticAt_fst.comp (analyticAt_fst.comp hGmap)).prod
      (((analyticAt_snd.comp (analyticAt_fst.comp hGmap)).sub
        (hb.comp_of_eq (hq.comp_of_eq hPr rfl) rfl)).prod (analyticAt_snd.comp hGmap))
  have hM : AnalyticAt ℝ M (base,0) := analyticAt_pi_iff.mpr fun h ↦ (hMana h).1
  have hMEq : ∀ᶠ x in 𝓝 (base,(0 : ℝ)), ∀ h, (F x).2.2 h = x.2*x.1.1.2.2.2 h*M x h :=
    Filter.Eventually.of_forall fun x h ↦ bareExternalMassMultiplier_identity s (by omega)
      (ξ (q x.1)) (w x.1) (η (q x.1)) (ext x) h
  obtain ⟨RA,RB,hRA,hRB,hPure⟩ := barePureCoreReturnRemainders E s hs (ξ ∘ q) w
    (η ∘ q) base (Craw base) hξq (analyticAt_pi_iff.mp hW) hInj hMass hcPos hG hG₁ hCore₀
  obtain ⟨_,hw₁⟩ := bareMonicEnergyAndWeightAnalytic s (ξ ∘ q) w base hξq (analyticAt_pi_iff.mp hW)
    hG (hE.symm ▸ hcPos.ne')
  obtain ⟨hκ,_⟩ := bareMonicEnergyAndWeightAnalytic s (ξ ∘ q) w₁ base hξq (analyticAt_pi_iff.mp hw₁)
    hG₁ (hE₁.symm ▸ hcPos.ne')
  have hΔFamily : SpectralPolynomialCoeffAnalyticAt (fun x : E ↦ Δ (q x)) base := by
    intro j
    exact analyticAt_coeff_prod_X_sub_C hξq j
  have hΔDegree : ∀ᶠ x : E in 𝓝 base, (Δ (q x)).natDegree < s+3 := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have h : (Δ (q x)).natDegree = s+2 := by simp [Δ]
    omega
  have hΔEval : AnalyticAt ℝ (fun x : E ↦ (Δ (q x)).eval (a x)) base :=
    hΔFamily.eval hΔDegree ha
  let pure (x : E) : ℝ × (Fin s → ℝ) :=
    (2 * u x * (Δ (q x)).eval (a x) / κ x + x.2*(u x)^2*RA x, (u x)^2 • RB x)
  have hPureAn : AnalyticAt ℝ pure base :=
    ((((analyticAt_const.mul hu).mul hΔEval).div hκ (hE₁.symm ▸ hcPos.ne')).add
      ((analyticAt_snd.mul (hu.pow 2)).mul hRA)).prod ((hu.pow 2).smul hRB)
  have hPureEq : ∀ᶠ x in 𝓝 base, (F (x,0)).1 = a x + x.2*(pure x).1 ∧
      (F (x,0)).2.1 = x.2 • x.1.2.2.1+x.2^2 • (pure x).2 := by
    filter_upwards [hPure,hInv,hEncode] with x hx hi he
    have hz : bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ (q x)) (w x) =
        bareCoreFactorState s (a x) (U x) (Craw x) (Hraw x) := hi.2.2.2.2.2.2.2
    have hExtZero : ext (x,0) = 0 := by ext h; simp [ext]
    have hPureChart : (G (x,0)).1.1 = a x + 2*(U x)*(Δ (q x)).eval (a x)/κ x + (U x)^2*RA x ∧
        (G (x,0)).1.2 = (bareCoreFactorState s (a x) (U x) (Craw x) (Hraw x)).2 + (U x)^2 • RB x := by
      rw [show G (x,0) = bareFullFactorReturn s (by omega : 2 ≤ s) (ξ (q x)) (w x) (η (q x)) 0 by
        simp only [G,hExtZero]]
      let zC := bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ (q x)) (w x)
      let R0 := bareFullFactorReturn s (by omega : 2 ≤ s) (ξ (q x)) (w x) (η (q x)) 0
      change R0.1.1 = zC.1 + 2*zC.2 iU*(Δ (q x)).eval zC.1/κ x + (zC.2 iU)^2*RA x ∧
        R0.1.2 = zC.2+(zC.2 iU)^2 • RB x ∧ R0.2 = 0 at hx
      have hz' : zC = bareCoreFactorState s (a x) (U x) (Craw x) (Hraw x) := hz
      rw [hz'] at hx
      exact ⟨hx.1,hx.2.1⟩
    constructor
    · change (G (x,0)).1.1 = _
      rw [hPureChart.1]
      dsimp only [pure,U,u]
      ring
    · change (G (x,0)).1.2-bstar (q x) = _
      rw [hPureChart.2,he.2]
      funext j
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pure,U,u]
      ring
  have hFacePos := ((hc.comp_of_eq hFace rfl).continuousAt.eventually (lt_mem_nhds hcPos))
  have hFaceCycle : ∀ᶠ y in 𝓝 y₀, canonicalMonicEnergy s (ξ y.1) (w (face y)) = Craw (face y) ∧
    κ (face y) = Craw (face y) := by
    filter_upwards [hFace.continuousAt.eventually hInv,hFaceCore,hFacePos] with y hi hcy hPos
    obtain ⟨he₀,he₁,_⟩ := bareCoreTwoCycle s (ξ y.1) (w (face y)) (Craw (face y)) (by omega)
      (ne_of_gt hPos) hi.2.1 hi.2.2.2.1 hi.2.2.2.2.1 hcy
    exact ⟨he₀,he₁⟩
  have hNeutral : ∀ᶠ y in 𝓝 y₀, ∀ h, M ((y,0),0) h = 1 := by
    filter_upwards [hFaceExt,hFaceCycle,hFacePos] with y hn he hp h
    change bareExternalMassMultiplier s (ξ y.1) (w (face y)) (η y.1) (ext ((y,0),0)) h = _
    have hZero : ext ((y,0),0) = 0 := by ext j; simp [ext]
    rw [hZero,bareExternalMassMultiplier_zero]
    change ((cp (face y)).eval (η y.1 h)*(cq (face y)).eval (η y.1 h))^2 /
      (canonicalMonicEnergy s (ξ y.1) (w (face y))*κ (face y)) = _
    rw [hn h,he.1,he.2,neg_sq,sq]
    have hCraw : Craw (face y) ≠ 0 := ne_of_gt hp
    exact div_self (mul_ne_zero hCraw hCraw)
  obtain ⟨g,hg,hJets,hEstimate⟩ := weightedJetsFromActualReturn s q₀ z₀ F pure M
    hF hPureAn hM hPureEq hMEq hNeutral
  refine ⟨w,g,pure,hW,hF,hg,?_,hPureAn,hPureEq,?_,hEstimate⟩
  · exact hInv.mono fun x hx ↦ ⟨hx.2.1,hx.2.2.1,hx.2.2.2.2.2.2.2⟩
  · filter_upwards [hJets,hFaceCycle] with y hj hc₁
    refine ⟨?_,hj.2.1,hj.2.2⟩
    rw [hj.1]
    change 2 * y.2.2.1 iU * (Δ y.1).eval y.2.1 / κ (face y) + 0*(y.2.2.1 iU)^2*RA (face y) = _
    rw [hc₁.2]
    ring

end RestartedCG

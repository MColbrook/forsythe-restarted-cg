module
public import RestartedCG.CertifiedQuarticExample
public import RestartedCG.QuarticExampleLiftRootBounds

@[expose] public section

namespace KrylovAnalysis.QuarticBranch

open ProofProject ForsytheCG Polynomial Filter Set
open scoped Topology

local notation "E" => (Fin 7 → ℝ)

/-- Analyticity in the seven state coordinates of the explicit change from
scalar coordinates to weights, throughout the certified closed parameter interval. -/
theorem chartAnalytic (d : RestartFourAlgebraicData) {q : ℝ} (hq : q ∈ restartFourQInterval)
    {z : E} (ha : z 0 ∈ restartFourAlphaInterval) :
    AnalyticAt ℝ (prescribedScalarToWeightChartAtZero d q) z := by
  have coord (i : Fin 7) : AnalyticAt ℝ (fun x : E ↦ x i) z :=
    (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).analyticAt _
  have hΔ : AnalyticAt ℝ (fun x : E ↦ (restartFourDelta d q).eval (x 0)) z := by
    simp only [restartFourDelta, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.analyticAt_fun_prod _ (fun _ _ ↦ (coord 0).sub analyticAt_const)
  let normal := fun x : E ↦ (![x 1,x 2,x 3,x 4] : Fin 4 → ℝ)
  have hn (i : Fin 4) : AnalyticAt ℝ (fun x : E ↦ normal x i) z := by fin_cases i <;> apply coord
  have hvalue (i : Fin 4) : AnalyticAt ℝ (fun x : E ↦ prescribedLiftNodalValue d q (x 0)
      (normal x 0) (normal x 2) (normal x 3) (normal x 1) i) z := by
    let r := restartFourPRoot i
    have hr : r - z 0 ≠ 0 := abs_pos.mp (by
      exact (by norm_num : (0:ℝ)<1/2).trans (prescribedLiftRootSeparation q hq _ ha i).2.1)
    unfold prescribedLiftNodalValue
    exact (((analyticAt_const.mul ((hn 2).add ((hn 3).mul analyticAt_const))).add (hn 1)).add
      (((analyticAt_const.sub hΔ).div (analyticAt_const.sub (coord 0)) hr).mul (hn 0))).div_const
  have hp (i : Fin 6) : AnalyticAt ℝ (fun x : E ↦ (prescribedIncomingLift d q (x 0)
      (normal x 0) (normal x 2) (normal x 3) (normal x 1)).eval (restartFourCoreRoot d q i)) z := by
    simp only [prescribedIncomingLift, eval_finsetSum, eval_mul, eval_C]
    exact Finset.analyticAt_fun_sum _ (fun j _ ↦ (hvalue j).mul analyticAt_const)
  have hrow (i : Fin 6) : AnalyticAt ℝ (fun x : E ↦ prescribedCoreWeightVariation d q (x 0)
      (prescribedIncomingLift d q (x 0) (normal x 0) (normal x 2) (normal x 3) (normal x 1))
      (normal x 1) i) z := by
    unfold prescribedCoreWeightVariation restartFourWeightP
    exact (((analyticAt_const.sub (coord 0)).mul analyticAt_const).div_const).mul
      ((hn 1).div_const.sub (hp i).div_const)
  have hK (i : Fin 4) : AnalyticAt ℝ (fun x : E ↦ prescribedKwt d q (x 0) (normal x) i) z :=
    (hrow (i.succ.castAdd 1)).sub (analyticAt_const.mul (hrow 0))
  have hmass (i : Fin 2) : AnalyticAt ℝ (fun x : E ↦ prescribedLogCoordinateMass d (q,x) i) z :=
    (analyticAt_const (v := d.amplitude q i)).fun_mul (analyticAt_rexp.comp (coord (prescribedChartExterior i)))
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact coord 0
  · exact hK 0
  · exact hK 1
  · exact hK 2
  · exact hK 3
  · exact hmass 0
  · exact hmass 1

/-- The selected change of coordinates is jointly real analytic in the parameter
and all seven state variables throughout the certified rectangle. -/
theorem chartJointAnalytic {q : ℝ} (hq : q ∈ restartFourQInterval)
    {z : E} (ha : z 0 ∈ restartFourAlphaInterval) :
    let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
    AnalyticAt ℝ (fun x : ℝ × E ↦ prescribedScalarToWeightChartAtZero d x.1 x.2) (q,z) := by
  intro d
  let hb := restartFourCriticalAlphaBounds_certified
  have hd : IsRestartFourAlgebraicHopfCertificate d := prescribedBranchCertificate
  obtain ⟨hMinus, _, _, hMass, _, hAll, _⟩ := hd
  obtain ⟨hOrdered, _, hFactor, _⟩ := hAll q hq
  let t := (q,z)
  let ξ (r : ℝ) (i : Fin 6) := restartFourCoreRoot d r i
  have hf : AnalyticAt ℝ Prod.fst t := analyticAt_fst
  have coord (i : Fin 7) : AnalyticAt ℝ (fun x : ℝ × E ↦ x.2 i) t :=
    ((ContinuousLinearMap.proj i : E →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  have hξ (i : Fin 6) : AnalyticAt ℝ (fun x : ℝ × E ↦ ξ x.1 i) t := by
    let L : (Fin 8 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (restartFourCoreIndex i)
    exact ((L.analyticAt _).comp (hMinus q hq)).comp hf
  have hCoreA : Function.Injective (ξ q) := by
    have hIndex : StrictMono restartFourCoreIndex := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i <;> decide
    exact (hOrdered.1.comp hIndex).injective
  have hQ (v : ℝ × E → ℝ) (hv : AnalyticAt ℝ v t) :
      AnalyticAt ℝ (fun x : ℝ × E ↦ (restartFourQ x.1).eval (v x)) t := by
    simp only [restartFourQ,eval_mul,eval_sub,eval_X,eval_C,eval_prod]
    exact (hv.sub hf).mul (Finset.analyticAt_fun_prod _ fun j _ ↦ hv.sub analyticAt_const)
  have hP (i : Fin 6) : AnalyticAt ℝ (fun x : ℝ × E ↦ restartFourP.eval (ξ x.1 i)) t := by
    simp only [restartFourP,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.analyticAt_fun_prod _ fun j _ ↦ (hξ i).sub analyticAt_const
  have hΔ (v : ℝ × E → ℝ) (hv : AnalyticAt ℝ v t) :
      AnalyticAt ℝ (fun x : ℝ × E ↦ (restartFourDelta d x.1).eval (v x)) t := by
    simp only [restartFourDelta,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.analyticAt_fun_prod _ fun j _ ↦ hv.sub (hξ j)
  have hΔ' (i : Fin 6) : AnalyticAt ℝ
      (fun x : ℝ × E ↦ (restartFourDelta d x.1).derivative.eval (ξ x.1 i)) t := by
    rw [show (fun x : ℝ × E ↦ (restartFourDelta d x.1).derivative.eval (ξ x.1 i)) =
        (fun x : ℝ × E ↦ ∏ j ∈ (Finset.univ.erase i), (ξ x.1 i - ξ x.1 j)) by
      funext x
      simpa only [ξ,restartFourDelta,Lagrange.nodal,eval_prod,eval_sub,eval_X,eval_C] using
        (Lagrange.eval_nodal_derivative_eval_node_eq (R := ℝ) (s := (Finset.univ : Finset (Fin 6)))
          (v := restartFourCoreRoot d x.1) (Finset.mem_univ i))]
    exact Finset.analyticAt_fun_prod _ fun j _ ↦ (hξ i).sub (hξ j)
  have hnz (i : Fin 6) : (restartFourDelta d q).derivative.eval (ξ q i) ≠ 0 :=
    restartFourDelta_derivative_coreRoot_ne_zero hCoreA i
  have hPnz (i : Fin 6) : restartFourP.eval (ξ q i) ≠ 0 := by
    intro h
    have hprod := restartFour_coreRoot_product_eq_C hFactor i
    change restartFourP.eval (ξ q i) * (restartFourQ q).eval (ξ q i) = restartFourC at hprod
    rw [h,zero_mul] at hprod
    norm_num [restartFourC] at hprod
  let normal := fun x : ℝ × E ↦ (![x.2 1,x.2 2,x.2 3,x.2 4] : Fin 4 → ℝ)
  have hn (i : Fin 4) : AnalyticAt ℝ (fun x ↦ normal x i) t := by fin_cases i <;> apply coord
  have hvalue (i : Fin 4) : AnalyticAt ℝ (fun x : ℝ × E ↦ prescribedLiftNodalValue d x.1 (x.2 0)
      (normal x 0) (normal x 2) (normal x 3) (normal x 1) i) t := by
    let r := restartFourPRoot i
    have hr := prescribedLiftRootSeparation q hq (z 0) ha i
    have h₁ : r - z 0 ≠ 0 := abs_pos.mp ((by norm_num : (0:ℝ)<1/2).trans hr.2.1)
    have h₂ : (restartFourQ q).eval r ≠ 0 := abs_pos.mp (zero_lt_one.trans hr.2.2)
    have hc := hΔ (fun _ ↦ r) analyticAt_const
    exact (((hc.mul ((hn 2).add ((hn 3).mul analyticAt_const))).add (hn 1)).add
      (((hc.sub (hΔ _ (coord 0))).div (analyticAt_const.sub (coord 0)) h₁).mul (hn 0))).div
      (hQ (fun _ ↦ r) analyticAt_const) h₂
  let p (x : ℝ × E) := prescribedIncomingLift d x.1 (x.2 0)
    (normal x 0) (normal x 2) (normal x 3) (normal x 1)
  have hp (i : Fin 6) : AnalyticAt ℝ (fun x : ℝ × E ↦ (p x).eval (ξ x.1 i)) t := by
    have hbasis (j : Fin 4) : AnalyticAt ℝ (fun x : ℝ × E ↦ (liftBasis j).eval (ξ x.1 i)) t := by
      simp only [liftBasis,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
      exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul ((hξ i).pow _)
    simp only [p,prescribedIncomingLift,eval_finsetSum,eval_mul,eval_C]
    exact Finset.analyticAt_fun_sum _ fun j _ ↦ (hvalue j).mul (hbasis j)
  have hrow (i : Fin 6) : AnalyticAt ℝ (fun x : ℝ × E ↦ prescribedCoreWeightVariation d x.1
      (x.2 0) (p x) (normal x 1) i) t :=
    ((((hξ i).sub (coord 0)).mul (hQ _ (hξ i))).div (hΔ' i) (hnz i)).mul
      (((hn 1).div_const).sub ((hp i).div (hP i) (hPnz i)))
  have hs (i : Fin 6) : AnalyticAt ℝ (fun x : ℝ × E ↦ prescribedCoreWeightSlope d i x.1) t :=
    ((hQ _ (hξ i)).neg).div (hΔ' i) (hnz i)
  have hs₀ : prescribedChartSlopeValue d q ≠ 0 := by
    have h := (prescribedRawAffineChart (restartFourCriticalAlpha hb)
      (restartFourCriticalAmplitudeBranch hb) restartFourDirectTangentVector d.qStar d.omegaStar q hq).1
    exact ne_of_gt ((by norm_num : (0:ℝ)<1/16).trans h)
  have hK (i : Fin 4) : AnalyticAt ℝ (fun x ↦ prescribedKwt d x.1 (x.2 0) (normal x) i) t :=
    (hrow (i.succ.castAdd 1)).sub (((hs _).div (hs 0) hs₀).mul (hrow 0))
  have hmass (i : Fin 2) : AnalyticAt ℝ (fun x : ℝ × E ↦ prescribedLogCoordinateMass d x i) t := by
    have ham : AnalyticAt ℝ (fun r ↦ d.amplitude r i) q :=
      ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).analyticAt _).comp (hMass q hq)
    exact (ham.comp hf).fun_mul (analyticAt_rexp.comp (coord (prescribedChartExterior i)))
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact coord 0
  · exact hK 0
  · exact hK 1
  · exact hK 2
  · exact hK 3
  · exact hmass 0
  · exact hmass 1

/-- The differential in the seven state variables is invertible on the entire
certified rectangle. The four normal coordinates and two exterior variables
may be arbitrary. -/
theorem chartDifferentialBijective {q : ℝ} (hq : q ∈ restartFourQInterval)
    {z : E} (ha : z 0 ∈ restartFourAlphaInterval) :
    let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
    Function.Bijective (fderiv ℝ (prescribedScalarToWeightChartAtZero d q) z) := by
  intro d
  have hd : IsRestartFourAlgebraicHopfCertificate d := prescribedBranchCertificate
  let F := prescribedScalarToWeightChartAtZero d q
  let D := fderiv ℝ F z
  have hF : HasFDerivAt F D z := (chartAnalytic d hq (z := z) ha).differentiableAt.hasFDerivAt
  have hRay (x : E) (i : Fin 7) :
      HasDerivAt (fun t : ℝ ↦ F (z + t • x) i) (D x i) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • x) x 0 := by
      change HasDerivAt ((fun _ : ℝ ↦ z) + (fun t : ℝ ↦ t • x)) x 0
      simpa only [id,one_smul,zero_add] using
        (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id (0:ℝ)).smul_const x)
    let π : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact π.hasFDerivAt.comp_hasDerivAt 0 ((by simpa using hF :
      HasFDerivAt F D (z + (0:ℝ) • x)).comp_hasDerivAt 0 hline)
  have hzero : ∀ x : E, D x = 0 → x = 0 := by
    intro x hx
    have hi (i : Fin 7) : D x i = 0 := congrFun hx i
    have h0 : x 0 = 0 := by
      have hh : HasDerivAt (fun t : ℝ ↦ F (z+t • x) 0) (x 0) 0 := by
        change HasDerivAt (fun t : ℝ ↦ z 0 + t * x 0) (x 0) 0
        simpa only [id,one_mul,zero_add] using
          (((hasDerivAt_id (0:ℝ)).mul_const (x 0)).const_add (z 0))
      exact hh.unique (hRay x 0) |>.trans (hi 0)
    let n : Fin 4 → ℝ := ![x 1,x 2,x 3,x 4]
    let n₀ : Fin 4 → ℝ := ![z 1,z 2,z 3,z 4]
    have hK : prescribedKwt d q (z 0) n = 0 := by
      funext i
      have hcore (y : E) : F y (prescribedCoreNormalChartIndex i) =
          prescribedKwt d q (y 0) ![y 1,y 2,y 3,y 4] i := by fin_cases i <;> rfl
      have heq (t : ℝ) : F (z+t • x) (prescribedCoreNormalChartIndex i) =
          prescribedKwt d q (z 0) n₀ i + t * prescribedKwt d q (z 0) n i := by
        rw [hcore]
        change prescribedKwt d q (z 0 + t*x 0) ![z 1+t*x 1,z 2+t*x 2,z 3+t*x 3,z 4+t*x 4] i = _
        rw [h0,mul_zero,add_zero]
        have h : ![z 1+t*x 1,z 2+t*x 2,z 3+t*x 3,z 4+t*x 4] = n₀+t • n := by
          funext j; fin_cases j <;> rfl
        rw [h, prescribedKwt_affine]
      have hR := hRay x (prescribedCoreNormalChartIndex i)
      simp_rw [heq] at hR
      have hlin := (((hasDerivAt_id (0:ℝ)).mul_const (prescribedKwt d q (z 0) n i)).const_add
        (prescribedKwt d q (z 0) n₀ i))
      calc _ = D x (prescribedCoreNormalChartIndex i) := by simpa using hlin.unique hR
           _ = 0 := hi _
    have hNormal : n = 0 := prescribedKwt_eq_zero_imp d.alpha d.amplitude d.tangent d.qStar
      d.omegaStar (by exact hd) q (z 0) hq ha n hK
    have hExt (g : Fin 2) : x (prescribedChartExterior g) = 0 := by
      let i := prescribedChartExterior g
      have heq (t : ℝ) : F (z+t • x) i = d.amplitude q g * Real.exp (z i + t * x i) := by
        have hh (w : E) : F w i = d.amplitude q g * Real.exp (w i) := by fin_cases g <;> rfl
        rw [hh]
        rfl
      have hR := hRay x i
      simp_rw [heq] at hR
      have hlin := (((((hasDerivAt_id (0:ℝ)).mul_const (x i)).const_add (z i)).exp).const_mul (d.amplitude q g))
      have hmul : d.amplitude q g * (Real.exp (z i) * x i) = 0 := by
        calc _ = D x i := by simpa using hlin.unique hR
             _ = 0 := hi i
      have ham := (hd.2.2.2.2.2.1 q hq).2.2.2.2.2.2.2.2.2.2
      have hpos : 0 < d.amplitude q g := by
        fin_cases g
        · exact (by positivity : (0:ℝ)<1/2^15).trans ham.1
        · exact (by norm_num : (0:ℝ)<1/4).trans ham.2.1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos.ne')).resolve_left (Real.exp_pos _).ne'
    funext i; fin_cases i
    · exact h0
    · exact congrFun hNormal 0
    · exact congrFun hNormal 1
    · exact congrFun hNormal 2
    · exact congrFun hNormal 3
    · exact hExt 0
    · exact hExt 1
  have hinj : Function.Injective D := by
    intro x y h
    exact sub_eq_zero.mp (hzero (x-y) (by rw [map_sub,h,sub_self]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj⟩

/-- In particular, the differential at the selected equilibrium is invertible
at both endpoints and throughout the parameter interval. -/
theorem differentialBijective {q : ℝ} (hq : q ∈ restartFourQInterval) :
    let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
    Function.Bijective (prescribedRealWeightDifferential d q) :=
  chartDifferentialBijective hq (prescribedBranchCertificate.2.2.2.2.2.1 q hq).2.2.2.1

/-- At each certified parameter the scalar and weight equilibrium coordinates are
related by an explicit local real-analytic diffeomorphism, with invertible differential. -/
theorem analyticChart {q : ℝ} (hq : q ∈ restartFourQInterval) :
    let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
    let z := restartFourLeadingEquilibrium d q
    let w := prescribedWeightedCenter d q
    ∃ e : OpenPartialHomeomorph E E, (⇑e : E → E) = prescribedScalarToWeightChartAtZero d q ∧
      z ∈ e.source ∧ e z = w ∧ w ∈ e.target ∧ e.symm w = z ∧
      AnalyticAt ℝ (⇑e) z ∧ AnalyticAt ℝ (⇑e.symm) w ∧
      Function.Bijective (fderiv ℝ (⇑e) z) := by
  intro d z w
  have hd : IsRestartFourAlgebraicHopfCertificate d := prescribedBranchCertificate
  let F := prescribedScalarToWeightChartAtZero d q
  let L := fderiv ℝ F z
  have hA : AnalyticAt ℝ F z := chartAnalytic d hq ((hd.2.2.2.2.2.1 q hq).2.2.2.1)
  have hB : Function.Bijective L := differentialBijective hq
  let i : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hB.1) (LinearMap.range_eq_top.mpr hB.2)
  have hf : HasStrictFDerivAt F i.toContinuousLinearMap z := hA.hasStrictFDerivAt
  let e := hf.toOpenPartialHomeomorph F
  have hz : z ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
  have he : (⇑e : E → E) = F := hf.toOpenPartialHomeomorph_coe
  have hew : e z = w := by rw [he]; exact prescribedScalarToWeightChartAtZero_center d q
  have htarget : w ∈ e.target := hew ▸ e.map_source hz
  have hez : e.symm w = z := hew ▸ e.left_inv hz
  refine ⟨e, he, hz, hew, htarget, hez, he ▸ hA, ?_, he ▸ hB⟩
  apply e.analyticAt_symm (i := i) htarget
  · rwa [hez,he]
  · rw [hez,he]; rfl

/-- The selected center is an equilibrium of the weight field on the closed
parameter interval, including both endpoints. -/
theorem weightEquilibrium {q : ℝ} (hq : q ∈ restartFourQInterval) :
    let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
    prescribedLeadingWeightField d (q,prescribedWeightedCenter d q) = 0 := by
  intro d
  let hb := restartFourCriticalAlphaBounds_certified
  have hd : IsRestartFourAlgebraicHopfCertificate d := prescribedBranchCertificate
  have hStar : d.qStar ∈ restartFourQInterval := hd.2.2.2.2.2.2.1
  have hReg := prescribedScalarToWeightChartRegularity d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd
  have hLocal := prescribedLocalWeightedCenterJacobianFromChart prescribedActualChartAtZero
    d.alpha d.amplitude d.tangent d.qStar d.omegaStar hd prescribedBranchAlphaInterior
    (prescribedWeightedCenterBelowTimeMagnitude hb (d := d) rfl hd d.qStar hStar) hReg
  let C := fun t : ℝ ↦ (t,prescribedWeightedCenter d t)
  let G := prescribedLeadingWeightField d
  have hA : AnalyticOnNhd ℝ (G ∘ C) restartFourQInterval := by
    intro t ht
    have hZ := (prescribedWeightedCentersAnalytic hb (d := d) rfl hd).2 t ht
    have hstrip : |prescribedWeightedCenter d t 0 - d.alpha t| ≤ supplementDyadic (-24) := by
      change |d.alpha t - d.alpha t| ≤ _
      rw [sub_self,abs_zero]; exact (zpow_pos (by norm_num) _).le
    have hG := prescribedAnalyticWeightField d.alpha d.amplitude d.tangent d.qStar d.omegaStar
      hd t ht (prescribedWeightedCenter d t) hstrip
    exact hG.comp (f := C) (analyticAt_id.prod hZ)
  have hc : IsPreconnected restartFourQInterval := isPreconnected_Icc
  have he : G ∘ C =ᶠ[𝓝 d.qStar] fun _ ↦ 0 := hLocal.mono (fun _ hx ↦ hx.1)
  exact hA.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_const) hc hStar he hq

/-- At an equilibrium the derivative of an analytic change of variables intertwines
the two linearisations. Here the scalar field acquires its regularity from the actual
identity of the fields in a neighborhood of the equilibrium. -/
theorem jacobianOfIdentity {q : ℝ} (hq : q ∈ restartFourQInterval) (S : E → E) :
    let d := restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
    let C := prescribedScalarToWeightChartAtZero d q
    let z := restartFourLeadingEquilibrium d q
    let W := fun w ↦ prescribedLeadingWeightField d (q,w)
    (∀ᶠ x in 𝓝 z, W (C x) = fderiv ℝ C x (S x)) →
    S z = 0 ∧ AnalyticAt ℝ S z ∧
      (fderiv ℝ W (C z)).comp (fderiv ℝ C z) = (fderiv ℝ C z).comp (fderiv ℝ S z) ∧
      (ContinuousLinearMap.proj 0 : E →L[ℝ] ℝ).comp (fderiv ℝ C z) = ContinuousLinearMap.proj 0 := by
  intro d C z W hid
  obtain ⟨e, he, hz, hcenter, ht, hinv, hA, hIA, hbij⟩ := analyticChart hq
  change (⇑e : E → E) = C at he
  have hC : AnalyticAt ℝ C z := he ▸ hA
  have hCenter : C z = prescribedWeightedCenter d q := prescribedScalarToWeightChartAtZero_center _ _
  have hd : IsRestartFourAlgebraicHopfCertificate d := prescribedBranchCertificate
  have hW : AnalyticAt ℝ W (C z) := by
    have hw : |(C z) 0 - d.alpha q| ≤ supplementDyadic (-24) := by
      change |d.alpha q - d.alpha q| ≤ _
      rw [sub_self,abs_zero]; exact (zpow_pos (by norm_num) _).le
    have hJ := prescribedAnalyticWeightField d.alpha d.amplitude d.tangent d.qStar d.omegaStar
      hd q hq (C z) hw
    exact hJ.comp (f := fun w : E ↦ (q,w)) (analyticAt_const.prod analyticAt_id)
  have hIW : AnalyticAt ℝ (⇑e.symm) (C z) := hCenter ▸ hIA
  have hzW : W (C z) = 0 := hCenter ▸ weightEquilibrium hq
  have hzS : S z = 0 := by
    apply (differentialBijective hq).1
    change fderiv ℝ C z (S z) = fderiv ℝ C z 0
    rw [← hid.self_of_nhds, hzW, map_zero]
  let F := fun x ↦ fderiv ℝ (⇑e.symm) (C x) (W (C x))
  have hF : AnalyticAt ℝ F z :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).analyticAt_bilinear _ |>.comp
      ((hIW.fderiv.comp hC).prod (hW.comp hC))
  have hFS : F =ᶠ[𝓝 z] S := by
    filter_upwards [hid, hC.eventually_analyticAt, hC.continuousAt.eventually hIW.eventually_analyticAt,
        e.open_source.mem_nhds hz] with x hx hc hi hxs
    have hleft := e.eventually_left_inverse hxs
    have hcomp : (⇑e.symm : E → E) ∘ C =ᶠ[𝓝 x] id := he ▸ hleft
    have hder := (hi.differentiableAt.hasFDerivAt.comp x hc.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hcomp.symm
    have h := congrArg (fun L : E →L[ℝ] E ↦ L (S x)) (hder.unique (hasFDerivAt_id x))
    simpa only [F,hx,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using h
  have hS := hF.congr hFS
  have hP : ∀ᶠ x in 𝓝 z, (ContinuousLinearMap.proj 0 : E →L[ℝ] ℝ) (C x) = x 0 :=
    .of_forall fun _ ↦ rfl
  have h := prescribedWeightJacobianConjugacy E E C (fderiv ℝ C) S W
    (ContinuousLinearMap.proj 0) (ContinuousLinearMap.proj 0) z
    (fderiv ℝ S z) (fderiv ℝ W (C z)) (fderiv ℝ (fderiv ℝ C) z) hzS
    hC.differentiableAt.hasFDerivAt hC.fderiv.differentiableAt.hasFDerivAt
    hS.differentiableAt.hasFDerivAt hW.differentiableAt.hasFDerivAt hid hP
  exact ⟨hzS,hS,h⟩

end KrylovAnalysis.QuarticBranch

#print axioms KrylovAnalysis.QuarticBranch.analyticChart
#print axioms KrylovAnalysis.QuarticBranch.weightEquilibrium
#print axioms KrylovAnalysis.QuarticBranch.chartJointAnalytic
#print axioms KrylovAnalysis.QuarticBranch.jacobianOfIdentity

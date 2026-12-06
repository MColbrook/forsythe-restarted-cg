module

public import RestartedCG.BareSourceWeightedExpansionStatement
public import RestartedCG.BareRawChartFromFamily
public import RestartedCG.BareRawCompactSourceExpansion

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

private theorem canonicalRawAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (ξ w : E → Fin (s+2) → ℝ) (p : E)
    (hξ : ∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p)
    (hw : ∀ i, AnalyticAt ℝ (fun x ↦ w x i) p)
    (hG : (finiteMomentGram s (ξ p) (w p)).det ≠ 0) :
    SpectralPolynomialCoeffAnalyticAt (fun x ↦ canonicalMonicPolynomial s (ξ x) (w x)) p := by
  intro j
  simp only [canonicalMonicPolynomial,generalMonicPolynomial,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_C_mul]
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact ((analyticAt_pi_iff.mp (analyticAt_generalMonicCoefficients_comp s ξ w hξ hw hG)) i).mul analyticAt_const

theorem bareSourceWeightedExpansion : BareSourceWeightedExpansion := by
  intro s hs y₀ ξ η c H P₀ Q₀ q₀ a₀ p₀ Δ hPar hP hQ hCoprime hProd hInj hcPos hPeval hPositive
    hξa hξη hηa hPa hQa
  let Y := ℝ × GenericWeightedState s
  let E := RawCoreChart s
  let p (y : Y) : E := ((y.1,y.2.1),0)
  let q (x : E) := x.1.1
  let a (x : E) := x.1.2
  obtain ⟨hξ,hη,hc,hH,_,_⟩ := hPar.self_of_nhds
  obtain ⟨w,hw,hP₀,hQ₀,hChart⟩ := bareRawChartFromFamily s hs q₀ a₀ ξ c H P₀ Q₀
    hξ hc hH (hPar.mono fun x hx ↦ hx.2.2.2.2.1) hP hQ hCoprime hProd hInj hcPos hPeval hPositive
  let w₁ (x : E) := generalMonicSquaredWeightMap s (ξ (q x)) (w x)
  let P (x : E) := canonicalMonicPolynomial s (ξ (q x)) (w x)
  let Q (x : E) := canonicalMonicPolynomial s (ξ (q x)) (w₁ x)
  have hq : AnalyticAt ℝ q p₀ := analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ a p₀ := analyticAt_snd.comp analyticAt_fst
  have hp : ContinuousAt p y₀ := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    continuous_const |>.continuousAt
  have hξq (i : Fin (s+2)) : AnalyticAt ℝ (fun x : E ↦ ξ (q x) i) p₀ := (hξ i).comp_of_eq hq rfl
  obtain ⟨hm,_,hG,hG₁,_,_⟩ := hChart.self_of_nhds
  have hCore (i : Fin (s+2)) : P₀.eval (ξ q₀ i)*Q₀.eval (ξ q₀ i) = c q₀ := by
    have hd := congrArg (fun B : ℝ[X] ↦ B.eval (ξ q₀ i)) hProd.symm
    have hz : (Δ q₀).eval (ξ q₀ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    simpa only [eval_mul,eval_add,eval_C,hz,zero_mul,add_zero] using hd
  have hP₀' : P p₀ = P₀ := hP₀
  have hQ₀' : Q p₀ = Q₀ := hQ₀
  have hpq (i : Fin (s+2)) : (P p₀).eval (ξ q₀ i)*(Q p₀).eval (ξ q₀ i) = c q₀ := by
    rw [hP₀',hQ₀']
    exact hCore i
  obtain ⟨he,_,_⟩ := bareCoreTwoCycle s (ξ q₀) (w p₀) (c q₀) (by omega)
    hcPos.ne' hm hG hG₁ hpq
  obtain ⟨_,hw₁⟩ := bareMonicEnergyAndWeightAnalytic s (ξ ∘ q) w p₀ hξq (analyticAt_pi_iff.mp hw) hG
    (he.symm ▸ hcPos.ne')
  have hAP : SpectralPolynomialCoeffAnalyticAt P p₀ :=
    canonicalRawAnalytic s (ξ ∘ q) w p₀ hξq (analyticAt_pi_iff.mp hw) hG
  have hAQ : SpectralPolynomialCoeffAnalyticAt Q p₀ :=
    canonicalRawAnalytic s (ξ ∘ q) w₁ p₀ hξq (analyticAt_pi_iff.mp hw₁) hG₁
  have hDP : ∀ᶠ x : E in 𝓝 p₀, (P x).natDegree < s+1 :=
    Filter.Eventually.of_forall fun x ↦
      (generalMonicPolynomial_isMonicOfDegree (by omega : 0 < s) _).natDegree_eq.trans_lt (Nat.lt_succ_self s)
  have hDQ : ∀ᶠ x : E in 𝓝 p₀, (Q x).natDegree < s+1 :=
    Filter.Eventually.of_forall fun x ↦
      (generalMonicPolynomial_isMonicOfDegree (by omega : 0 < s) _).natDegree_eq.trans_lt (Nat.lt_succ_self s)
  have hPane : (P p₀).eval (a p₀) ≠ 0 := by rw [hP₀']; exact hPa
  have hQane : (Q p₀).eval (a p₀) ≠ 0 := by rw [hQ₀']; exact hQa
  have hPn := hp.eventually ((hAP.eval hDP ha).continuousAt.eventually (compl_singleton_mem_nhds_iff.mpr hPane))
  have hQn := hp.eventually ((hAQ.eval hDQ ha).continuousAt.eventually (compl_singleton_mem_nhds_iff.mpr hQane))
  have hYq : ContinuousAt (Prod.fst : Y → ℝ) y₀ := continuous_fst.continuousAt
  have hYa : ContinuousAt (fun y : Y ↦ y.2.1) y₀ :=
    continuous_fst.continuousAt.comp continuous_snd.continuousAt
  have hYξ (i : Fin (s+2)) : ContinuousAt (fun y : Y ↦ ξ y.1 i) y₀ := by
    change ContinuousAt ((fun q ↦ ξ q i) ∘ (Prod.fst : Y → ℝ)) y₀
    exact (hξ i).continuousAt.comp hYq
  have hYη (h : Fin 2) : ContinuousAt (fun y : Y ↦ η y.1 h) y₀ := by
    change ContinuousAt ((fun q ↦ η q h) ∘ (Prod.fst : Y → ℝ)) y₀
    exact (hη h).continuousAt.comp hYq
  have hAllInj (i j : Fin (s+2)) : ∀ᶠ y in 𝓝 y₀, i ≠ j → ξ y.1 i ≠ ξ y.1 j := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
    · have hb : ξ q₀ i-ξ q₀ j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (hInj h))
      filter_upwards [((hYξ i).sub (hYξ j)).eventually (compl_singleton_mem_nhds_iff.mpr hb)] with y hy _
      exact sub_ne_zero.mp hy
  have hInjn := Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (hAllInj i))
  have hPosn := (hc.continuousAt.comp hYq).eventually (lt_mem_nhds hcPos)
  have hξan (i : Fin (s+2)) : ∀ᶠ y in 𝓝 y₀, ξ y.1 i ≠ y.2.1 := by
    filter_upwards [((hYξ i).sub hYa).eventually (compl_singleton_mem_nhds_iff.mpr (sub_ne_zero.mpr (hξa i)))] with y hy
    exact sub_ne_zero.mp hy
  have hξηn (i : Fin (s+2)) (h : Fin 2) : ∀ᶠ y in 𝓝 y₀, ξ y.1 i ≠ η y.1 h := by
    filter_upwards [((hYξ i).sub (hYη h)).eventually (compl_singleton_mem_nhds_iff.mpr (sub_ne_zero.mpr (hξη i h)))] with y hy
    exact sub_ne_zero.mp hy
  have hηan (h : Fin 2) : ∀ᶠ y in 𝓝 y₀, η y.1 h ≠ y.2.1 := by
    filter_upwards [((hYη h).sub hYa).eventually (compl_singleton_mem_nhds_iff.mpr (sub_ne_zero.mpr (hηa h)))] with y hy
    exact sub_ne_zero.mp hy
  have hGeometry : ∀ᶠ y in 𝓝 y₀, Function.Injective (ξ y.1) ∧ 0 < c y.1 ∧
       (∀ i, ξ y.1 i ≠ y.2.1) ∧ (∀ i h, ξ y.1 i ≠ η y.1 h) ∧ (∀ h, η y.1 h ≠ y.2.1) ∧
       (P (p y)).eval y.2.1 ≠ 0 ∧ (Q (p y)).eval y.2.1 ≠ 0 ∧
       (∀ h, (C (c y.1)+Δ y.1*H y.1).eval (η y.1 h) = -c y.1) := by
    filter_upwards [hInjn,hPosn,Filter.eventually_all.mpr hξan,
      Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (hξηn i)),Filter.eventually_all.mpr hηan,
      hPn,hQn,hYq.eventually hPar] with y hinj hpos hx hn ha hpn hqn hpar
    refine ⟨?_,hpos,hx,hn,ha,hpn,hqn,hpar.2.2.2.2.2⟩
    intro i j hij
    by_contra hne
    exact hinj i j hne hij
  obtain ⟨O,hO,hOpen,hO₀⟩ := eventually_nhds_iff.mp hChart
  have hpO := hp.eventually (hOpen.mem_nhds hO₀)
  obtain ⟨D,hD,hDOpen,hD₀⟩ := eventually_nhds_iff.mp hGeometry
  have hWnear := hp.eventually hw.eventually_analyticAt
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hYq.eventually hPar).and (hWnear.and (hpO.and (hDOpen.mem_nhds hD₀ :
      ∀ᶠ y in 𝓝 y₀, y ∈ D))))
  refine ⟨w,hP₀,hQ₀,r,hr,?_⟩
  intro K hK hSub
  apply bareRawCompactSourceExpansion s hs K ξ η c H w hK
  intro y hy
  obtain ⟨⟨hξy,hηy,hcy,hHy,_,_⟩,hwy,hyO,hyD⟩ := hBall y (hSub hy)
  have hChartY := (show ∀ᶠ x in 𝓝 (p y), x ∈ O from hOpen.mem_nhds hyO).mono hO
  have hGeomY := (show ∀ᶠ z in 𝓝 y, z ∈ D from hDOpen.mem_nhds hyD).mono hD
  exact ⟨hξy,hηy,hcy,hHy,hwy,hChartY,hGeomY⟩

end RestartedCG

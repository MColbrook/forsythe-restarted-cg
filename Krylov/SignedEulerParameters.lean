module
public import Krylov.SignedEulerFamily
public import Krylov.SignedEulerCompact
public import RestartedCG.SourceWeightedFieldAnalytic

/-! Adapted from RestartedCG.BareRawChartFromFamily and RestartedCG.BareSourceWeightedExpansion by Matthew J. Colbrook, George Stepaniants and Alex Townsend. The moving signed family uses the same exact polynomial and finite-dimensional restart. -/
@[expose] public section
namespace RestartedCG
open Polynomial Filter ProofProject
open scoped Topology
def SignedRawChartFromFamily : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (q₀ a₀ : ℝ) (ξ : ℝ → Fin (s+2) → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (P₀ Q₀ : ℝ[X]),
    let p₀ : RawCoreChart s := ((q₀,a₀),0)
    let Δ (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
    let iU : Fin s := ⟨0,by omega⟩
    let cRaw := bareRawFactorC s hs c
    let hRaw := bareRawFactorH s hs H
    (∀ i, AnalyticAt ℝ (fun q ↦ ξ q i) q₀) → AnalyticAt ℝ c q₀ →
    SpectralPolynomialCoeffAnalyticAt H q₀ →
    (∀ᶠ q in 𝓝 q₀, IsMonicOfDegree (H q) (s-2)) →
    IsMonicOfDegree P₀ s → IsMonicOfDegree Q₀ s → IsCoprime P₀ Q₀ →
    C (c q₀)+Δ q₀*H q₀ = P₀*Q₀ → Function.Injective (ξ q₀) → 0 < c q₀ →
    (∀ i, P₀.eval (ξ q₀ i) ≠ 0) →
    (∀ i, ξ q₀ i ≠ 0) →
    0 < ∑ i,genericCoreRawWeight s (ξ q₀) P₀ a₀ i →
    KrylovAnalysis.Signed.SameSign (ξ q₀) (bareCoreReconstructedWeights s (ξ q₀) a₀ P₀) →
    ∃ w : RawCoreChart s → Fin (s+2) → ℝ,
      let P (x : RawCoreChart s) := canonicalMonicPolynomial s (ξ x.1.1) (w x)
      let w₁ (x : RawCoreChart s) := generalMonicSquaredWeightMap s (ξ x.1.1) (w x)
      let Q (x : RawCoreChart s) := canonicalMonicPolynomial s (ξ x.1.1) (w₁ x)
      AnalyticAt ℝ w p₀ ∧ P p₀ = P₀ ∧ Q p₀ = Q₀ ∧
      (∀ᶠ x in 𝓝 p₀,
        (∑ i,w x i) = 1 ∧ KrylovAnalysis.Signed.SameSign (ξ x.1.1) (w x) ∧
        (finiteMomentGram s (ξ x.1.1) (w x)).det ≠ 0 ∧
        (finiteMomentGram s (ξ x.1.1) (w₁ x)).det ≠ 0 ∧
        P x * Q x = bareCoreFactorProduct s (ξ x.1.1) x.1.2 (x.2 iU) (cRaw x) (hRaw x) ∧
        bareCoreFactorCoordinates s (by omega : 2 ≤ s) (ξ x.1.1) (w x) =
          bareCoreFactorState s x.1.2 (x.2 iU) (cRaw x) (hRaw x))

theorem signedRawChartFromFamily : SignedRawChartFromFamily := by
  intro s hs q₀ a₀ ξ c H P₀ Q₀ p₀ Δ iU cRaw hRaw hξ hc hH hDeg hP hQ hPQ hProduct hDistinct hcPos hPeval hxne hTotal hSign
  let E := RawCoreChart s
  let q (x : E) := x.1.1
  let a (x : E) := x.1.2
  let U (x : E) := x.2 iU
  have hq : AnalyticAt ℝ q p₀ := analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ a p₀ := analyticAt_snd.comp analyticAt_fst
  have hb (j : Fin s) : AnalyticAt ℝ (fun x : E ↦ x.2 j) p₀ :=
    (analyticAt_pi_iff.mp analyticAt_snd) j
  have hξq (i : Fin (s+2)) : AnalyticAt ℝ (fun x : E ↦ ξ (q x) i) p₀ :=
    (hξ i).comp_of_eq hq rfl
  have hcRaw : AnalyticAt ℝ cRaw p₀ := (hc.comp_of_eq hq rfl).add (hb ⟨1,by omega⟩)
  let hVariation (x : E) :=
    twoRestartLowerVariationPolynomial (fun j : Fin (s-2) ↦ x.2 ⟨j.val+2,by omega⟩)
  have hVar : SpectralPolynomialCoeffAnalyticAt hVariation p₀ := by
    intro j
    simp only [hVariation,twoRestartLowerVariationPolynomial,finsetSum_coeff,coeff_C_mul]
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    exact (hb ⟨i.val+2,by omega⟩).mul analyticAt_const
  have hHq : SpectralPolynomialCoeffAnalyticAt (H ∘ q) p₀ :=
    fun j ↦ (hH j).comp_of_eq hq rfl
  have hRawA : SpectralPolynomialCoeffAnalyticAt hRaw p₀ := hHq.add hVar
  have hRawDeg : ∀ᶠ x in 𝓝 p₀, IsMonicOfDegree (hRaw x) (s-2) := by
    filter_upwards [hq.continuousAt.eventually hDeg] with x hx
    exact hx.add_right (twoRestartLowerVariationPolynomial_natDegree_lt (by omega : 0 < s-2) _)
  have hVar₀ : hVariation p₀ = 0 := by simp [hVariation,p₀,twoRestartLowerVariationPolynomial]
  have hRaw₀ : hRaw p₀ = H q₀ := by
    change H q₀ + hVariation p₀ = _
    rw [hVar₀,add_zero]
  have hcRaw₀ : cRaw p₀ = c q₀ := by simp [cRaw,bareRawFactorC,p₀]
  have hTarget : bareCoreFactorProduct s (ξ (q p₀)) (a p₀) (U p₀) (cRaw p₀) (hRaw p₀) = P₀*Q₀ := by
    rw [hRaw₀,hcRaw₀]
    simpa [bareCoreFactorProduct,Δ,p₀,a,q,U] using hProduct
  obtain ⟨D,DPlus,hD,hDPlus,_,_,hAnalytic,hInverse,_⟩ := signedCoreInverseChart E s hs (ξ ∘ q)
    a U cRaw hRaw P₀ Q₀ p₀ hξq ha (hb iU) hcRaw hRawA hRawDeg hP hQ hPQ hTarget hDistinct
    (hcRaw₀.symm ▸ hcPos) hPeval hxne hTotal hSign
  let w (x : E) := bareCoreReconstructedWeights s (ξ (q x)) (a x) (D x)
  have hAt := hInverse.self_of_nhds
  refine ⟨w,hAnalytic,hAt.2.2.2.2.2.1.trans hD,hAt.2.2.2.2.2.2.1.trans hDPlus,?_⟩
  filter_upwards [hInverse] with x hx
  obtain ⟨hT,hm,hPos,hG,hG₁,hPcan,hQcan,hCoord⟩ := hx
  refine ⟨hm,hPos,hG,hG₁,?_,hCoord⟩
  change canonicalMonicPolynomial s (ξ (q x)) (w x) *
    canonicalMonicPolynomial s (ξ (q x)) (generalMonicSquaredWeightMap s (ξ (q x)) (w x)) = _
  exact congrArg₂ (· * ·) hPcan hQcan |>.trans hT

def SignedSourceWeightedExpansion : Prop :=
  ∀ (s : ℕ) (hs : 4 ≤ s) (y₀ : ℝ × GenericWeightedState s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → ℝ[X])
    (P₀ Q₀ : ℝ[X]),
    let q₀ := y₀.1
    let a₀ := y₀.2.1
    let p₀ : RawCoreChart s := ((q₀,a₀),0)
    let Δ (q : ℝ) := Lagrange.nodal Finset.univ (ξ q)
    (∀ᶠ q in 𝓝 q₀, (∀ i, AnalyticAt ℝ (fun r ↦ ξ r i) q) ∧
      (∀ h, AnalyticAt ℝ (fun r ↦ η r h) q) ∧ AnalyticAt ℝ c q ∧
      SpectralPolynomialCoeffAnalyticAt H q ∧ IsMonicOfDegree (H q) (s-2) ∧
      ∀ h, (C (c q)+Δ q*H q).eval (η q h) = -c q) →
    IsMonicOfDegree P₀ s → IsMonicOfDegree Q₀ s → IsCoprime P₀ Q₀ →
    C (c q₀)+Δ q₀*H q₀ = P₀*Q₀ → Function.Injective (ξ q₀) → 0 < c q₀ →
    (∀ i, P₀.eval (ξ q₀ i) ≠ 0) →
    (∀ i, ξ q₀ i ≠ 0) →
    0 < ∑ i,genericCoreRawWeight s (ξ q₀) P₀ a₀ i →
    KrylovAnalysis.Signed.SameSign (ξ q₀) (bareCoreReconstructedWeights s (ξ q₀) a₀ P₀) →
    (∀ i, ξ q₀ i ≠ a₀) → (∀ i h, ξ q₀ i ≠ η q₀ h) → (∀ h, η q₀ h ≠ a₀) →
    P₀.eval a₀ ≠ 0 → Q₀.eval a₀ ≠ 0 →
    ∃ w : RawCoreChart s → Fin (s+2) → ℝ,
      let P (qa : ℝ × ℝ) := canonicalMonicPolynomial s (ξ qa.1) (w (qa,0))
      let Q (qa : ℝ × ℝ) := canonicalMonicPolynomial s (ξ qa.1)
        (generalMonicSquaredWeightMap s (ξ qa.1) (w (qa,0)))
      let F := bareRawRestart s hs ξ η c H w
      let g := sourceWeightedRestartField s hs Δ η c P Q F
      let raw := F ∘ rawWeightedInput s
      P (q₀,a₀) = P₀ ∧ Q (q₀,a₀) = Q₀ ∧ AnalyticAt ℝ w p₀ ∧
      (∀ᶠ x in 𝓝 p₀,
        let D := canonicalMonicPolynomial s (ξ x.1.1) (w x)
        let u := generalMonicSquaredWeightMap s (ξ x.1.1) (w x)
        let Dplus := canonicalMonicPolynomial s (ξ x.1.1) u
        let cX := bareRawFactorC s hs c x
        let HX := bareRawFactorH s hs H x
        (∑ i,w x i)=1 ∧ KrylovAnalysis.Signed.SameSign (ξ x.1.1) (w x) ∧
        (finiteMomentGram s (ξ x.1.1) (w x)).det≠0 ∧ (finiteMomentGram s (ξ x.1.1) u).det≠0 ∧
        D*Dplus=bareCoreFactorProduct s (ξ x.1.1) x.1.2 (x.2 ⟨0,by omega⟩) cX HX ∧
        bareCoreFactorCoordinates s (by omega) (ξ x.1.1) (w x) =
          bareCoreFactorState s x.1.2 (x.2 ⟨0,by omega⟩) cX HX) ∧
      ∃ r > 0,
      (∀ y : ℝ × GenericWeightedState s, (y.1,y.2.1) ∈ Metric.ball (q₀,a₀) r →
        AnalyticAt ℝ g y ∧ AnalyticAt ℝ F ((((y.1,y.2.1),0)),0)) ∧
      ∀ K : Set (ℝ × GenericWeightedState s), IsCompact K →
        (∀ y ∈ K, (y.1,y.2.1) ∈ Metric.ball (q₀,a₀) r) →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧
        ∀ n ≥ N, ∀ y ∈ K,
          AnalyticAt ℝ (genericWeightedDefect s raw g n) y ∧
          ‖genericWeightedDefect s raw g n y‖ ≤ C/(n : ℝ)^2 ∧
          ‖fderiv ℝ (genericWeightedDefect s raw g n) y‖ ≤ C/(n : ℝ)^2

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

theorem signedSourceWeightedExpansion : SignedSourceWeightedExpansion := by
  intro s hs y₀ ξ η c H P₀ Q₀ q₀ a₀ p₀ Δ hPar hP hQ hCoprime hProd hInj hcPos hPeval hxne hTotal hSign
    hξa hξη hηa hPa hQa
  let Y := ℝ × GenericWeightedState s
  let E := RawCoreChart s
  let p (y : Y) : E := ((y.1,y.2.1),0)
  let q (x : E) := x.1.1
  let a (x : E) := x.1.2
  obtain ⟨hξ,hη,hc,hH,_,_⟩ := hPar.self_of_nhds
  obtain ⟨w,hw,hP₀,hQ₀,hChart⟩ := signedRawChartFromFamily s hs q₀ a₀ ξ c H P₀ Q₀
    hξ hc hH (hPar.mono fun x hx ↦ hx.2.2.2.2.1) hP hQ hCoprime hProd hInj hcPos hPeval hxne hTotal hSign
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
  let sec (v : ℝ × ℝ) : Y := (v.1,v.2,y₀.2.2)
  let proj (y : Y) := (y.1,y.2.1)
  have sc : Continuous sec := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have pc : Continuous proj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have sb : sec (q₀,a₀)=y₀ := rfl
  have allnear := (hYq.eventually hPar).and (hWnear.and (hpO.and (hDOpen.mem_nhds hD₀ :
      ∀ᶠ y in 𝓝 y₀, y ∈ D)))
  have sect := (show ContinuousAt sec (q₀,a₀) from sc.continuousAt).eventually (sb.symm ▸ allnear)
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp sect
  let F := bareRawRestart s hs ξ η c H w
  let M := bareRawRestartMultiplier s ξ η w
  have localData (y : Y) (hy : proj y ∈ Metric.ball (q₀,a₀) r) : SourceWeightedLocalData s hs Δ η c
      (fun qa ↦ P (qa,0)) (fun qa ↦ Q (qa,0)) F M y := by
    obtain ⟨⟨hξy,hηy,hcy,hHy,_,_⟩,hwy,hyO,hyD⟩ := hBall (proj y) hy
    have inv := (show ∀ᶠ x in 𝓝 (p y), x ∈ O from hOpen.mem_nhds hyO).mono hO
    have geom := (show ∀ᶠ z in 𝓝 (sec (proj y)), z ∈ D from hDOpen.mem_nhds hyD).mono hD
    have ret : ContinuousAt (sec ∘ proj) y := (sc.comp pc).continuousAt
    exact signedLocalSourceData s hs y ξ η c H w hξy hηy hcy hHy hwy
      (inv.mono fun x hx => ⟨hx.1,hx.2.2⟩) (ret.eventually geom)
  refine ⟨w,hP₀,hQ₀,hw,hChart,r,hr,?_,?_⟩
  · intro y hy
    have loc := localData y hy
    refine ⟨sourceWeightedFieldAnalytic s hs Δ η c _ _ F M y loc,?_⟩
    obtain ⟨_,_,hf,_⟩ := loc
    exact hf
  · intro K hK hSub
    exact sourceWeightedExpansion s hs Δ η c _ _ F M K hK (fun y hy => localData y (hSub y hy))

end RestartedCG

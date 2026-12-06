module

public import RestartedCG.QuarticExampleNormalLiftDerivativeStatement
public import RestartedCG.QuarticExampleScalarToWeightChartExtensionStatement
public import RestartedCG.QuarticExamplePhaseCoefficientRay
public import RestartedCG.QuarticExampleIncomingWeightLift
public import RestartedCG.QuarticExampleBarycentricNormalizerJet
public import RestartedCG.QuarticExampleIncomingNormDifferential
public import RestartedCG.QuarticExampleWeightNormalLift

@[expose] public section


open Filter
open scoped Topology BigOperators

namespace ForsytheCG

open ProofProject Polynomial

private theorem phaseInverseFirstDifferential
    (d : RestartFourAlgebraicData) (hd : IsRestartFourAlgebraicHopfCertificate d)
    (q a : ℝ)
    (hS : (q,restartFourPhaseCoefficientBase a) ∈ (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hD : DifferentiableAt ℝ (restartFourPhaseCoordinateMap d q) (restartFourPhaseCoefficientBase a))
    (hI : DifferentiableAt ℝ (restartFourCurrentPhaseCoordinateInverse hd q)
      (restartFourPhaseCoordinateMap d q (restartFourPhaseCoefficientBase a))) :
    let c₀ := restartFourPhaseCoefficientBase a
    let ψ := restartFourPhaseCoordinateMap d q
    let inv := restartFourCurrentPhaseCoordinateInverse hd q
    let y₀ := ψ c₀
    (fderiv ℝ ψ c₀).comp (fderiv ℝ inv y₀) = ContinuousLinearMap.id ℝ RestartFourPhaseCoefficientState := by
  dsimp only
  let c₀ := restartFourPhaseCoefficientBase a
  let ψ := restartFourPhaseCoordinateMap d q
  let inv := restartFourCurrentPhaseCoordinateInverse hd q
  let y₀ := ψ c₀
  let h := restartFourPhaseCoordinateJointHomeomorph hd
  have ht : (q,y₀) ∈ h.target := by
    have he := h.map_source hS
    rw [show (h : _ → _) = restartFourPhaseCoordinateJointMap d from
      restartFourPhaseCoordinateJointHomeomorph_coe hd] at he
    exact he
  have hIc : inv y₀ = c₀ := restartFourCurrentPhaseCoordinateInverse_left_inv_of_source hd hS
  have he : ψ ∘ inv =ᶠ[𝓝 y₀] id := by
    have hk := (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      (h.open_target.mem_nhds ht)
    filter_upwards [hk] with v hv
    exact restartFourCurrentPhaseCoordinateInverse_right_inv hd hv
  have hD' : HasFDerivAt ψ (fderiv ℝ ψ c₀) (inv y₀) := by rw [hIc]; exact hD.hasFDerivAt
  exact ((hD'.comp y₀ hI.hasFDerivAt).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id y₀)

set_option maxHeartbeats 1500000 in
theorem prescribedNormalLiftDerivative : PrescribedNormalLiftDerivative := by
  intro d hd q z a ξ Δ c₀ ψ inv n hq ha hFactor hξ hΔ hPQ hDet hS hI hSlope hZero
  let y₀ := ψ c₀
  let θ := (fderiv ℝ inv y₀) (0,n)
  let p := restartFourLowerVariationPolynomial θ.2
  let db := (fderiv ℝ (restartFourPhasePartnerLowerCoefficients d q) c₀) θ
  let pnext := restartFourLowerVariationPolynomial db
  let k := prescribedScalarCoefficientRay hd (q,z)
  let A (t : ℝ) (j : Fin 6) := (generalMonicPolynomial 4 (k t).2).eval (ξ j)
  let h (t : ℝ) := prescribedIncomingWeightNormalizer d q a (A t)
  let e (g : Fin 2) := prescribedLogCoordinateMass d (q,z) g
  let remaining (t : ℝ) := 1 - t^2 * e 0 - t^2 * e 1
  let W (t : ℝ) := (prescribedScalarToWeightChartWeights hd ((q,z),t)).2
  obtain ⟨hline,hk⟩ := prescribedPhaseCoefficientRay d hd q z hFactor hξ hDet hI
  have hΨ := (restartFourPhaseCoordinateMap_analyticAt_base hFactor hξ hDet).differentiableAt
  have hInverse := phaseInverseFirstDifferential d hd q a hS hΨ hI
  have hOut : (fderiv ℝ ψ c₀) θ = (0,n) :=
    congrArg (fun D : RestartFourPhaseCoefficientState →L[ℝ] RestartFourPhaseCoefficientState ↦ D (0,n))
      hInverse
  have hk₀ : k 0 = c₀ := by
    change prescribedScalarCoefficientRay hd (q,z) 0 = _
    rw [hline]
    simp only [zero_smul,add_zero]
    exact restartFourCurrentPhaseCoordinateInverse_left_inv_of_source hd hS
  have hPol : p * restartFourQ q + restartFourP * pnext =
      C (n 1) + C (n 0)*restartFourLPolynomial d q a + Δ*(C (n 2) + C (n 3)*X) := by
    have hOut' := restartFourPhaseCoordinateMap_fderiv_factorIdentity hFactor hξ hDet θ
    change p * restartFourQ q + restartFourP * pnext =
      C (((fderiv ℝ ψ c₀) θ).2 1) + C (((fderiv ℝ ψ c₀) θ).2 0)*restartFourLPolynomial d q a +
        Δ*(C (((fderiv ℝ ψ c₀) θ).2 2) + C (((fderiv ℝ ψ c₀) θ).2 3)*X) at hOut'
    rwa [hOut] at hOut'
  have hp := prescribedIncomingWeightLift d hd q a hq ha hFactor hξ hDet hS hI n
  have hMean := prescribedIncomingNormDifferential d q a p pnext (n 0) (n 1) (n 2) (n 3)
    hξ (fun i ↦ (hΔ i).1) hPQ (restartFourLowerVariationPolynomial_natDegree_le_three db) hPol
  have hPoly₀ : generalMonicPolynomial 4 (k 0).2 = restartFourP :=
    (congrArg (fun coeff : RestartFourPhaseCoefficientState ↦ generalMonicPolynomial 4 coeff.2) hk₀).trans
      (restartFourPhaseCoefficientBase_polynomial a)
  have hA₀ (j : Fin 6) : A 0 j = restartFourP.eval (ξ j) :=
    congrArg (fun P : ℝ[X] ↦ P.eval (ξ j)) hPoly₀
  let second : RestartFourPhaseCoefficientState →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ)
  have hLower : HasDerivAt (fun t ↦ (k t).2) θ.2 0 := by
    change HasDerivAt (second ∘ k) (second θ) 0
    exact second.hasFDerivAt.comp_hasDerivAt 0 (show HasDerivAt k θ 0 from hk)
  have hA (j : Fin 6) : HasDerivAt (fun t ↦ A t j) (p.eval (ξ j)) 0 :=
    HasDerivAt.generalMonicPolynomial_four_eval hLower (ξ j)
  have hMass : (∑ i, restartFourWeightP d q a i) = 1 :=
    restartFourWeightP_sum_eq_one (d := d) (q := q) (a := a) hξ
  have hJet : h 0 = restartFourC ∧ HasDerivAt h (n 1) 0 :=
    prescribedBarycentricNormalizerJet d q a A p (n 1)
      hPQ (fun i ↦ (hΔ i).2) hMass hMean hA₀ hA
  obtain ⟨hh₀,hh⟩ := hJet
  have hRemaining : HasDerivAt remaining 0 0 := by
    have hT := (hasDerivAt_id (0 : ℝ)).pow 2
    have hR := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hT.mul_const (e 0))).sub
      (hT.mul_const (e 1)))
    have heq : remaining =
        (((fun _ : ℝ ↦ (1 : ℝ)) - (fun t ↦ (id ^ 2 : ℝ → ℝ) t * e 0)) -
          (fun t ↦ (id ^ 2 : ℝ → ℝ) t * e 1)) := by
      funext t
      rfl
    rw [heq]
    simpa [id, Pi.pow_apply] using hR
  have hH : HasDerivAt (fun t ↦ remaining t * h t) (n 1) 0 := by
    change HasDerivAt (remaining * h) (n 1) 0
    simpa [remaining] using hRemaining.mul hh
  have hH₀ : remaining 0 * h 0 = restartFourC := by
    have hOne : remaining 0 = 1 := by simp [remaining]
    rw [hOne,hh₀,one_mul]
  let chart := restartFourPhaseCoordinateJointHomeomorph hd
  have ht : (q,y₀) ∈ chart.target := by
    have he := chart.map_source hS
    rw [show (chart : _ → _) = restartFourPhaseCoordinateJointMap d from
      restartFourPhaseCoordinateJointHomeomorph_coe hd] at he
    exact he
  have hc : ContinuousAt (fun t : ℝ ↦ (q,y₀ + t • ((0 : ℝ),n))) 0 := by fun_prop
  have hkA : ∀ᶠ t in 𝓝 (0 : ℝ), (k t).1 = a := by
    have he : (q,y₀ + (0 : ℝ) • ((0 : ℝ),n)) = (q,y₀) := by simp
    have hh := hc.preimage_mem_nhds (show chart.target ∈ 𝓝 (q,y₀ + (0 : ℝ) • ((0 : ℝ),n)) by
      rw [he]
      exact chart.open_target.mem_nhds ht)
    filter_upwards [hh] with t ht'
    have h := restartFourCurrentPhaseCoordinateInverse_right_inv hd ht'
    have hp' := congrArg Prod.fst h
    change (inv (y₀ + t • ((0 : ℝ),n))).1 = (y₀ + t • ((0 : ℝ),n)).1 at hp'
    change (prescribedScalarCoefficientRay hd (q,z) t).1 = a
    rw [hline,hp']
    simp [y₀,ψ,c₀,restartFourPhaseCoordinateMap,restartFourPhaseCoefficientBase,
      Prod.smul_mk,Prod.mk_add_mk]
  have hmodel (j : Fin 6) : (fun t ↦ W t (rawCoreIndex j)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ remaining t * h t * (ξ j - a) / (A t j * Δ.derivative.eval (ξ j))) := by
    filter_upwards [hkA] with t ht
    have he (g : Fin 2) :
        (restartFourCurrentRescaledPhysicalPoint d ((q,z),t)).2 (prescribedChartExterior g) =
          t^2 * e g := by
      fin_cases g <;> exact restartFourCurrentRescaledPhysicalPoint_external d ((q,z),t) _
    let Z := (restartFourCurrentRescaledPhysicalPoint d ((q,z),t)).2
    have hz₅ : Z 5 = t^2 * e 0 := he 0
    have hz₆ : Z 6 = t^2 * e 1 := he 1
    let B := restartFourPhaseCoefficientChartToWeight d q (k t)
    let E₀ := 1 - Z 5 - Z 6
    have hW : W t =
        ![E₀ * B 0,E₀ * B 1,E₀ * B 2,E₀ * B 3,E₀ * B 4,E₀ * B 5,Z 5,Z 6] := by
      change restartFourCurrentIntrinsicScalarChartToWeight hd
        (restartFourCurrentRescaledPhysicalPoint d ((q,z),t)).1 Z = _
      rw [restartFourCurrentRescaledPhysicalPoint_fst]
      rfl
    have heq : W t (rawCoreIndex j) = (1 - Z 5 - Z 6) *
        restartFourPhaseCoefficientChartToWeight d q (k t) j := by
      rw [hW]
      fin_cases j <;> rfl
    rw [heq,hz₅,hz₆]
    unfold restartFourPhaseCoefficientChartToWeight restartFourPhaseCoefficientWeight
      restartFourPhaseCoefficientNormalizer restartFourPhaseCoefficientRawWeight
    rw [ht]
    change (1 - t^2 * e 0 - t^2 * e 1) * _ = _
    simp only [remaining, h, prescribedIncomingWeightNormalizer, A, ξ, Δ, div_eq_mul_inv]
    ring
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  have hP (j : Fin 6) : restartFourP.eval (ξ j) ≠ 0 := by
    intro hz
    have H := hPQ j
    rw [hz, zero_mul] at H
    exact hC H.symm

  have hRaw (t : ℝ) : prescribedUnscaledAffineWeightChart hd ((q,z),t) =
      prescribedRawChart d q (W t) := by
    change prescribedRawChart d (restartFourCurrentRescaledPhysicalPoint d ((q,z),t)).1 (W t) = _
    rw [restartFourCurrentRescaledPhysicalPoint_fst]
  have hN := prescribedWeightNormalLiftDerivative d q a p (n 1) A
    (fun t ↦ remaining t * h t) W hC hSlope hP (fun j ↦ (hΔ j).2) hPQ hA₀ hA
    hH₀ hH hmodel (by rwa [hRaw] at hZero)
  intro i
  have hI' := hN.2 i
  rw [show p = prescribedIncomingLift d q a (n 0) (n 2) (n 3) (n 1) from hp] at hI'
  change HasDerivAt (fun t ↦ prescribedUnscaledAffineWeightChart hd ((q,z),t)
    (prescribedCoreNormalChartIndex i)) (prescribedKwt d q a n i) 0
  simpa only [hRaw, prescribedKwt] using hI'

end ForsytheCG

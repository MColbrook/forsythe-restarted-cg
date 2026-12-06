module

public import RestartedCG.PrescribedSeedReconstructionStatement
public import RestartedCG.QuarticExampleRawChartRegularity
public import RestartedCG.QuarticExampleScaledSource
public import RestartedCG.PrescribedParametricDiagonal
public import RestartedCG.PrescribedRawWeightOrbit
public import RestartedCG.PrescribedEvenWeightNonconvergence
public import RestartedCG.QuarticExampleRawAffineChart

@[expose] public section


open ProofProject Filter Polynomial
open scoped Topology

namespace ForsytheCG

attribute [local irreducible] prescribedStart

private theorem scaleUnscaleStep (t : ℝ) (ht : 0 < t) (z : Fin 7 → ℝ) :
    prescribedWeightScale (t / (1+t)) (prescribedWeightUnscale t z) = z := by
  have h : (1:ℝ)+t ≠ 0 := (by linarith : 0 < 1+t).ne'
  funext i
  fin_cases i <;>
    simp [prescribedWeightScale,prescribedWeightUnscale] <;>
    field_simp [h,ht.ne']

private theorem sampledStep_succ (k : ℕ) (hk : 0 < prescribedSampledStep k) :
    prescribedSampledStep (k+1) = prescribedSampledStep k / (1+prescribedSampledStep k) := by
  let n := ((prescribedStart+k : ℕ) : ℝ)
  have hn : 0 < n := inv_pos.mp hk
  have ht : 0 < 1+n⁻¹ := by positivity
  have hs : ((prescribedStart+(k+1) : ℕ) : ℝ) = n+1 := by
    rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one]
  change ((prescribedStart+(k+1) : ℕ) : ℝ)⁻¹ = n⁻¹ / (1+n⁻¹)
  rw [hs]
  field_simp [hn.ne', (by positivity : 0 < n+1).ne', ht.ne']
  <;> ring

private theorem rawRestart_sum (q : ℝ) (w : Fin 8 → ℝ)
    (h : prescribedJointRawNormalization (q,w) ≠ 0) :
    ∑ i, prescribedJointRawRestart (q,w) i = 1 := by
  change ∑ i, prescribedJointRawNumerator i (q,w) / prescribedJointRawNormalization (q,w) = 1
  rw [← Finset.sum_div]
  exact div_self h

set_option maxHeartbeats 2000000 in
theorem prescribedSeedReconstruction : PrescribedSeedReconstruction := by
  intro α c v qStar ω d hd q T center γ z even odd W p lam A b
    hq hT hγ hPer hCos hCenter hBox hStep hConv
  let a (k : ℕ) := z k 0
  let V (k : ℕ) : Fin 4 → ℝ := ![z k 1,z k 2,z k 3,z k 4]
  let E (k : ℕ) : Fin 2 → ℝ := ![z k 5,z k 6]
  let t := prescribedSampledStep
  have hE (k : ℕ) (g : Fin 2) : E k g = z k (prescribedChartExterior g) := by
    fin_cases g <;> rfl
  have hEven (k : ℕ) : even k = prescribedRawWeights d q (a k)
      (fun j ↦ t k*V k j) (fun j ↦ (t k)^2*E k j) := by
    have hv : (![t k*z k 1,t k*z k 2,t k*z k 3,t k*z k 4] : Fin 4 → ℝ) =
        fun j ↦ t k*V k j := by funext j; fin_cases j <;> rfl
    have he : (![(t k)^2*z k 5,(t k)^2*z k 6] : Fin 2 → ℝ) =
        fun j ↦ (t k)^2*E k j := by funext j; fin_cases j <;> rfl
    change prescribedRawWeights d q (a k)
      ![t k*z k 1,t k*z k 2,t k*z k 3,t k*z k 4]
      ![(t k)^2*z k 5,(t k)^2*z k 6] = _
    rw [hv,he]
  have hRaw k := prescribedScaledRawSource d hd q hq (a k) (t k) center (V k) (E k)
    (hBox k).2.2.1 hCenter (hBox k).2.2.2.1 (fun g ↦ by rw [hE]; exact (hBox k).2.2.2.2 g)
    (by rw [abs_of_pos (hBox k).1]; exact (hBox k).2.1)
  have hPos (k : ℕ) : (∀ i, 0 < even k i) ∧ (∑ i, even k i) = 1 := by
    rw [hEven]
    exact (hRaw k).2 (hBox k).1
  have hPhase k := prescribedRawChartPhaseData α c v qStar ω hd q hq (a k)
    (fun j ↦ t k*V k j) (fun j ↦ (t k)^2*E k j) (hBox k).2.2.1 (hRaw k).1
  have hFactors (k : ℕ) (i : Fin 8) : prescribedJointResidualFactor i (q,even k) ≠ 0 := by
    rw [hEven]
    exact abs_pos.mp ((zpow_pos (by norm_num) _).trans ((hPhase k).1 i).1)
  have hDet (k : ℕ) : (prescribedJointGram (q,even k)).det ≠ 0 ∧
      (prescribedJointGram (q,odd k)).det ≠ 0 := by
    exact ⟨(hEven k).symm ▸ (hPhase k).2.1,
      by simpa only [odd,hEven,prescribedJointRawStep] using (hPhase k).2.2.1⟩
  have hNorm (k : ℕ) : 0 < prescribedJointRawNormalization (q,even k) ∧
      0 < prescribedJointRawNormalization (q,odd k) := by
    exact ⟨(hEven k).symm ▸ (hPhase k).2.2.2.1,
      by simpa only [odd,hEven,prescribedJointRawStep] using (hPhase k).2.2.2.2.1⟩
  have hReturn (k : ℕ) : even (k+1) = prescribedJointRawRestart (q,odd k) := by
    have hInv := (prescribedRawAffineChart α c v qStar ω q hq).2.2.2
    have hm := rawRestart_sum q (odd k) (hNorm k).2.ne'
    let y := (prescribedConjugatedReturn d (q,prescribedWeightScale (t k) (z k))).2
    change prescribedRawChartInv d q (prescribedWeightScale (t (k+1)) (z (k+1))) = _
    rw [hStep k]
    change prescribedRawChartInv d q (prescribedWeightScale (t (k+1))
      (prescribedWeightUnscale (t k) y)) = _
    have ht : t (k+1) = t k/(1+t k) := sampledStep_succ k (hBox k).1
    rw [ht,scaleUnscaleStep _ (hBox k).1]
    exact hInv _ hm
  let ξ := restartFourCoreRoot d q 0
  let Δ' := (restartFourDelta d q).derivative.eval ξ
  have hMono := (restartFourDataOf_coreRoot_strictMono α c v qStar ω hq).injective
  have hΔ : Δ' ≠ 0 := restartFourDelta_derivative_coreRoot_ne_zero hMono 0
  have hξ : (restartFourFminus q).eval ξ = 0 :=
    restartFourFminus_eval_minusRootBranch hq 0
  have hFirst (k : ℕ) : even k 0 = prescribedCoreWeight q ξ Δ' (a k) := by
    rw [hEven]
    rfl
  let obs := (ContinuousLinearMap.proj (0 : Fin 7) : (Fin 7 → ℝ) →L[ℝ] ℝ)
  have hNonconv : ¬ ∃ limit, Tendsto even atTop (𝓝 limit) :=
    prescribedEvenWeightNonconvergence (Fin 7 → ℝ) obs γ z even 0 T q ξ Δ'
      hT hγ hPer hCos hξ hΔ hConv (fun k ↦ (hPos k).1 0) hFirst
  obtain ⟨_,hInj,hLam,_⟩ := prescribedParametricDiagonal q hq
  refine ⟨hInj,hLam,hNonconv,?_,prescribedRawWeightOrbit q even hInj hLam (fun k ↦ (hPos k).1)
      (fun k ↦ (hPos k).2) hFactors hDet hNorm hReturn hNonconv⟩
  intro k
  obtain ⟨j,rfl | rfl⟩ := Nat.even_or_odd' k
  · simpa only [W,interleaveSequences_even] using And.intro (hDet j).1 (hNorm j).1
  · simpa only [W,interleaveSequences_odd] using And.intro (hDet j).2 (hNorm j).2

end ForsytheCG

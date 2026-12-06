module

public import RestartedCG.HopfRayContinuityStatement

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

private theorem continuousFlipEvaluation {U Z : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (w : Z) : Continuous (fun B : U →L[ℝ] Z →L[ℝ] Z ↦ B.flip w) := by
  let A : (U →L[ℝ] Z →L[ℝ] Z) →ₗ[ℝ] (U →L[ℝ] Z) :=
    { toFun := fun B ↦ B.flip w
      map_add' := by
        intro F G
        apply ContinuousLinearMap.ext
        intro v
        rfl
      map_smul' := by
        intro r F
        apply ContinuousLinearMap.ext
        intro v
        rfl }
  have hB (B : U →L[ℝ] Z →L[ℝ] Z) : ‖A B‖ ≤ ‖w‖*‖B‖ := by
    exact ContinuousLinearMap.opNorm_le_bound (A B)
      (mul_nonneg (norm_nonneg w) (norm_nonneg B)) (fun v ↦ by
      change ‖B v w‖ ≤ _
      calc
        _ ≤ ‖B v‖*‖w‖ := (B v).le_opNorm w
        _ ≤ (‖B‖*‖v‖)*‖w‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg _)
        _ = _ := by ring)
  let A' : (U →L[ℝ] Z →L[ℝ] Z) →L[ℝ] (U →L[ℝ] Z) :=
    @LinearMap.mkContinuous ℝ ℝ (U →L[ℝ] Z →L[ℝ] Z) (U →L[ℝ] Z)
      _ _ _ _ _ _ (RingHom.id ℝ) A ‖w‖ hB
  exact A'.continuous

set_option maxHeartbeats 1100000 in
theorem hopfRayContinuity : HopfRayContinuity := by
  intro U Z _ _ _ _ _ p e W₁ W₀ z z₁ q₀ x J J₁ W φ f L B hW₀ hW₁ hJ
  have hW : Continuous W := hW₀.add (hW₁ x)
  have hPhi : Continuous (Function.uncurry φ) := by
    have hS : Continuous (fun d : PrescribedPeriodCircle × ℝ ↦ d.2*e x) :=
      continuous_snd.mul continuous_const
    have hw : Continuous (fun d : PrescribedPeriodCircle × ℝ ↦ W d.1) :=
      hW.comp continuous_fst
    exact continuous_const.prodMk (continuous_const.add (hS.smul hw))
  have hJc : ContinuousOn (fun d : PrescribedPeriodCircle × ℝ ↦ J (φ d.1 d.2)) B := by
    intro d hd
    exact (ContinuousAt.comp (f := Function.uncurry φ) (x := d) (g := J)
      (hJ d.1 d.2 hd.2).1 hPhi.continuousAt).continuousWithinAt
  have hJ₁c : ContinuousOn (fun d : PrescribedPeriodCircle × ℝ ↦ J₁ (φ d.1 d.2)) B := by
    intro d hd
    exact (ContinuousAt.comp (f := Function.uncurry φ) (x := d) (g := J₁)
      (hJ d.1 d.2 hd.2).2 hPhi.continuousAt).continuousWithinAt
  have hΦ₁ (v : U) :
      Continuous (fun d : PrescribedPeriodCircle × ℝ ↦
        hopfRayArgumentFirst p e (W₁ d.1) (W₀ d.1) z₁ q₀ d.2 x v) := by
    have hv : Continuous (fun d : PrescribedPeriodCircle × ℝ ↦ W₁ d.1 v) :=
      (hW₁ v).comp continuous_fst
    have hw : Continuous (fun d : PrescribedPeriodCircle × ℝ ↦ W d.1) :=
      hW.comp continuous_fst
    change Continuous (fun d : PrescribedPeriodCircle × ℝ ↦
      (p v,p v • z₁ (q₀+p x)+d.2 • (e v • W d.1+e x • W₁ d.1 v)))
    exact continuous_const.prodMk (continuous_const.add
      (continuous_snd.smul ((hw.const_smul _).add (hv.const_smul _))))
  have hw : ContinuousOn (fun d : PrescribedPeriodCircle × ℝ ↦ W d.1) B :=
    (hW.comp continuous_fst).continuousOn
  refine ⟨hJc.clm_apply hw,?_,?_⟩
  · intro v
    have hv : ContinuousOn (fun d : PrescribedPeriodCircle × ℝ ↦ W₁ d.1 v) B :=
      ((hW₁ v).comp continuous_fst).continuousOn
    exact (hJc.clm_apply hv).add ((hJ₁c.clm_apply (hΦ₁ v).continuousOn).clm_apply hw)
  · intro θ
    have hPair : MapsTo (fun s : ℝ ↦ (θ,s)) (Icc (0 : ℝ) 1) B :=
      fun s hs ↦ ⟨mem_univ _,hs⟩
    have hPairC : Continuous (fun s : ℝ ↦ (θ,s)) := continuous_const.prodMk continuous_id
    have hA := hJc.comp hPairC.continuousOn hPair
    have hA₁ := hJ₁c.comp hPairC.continuousOn hPair
    let φ₁ := hopfRayArgumentFirst p e (W₁ θ) (W₀ θ) z₁ q₀
    have hφ₁ : Continuous (fun s : ℝ ↦ φ₁ s x) := by
      have hc : Continuous (fun s : ℝ ↦ (p, p.smulRight (z₁ (q₀+p x)) +
          s • (e.smulRight (W θ)+(e x) • W₁ θ))) :=
        continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
      simpa only [Function.comp_def, ContinuousLinearMap.prodL_apply, φ₁, hopfRayArgumentFirst, W] using
        ((ContinuousLinearMap.prodL ℝ :
          ((U →L[ℝ] ℝ) × (U →L[ℝ] Z)) ≃L[ℝ] U →L[ℝ] ℝ × Z).continuous.comp hc)
    have hLeft := hA.clm_comp
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ W₁ θ) (Icc (0 : ℝ) 1))
    have hRight := (continuousFlipEvaluation (W θ)).comp_continuousOn
      (hA₁.clm_comp hφ₁.continuousOn)
    have hLin : ContinuousOn (L θ) (Icc (0 : ℝ) 1) := hLeft.add hRight
    exact (by simpa only [uIcc_of_le zero_le_one] using hLin
        : ContinuousOn (L θ) (uIcc (0 : ℝ) 1)).intervalIntegrable

end ForsytheCG

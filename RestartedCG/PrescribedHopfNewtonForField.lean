module

public import RestartedCG.PrescribedHopfNewtonForFieldStatement
public import RestartedCG.PrescribedPeriodicHopfRayAssembly
public import RestartedCG.JointStateDerivativeJets
public import RestartedCG.HopfRayContinuity
public import RestartedCG.LiteralRayFromJointDerivative
public import RestartedCG.PrescribedLiteralNewtonFromJoint
public import RestartedCG.PrescribedHopfCenterBound
public import RestartedCG.SupplementDyadic

@[expose] public section


open MeasureTheory Set Metric
open scoped ContDiff

namespace ForsytheCG

set_option maxHeartbeats 2600000 in
theorem prescribedHopfNewtonForField : PrescribedHopfNewtonForField := by
  intro X Z _ _ _ _ _ _ G z z₁ z₂ q₀ omega profiles E U Y S H field q W φ D E₀ E' ψ' D₀
    hE₀ hE' hProfile hMode hψ' hE'rep hW hEq hField hInv hD₀ hZero
  let p := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ X (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ))
  let e := ContinuousLinearMap.snd ℝ E ℝ
  let π := (ContinuousLinearMap.fst ℝ X (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ)
  let W₁ := fun θ ↦ ((ContinuousMap.evalCLM ℝ θ).comp E₀).comp π
  have hW₁ (θ : PrescribedPeriodCircle) : ‖W₁ θ‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖E₀ x.1.1 θ‖ ≤ 1*‖x‖
    calc
      _ ≤ ‖E₀ x.1.1‖ := (E₀ x.1.1).norm_coe_le_norm θ
      _ ≤ 1*‖x.1.1‖ := E₀.le_of_opNorm_le hE₀ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_left _ _)) zero_le_one
  have hW₁Eq (θ : PrescribedPeriodCircle) (x : U) :
      W₁ θ x = profiles.perturbation x.1.1 θ := hProfile θ x.1.1
  have hW' (x : U) (θ : PrescribedPeriodCircle) :
      profiles.mode θ+W₁ θ x = W x θ := congrArg (fun v ↦ profiles.mode θ+v) (hW₁Eq θ x)
  have hPhi (x : U) (θ : PrescribedPeriodCircle) (s : ℝ) :
      hopfRayArgument p e (W₁ θ) (profiles.mode θ) z q₀ s x = φ x θ s := by
    change (q x,z (q x)+(s*x.2) • (profiles.mode θ+W₁ θ x)) = φ x θ s
    rw [hW']
  obtain ⟨J,J₁,J₂,hJ,hJet⟩ := jointStateDerivativeJets Z field
  have hD : 0 ≤ D := (zpow_pos (by norm_num) _).le
  have hJac (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      J (φ x θ s) =
        fderiv ℝ (prescribedTranslatedField G z q₀ x.1.2.1) ((s*x.2) • W x θ) := by
    have hf := ((hField x hx θ s hs).1.differentiableAt (by norm_num)).hasFDerivAt
    rw [hJ]
    exact (literalRayFromJointDerivative Z G z q₀ x.1.2.1 ((s*x.2) • W x θ) _ hf).symm
  have hCont (x : U) (hx : x ∈ S) :=
    hopfRayContinuity U Z p e W₁ profiles.mode z z₁ q₀ x J J₁ hMode
      (fun u ↦ (E₀ u.1.1).continuous) (fun θ s hs ↦ by
        simp only [hPhi x θ s]
        have h := hJet (φ x θ s) D hD (hField x hx θ s hs).1 (hField x hx θ s hs).2
        exact ⟨h.1.continuousAt,h.2.1.continuousAt⟩)
  have hEps (x : U) (hx : x ∈ S) : |e x| ≤ supplementDyadic (-350000000) := by
    change ‖x.2‖ ≤ _
    have hh : ‖x‖ ≤ supplementDyadic (-350000000) := by
      simpa only [S,mem_closedBall,dist_zero_right] using hx
    exact (le_max_right ‖x.1‖ ‖x.2‖).trans hh
  have hBranch (x : U) (hx : x ∈ S) := And.intro (hEps x hx) (hEq x hx)
  obtain ⟨DH,hDH,hLip⟩ := prescribedPeriodicHopfRayAssembly X Z G z z₁ z₂ q₀ omega profiles S W₁ E' ψ'
    J J₁ J₂ (convex_closedBall _ _) hE' hψ' hE'rep hW₁ hW₁Eq
    (fun x hx θ ↦ by simpa only [hW' x θ] using hW x hx θ) hBranch (fun x hx θ s hs ↦ by
      let y := hopfRayArgument p e (W₁ θ) (profiles.mode θ) z q₀ s x
      change J y = fderiv ℝ (prescribedTranslatedField G z q₀ x.1.2.1)
          ((s*x.2) • (profiles.mode θ+W₁ θ x)) ∧
        HasFDerivAt J (J₁ y) y ∧ HasFDerivAt J₁ (J₂ y) y ∧
        ‖J y‖ ≤ D ∧ ‖J₁ y‖ ≤ D ∧ (∀ a, ‖J₂ y a‖ ≤ D*‖a‖)
      have hy : y = φ x θ s := hPhi x θ s
      rw [hy,hW' x θ]
      exact ⟨hJac x hx θ s hs,hJet _ D hD (hField x hx θ s hs).1 (hField x hx θ s hs).2⟩)
    (fun x hx ↦ (hCont x hx).1) (fun x hx ↦ (hCont x hx).2.1) (fun x hx ↦ (hCont x hx).2.2)
  let ε := prescribedAmplitude
  let x₀ : U := (0,ε)
  have hε : 0 < ε := zpow_pos (by norm_num) _
  have hx₀ : x₀ ∈ S := by
    have heq : ‖x₀‖ = ε := by
      change max ‖(0 : E)‖ ‖ε‖ = ε
      rw [norm_zero,max_eq_right (norm_nonneg ε),Real.norm_eq_abs,abs_of_pos hε]
    simp only [S,mem_closedBall,dist_zero_right,heq]
    change (2 : ℝ) ^ (-500000000 : ℤ) ≤ (2 : ℝ) ^ (-350000000 : ℤ)
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hxZero : (0 : U) ∈ S := by
    simp only [S,mem_closedBall,dist_self]
    exact (zpow_pos (by norm_num) _).le
  let Wc := W x₀
  let f := prescribedTranslatedField G z q₀ 0
  have hF0 (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      J (φ x₀ θ s) = fderiv ℝ f ((s*ε) • Wc θ) := by
    simpa only [x₀,Prod.fst_zero,Prod.snd_zero] using hJac x₀ hx₀ θ s hs
  have hInt (θ : PrescribedPeriodCircle) :
      IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ f ((s*ε) • Wc θ) (Wc θ)) volume 0 1 := by
    have hf : ContinuousOn (fun s : ℝ ↦ J (φ x₀ θ s) (Wc θ)) (Icc 0 1) := by
      have hφ : Continuous (φ x₀ θ) :=
        continuous_const.prodMk (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
      intro s hs
      have hj := (hJet (φ x₀ θ s) D hD (hField x₀ hx₀ θ s hs).1 (hField x₀ hx₀ θ s hs).2).1.continuousAt
      exact ((hj.comp hφ.continuousAt).clm_apply continuousAt_const).continuousWithinAt
    have hr := hf.congr (fun s hs ↦ congrArg (fun L : Z →L[ℝ] Z ↦ L (Wc θ)) (hF0 θ s hs).symm)
    exact (by simpa only [uIcc_of_le zero_le_one] using hr :
      ContinuousOn (fun s : ℝ ↦ fderiv ℝ f ((s*ε) • Wc θ) (Wc θ)) (uIcc (0:ℝ) 1)).intervalIntegrable
  have hDiff (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ f ((s*ε) • Wc θ)-fderiv ℝ f 0‖ ≤ D*‖(s*ε) • Wc θ‖ := by
    have hDer (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) :
        HasDerivAt (fun u : ℝ ↦ J (φ x₀ θ u)) (J₁ (φ x₀ θ r) (0,ε • Wc θ)) r := by
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1,hr.2.trans hs.2⟩
      have h := (hJet _ D hD (hField x₀ hx₀ θ r hr').1 (hField x₀ hx₀ θ r hr').2).1
      have hφ : HasDerivAt (φ x₀ θ) ((0 : ℝ),ε • Wc θ) r := by
        change HasDerivAt (fun s : ℝ ↦ (q x₀,z (q x₀)+(s*ε) • Wc θ))
          ((0 : ℝ),ε • Wc θ) r
        have hd := (((hasDerivAt_id r).mul_const ε).smul_const (Wc θ)).const_add (z (q x₀))
        simpa only [one_mul,id_eq] using (hasDerivAt_const r (q x₀)).prodMk hd
      exact h.comp_hasDerivAt r hφ
    have hJnorm (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) :
        ‖J₁ (φ x₀ θ r) (0,ε • Wc θ)‖ ≤ D * ‖ε • Wc θ‖ := by
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1,hr.2.trans hs.2⟩
      have h := (hJet _ D hD (hField x₀ hx₀ θ r hr').1 (hField x₀ hx₀ θ r hr').2).2.2.2.1
      exact ((J₁ (φ x₀ θ r)).le_opNorm _).trans (by
        rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have hMV := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hDer r hr).hasDerivWithinAt) hJnorm ⟨le_rfl,hs.1⟩ ⟨hs.1,le_rfl⟩
    have hFzero : J (φ x₀ θ 0) = fderiv ℝ f 0 := by
      simpa only [zero_mul,zero_smul] using hF0 θ 0 ⟨le_rfl,zero_le_one⟩
    rw [← hF0 θ s hs,← hFzero]
    simpa only [sub_zero,Real.norm_eq_abs,norm_smul,abs_mul,abs_of_nonneg hs.1,abs_of_pos hε,
      mul_assoc,mul_left_comm,mul_comm] using hMV
  have hCenter := prescribedHopfCenterBound X Z G z q₀ omega ε profiles hZero
    (hDH x₀ hx₀).1 (hDH 0 hxZero).1 (hW _ hx₀) hInt hDiff
  rw [abs_of_pos hε] at hCenter
  exact ⟨fun x hx ↦ (hDH x hx).1,
    prescribedLiteralNewtonFromJoint X Z G z q₀ omega profiles D₀ DH hInv hD₀ hCenter hDH hLip⟩

end ForsytheCG

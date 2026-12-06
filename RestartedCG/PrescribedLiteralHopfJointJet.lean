module

public import RestartedCG.PrescribedLiteralHopfJointJetStatement
public import RestartedCG.PeriodicRayL2Jet
public import RestartedCG.AffineFrequencyDifferential
public import RestartedCG.PrescribedHopfRayBounds

@[expose] public section


open MeasureTheory Set
open scoped ENNReal

namespace ForsytheCG

private theorem dyadicPos (n : ℤ) : 0 < supplementDyadic n := zpow_pos (by norm_num) _

set_option maxHeartbeats 1300000 in
theorem prescribedLiteralHopfJointJet : PrescribedLiteralHopfJointJet := by
  classical
  intro X Z _ _ _ _ G z q ω profiles E U Y H D w pmax qmax C
    S E' ψ' f g hE' hψ' hErep hPoint hg hTaylor hLip
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (mul_nonneg (dyadicPos _).le (add_nonneg (sq_nonneg _) (dyadicPos _).le)) (dyadicPos _).le)
    (mul_nonneg (mul_nonneg (by norm_num) (dyadicPos _).le) (dyadicPos _).le)
  let V := fun x ↦ ContinuousMap.toLp 2 (volume : Measure PrescribedPeriodCircle) ℝ (f x)
  obtain ⟨L,hL,hLips⟩ := periodicRayL2Jet U Z S f g C hC hg hTaylor hLip
  let first : U →L[ℝ] X := (ContinuousLinearMap.fst ℝ X (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ)
  let ν : U →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ X (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ E ℝ))
  let velocityLinear := E'.comp first
  have hν : ‖ν‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.1.2.2‖ ≤ 1*‖x‖
    rw [one_mul]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hvelocityLinear : ‖velocityLinear‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖E' x.1.1‖ ≤ 1*‖x‖
    rw [one_mul]
    have hx : ‖x.1.1‖ ≤ ‖x‖ := (le_max_left _ _).trans (le_max_left _ _)
    exact (E'.le_opNorm _).trans (by simpa only [one_mul] using
      (mul_le_mul hE' hx (norm_nonneg _) zero_le_one))
  let F := fun x : U ↦ (ω+ν x) • (ψ'+velocityLinear x)
  let DF := fun x : U ↦ (ω+ν x) • velocityLinear + ν.smulRight (ψ'+velocityLinear x)
  obtain ⟨hF,hFlip⟩ := affineFrequencyDifferential U Y ν velocityLinear ψ' ω hν hvelocityLinear
  let HF := fun x : U ↦ F x-V x
  have hRep (x : U) (hx : x ∈ S) :
      (HF x : PrescribedPeriodCircle → Z) =ᵐ[volume] prescribedHopfPointwise G z q ω profiles x.1 x.2 := by
    have hr := ContinuousMap.coeFn_toLp (volume : Measure PrescribedPeriodCircle) (f x) (p := 2) (𝕜 := ℝ)
    have hAdd := Lp.coeFn_add ψ' (velocityLinear x)
    have hSmul := Lp.coeFn_smul (ω+ν x) (ψ'+velocityLinear x)
    have hSub := Lp.coeFn_sub ((ω+ν x) • (ψ'+velocityLinear x)) (V x)
    filter_upwards [hr,hAdd,hSmul,hSub,hψ',hErep x.1.1] with θ hRay hPlus hScale hMinus hψ hEx
    change (F x-V x) θ = _
    rw [show (F x-V x) θ = (F x) θ-(V x) θ from hMinus]
    rw [show (F x) θ = (ω+ν x) • (ψ'+velocityLinear x) θ from hScale]
    rw [show (ψ'+velocityLinear x : Y) θ = ψ' θ+(velocityLinear x) θ from hPlus]
    change (ω+x.1.2.2) • ((ψ' : PrescribedPeriodCircle → Z) θ+(E' x.1.1 : PrescribedPeriodCircle → Z) θ)
      -(ContinuousMap.toLp 2 (volume : Measure PrescribedPeriodCircle) ℝ (f x)) θ = _
    rw [hRay,hψ,hEx,hPoint x hx θ]
    rfl
  have hMem (x : U) (hx : x ∈ S) :
      MemLp (prescribedHopfPointwise G z q ω profiles x.1 x.2) 2 volume :=
    (memLp_congr_ae (hRep x hx)).mp (Lp.memLp (HF x))
  have hEq (x : U) (hx : x ∈ S) : HF x = H x := by
    unfold H prescribedHopfOperator
    rw [dif_pos (hMem x hx)]
    apply Lp.ext
    exact (hRep x hx).trans (hMem x hx).coeFn_toLp.symm
  let DH := fun x : U ↦ DF x-L x
  refine ⟨DH,?_,?_⟩
  · intro x hx
    have hHF : HasFDerivWithinAt HF (DH x) S x :=
      (hF x).hasFDerivWithinAt.sub (hL x hx)
    exact ⟨hMem x hx,hHF.congr (fun y hy ↦ (hEq y hy).symm) (hEq x hx).symm⟩
  · intro x hx y hy
    have he : DH y-DH x = (DF y-DF x)-(L y-L x) := by dsimp only [DH]; abel
    rw [he]
    calc
      _ ≤ ‖DF y-DF x‖+‖L y-L x‖ := norm_sub_le _ _
      _ ≤ 2*‖y-x‖+(Real.sqrt (2*Real.pi)*C)*‖y-x‖ := add_le_add (hFlip x y) (hLips x hx y hy)
      _ = (Real.sqrt (2*Real.pi)*C+2)*‖y-x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right prescribedHopfRayBounds.2.2.1.le (norm_nonneg _)

end ForsytheCG

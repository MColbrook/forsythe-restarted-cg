module

public import RestartedCG.PrescribedPeriodicHopfRayAssemblyStatement
public import RestartedCG.PrescribedLiteralHopfJointJet
public import RestartedCG.PeriodicRayProfiles
public import RestartedCG.PrescribedHopfRayJet
public import RestartedCG.HopfRayArgument
public import RestartedCG.DirectionalDerivativeBounds

@[expose] public section


open MeasureTheory Set

namespace ForsytheCG

private theorem dyadicPos (n : ℤ) : 0 < supplementDyadic n := zpow_pos (by norm_num) _

set_option maxHeartbeats 1500000 in
theorem prescribedPeriodicHopfRayAssembly : PrescribedPeriodicHopfRayAssembly := by
  intro X Z _ _ _ _ _ G z z₁ z₂ q₀ ω profiles E U Y H p e q D w pmax qmax C S W₁ E' ψ' J J₁ J₂ W φ f L
    hS hE' hψ' hErep hW₁ hWrep hW hZ hJ hContF hContL hInt
  have hp : ‖p‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.1.2.1‖ ≤ 1*‖x‖
    rw [one_mul]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have he : ‖e‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x.2‖ ≤ 1*‖x‖
    rw [one_mul]
    exact le_max_right _ _
  have hd : 0 ≤ D := (dyadicPos _).le
  have hw : 0 ≤ w := (dyadicPos _).le
  have hp₀ : 0 ≤ pmax := (dyadicPos _).le
  let M := D + D*pmax*w
  have hM : 0 ≤ M := add_nonneg hd (mul_nonneg (mul_nonneg hd hp₀) hw)
  have hPhi (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    prescribedHopfRayArgument U Z p e (W₁ θ) (profiles.mode θ) z z₁ z₂ q₀ s x hs hp he (hW₁ θ)
      (hW x hx θ) (hZ x hx).1 (hZ x hx).2.1 (hZ x hx).2.2.1
      (hZ x hx).2.2.2.1 (hZ x hx).2.2.2.2
  have hCap (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖L θ s x‖ ≤ M := by
    apply continuousLinearMap_norm_le_of_unit _ _ hM
    intro u hu
    let φ₁ := hopfRayArgumentFirst p e (W₁ θ) (profiles.mode θ) z₁ q₀ s x
    have hX : ‖φ₁ u‖ ≤ pmax := by
      exact (φ₁.le_opNorm u).trans (by simpa only [mul_one] using
        (mul_le_mul (hPhi x hx θ s hs).2.1.le hu (norm_nonneg _) hp₀))
    have hV : ‖W₁ θ u‖ ≤ 1 := (W₁ θ).le_opNorm u |>.trans (by
      simpa only [one_mul] using (mul_le_mul (hW₁ θ) hu (norm_nonneg _) zero_le_one))
    have hK : ‖J₁ (φ θ s x) (φ₁ u)‖ ≤ D*pmax := ((J₁ (φ θ s x)).le_opNorm _).trans
      (mul_le_mul (hJ x hx θ s hs).2.2.2.2.1 hX (norm_nonneg _) hd)
    change ‖J (φ θ s x) (W₁ θ u)+J₁ (φ θ s x) (φ₁ u) (W θ x)‖ ≤ _
    calc
      _ ≤ ‖J (φ θ s x) (W₁ θ u)‖ + ‖J₁ (φ θ s x) (φ₁ u) (W θ x)‖ := norm_add_le _ _
      _ ≤ D*1 + (D*pmax)*w := add_le_add
        (((J (φ θ s x)).le_opNorm _).trans
          (mul_le_mul (hJ x hx θ s hs).2.2.2.1 hV (norm_nonneg _) hd))
        (((J₁ (φ θ s x) (φ₁ u)).le_opNorm _).trans
          (mul_le_mul hK (hW x hx θ) (norm_nonneg _) (mul_nonneg hd hp₀)))
      _ = _ := by rw [mul_one]
  obtain ⟨F,DF,hF,hDF,hUniform⟩ := periodicRayProfiles U Z S (fun x θ s ↦ f θ s x)
    (fun x θ s ↦ L θ s x) hContF hContL hInt (fun x hx ↦ ⟨M,hM,hCap x hx⟩)
  have hFInt (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) :
      IntervalIntegrable (fun s ↦ f θ s x) volume 0 1 := by
    have hh : ContinuousOn (fun s ↦ f θ s x) (Icc (0 : ℝ) 1) :=
      (hContF x hx).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ ⟨mem_univ _,hs⟩)
    exact (by simpa only [uIcc_of_le zero_le_one] using hh
        : ContinuousOn (fun s ↦ f θ s x) (uIcc (0 : ℝ) 1)).intervalIntegrable
  have hJet (θ : PrescribedPeriodCircle) :=
    prescribedHopfRayJet U Z S p e (W₁ θ) (profiles.mode θ) z z₁ z₂ q₀ J J₁ J₂ hS hp he (hW₁ θ)
      (fun x hx ↦ ⟨hW x hx θ,hZ x hx⟩)
      (fun s hs x hx ↦ ⟨(hJ x hx θ s hs).2.1,(hJ x hx θ s hs).2.2.1,
        (hJ x hx θ s hs).2.2.2.2.1,(hJ x hx θ s hs).2.2.2.2.2⟩)
      (fun x hx ↦ ⟨hFInt x hx θ,hInt x hx θ⟩)
  have hFExact (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) :
      F x θ = prescribedHopfRayPointwise G z q₀ profiles x θ := by
    rw [hF x hx θ,prescribedHopfRayPointwise]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
    have he : W θ x = profiles.mode θ+profiles.perturbation x.1.1 θ := by
      change profiles.mode θ+W₁ θ x = _
      rw [hWrep θ x]
    change J (φ θ s x) (W θ x) = _
    rw [(hJ x hx θ s hs').1,he]
  exact prescribedLiteralHopfJointJet X Z G z q₀ ω profiles S E' ψ' F DF hE' hψ' hErep hFExact hUniform
    (fun x hx y hy θ ↦ by rw [hF x hx θ,hF y hy θ,hDF x hx θ]; exact (hJet θ).2 x hx y hy)
    (fun x hx y hy θ ↦ by rw [hDF x hx θ,hDF y hy θ]; exact (hJet θ).1 x hx y hy)

end ForsytheCG

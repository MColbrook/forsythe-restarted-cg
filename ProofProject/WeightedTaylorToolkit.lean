module

public import ProofProject.CubicRemainder

@[expose] public section


/-!
# Taylor estimates along a weight-one/weight-two scaling

The variables split into a weight-one core and weight-two external
variables. This module gives the two finite-dimensional Taylor facts used
to turn ordinary smoothness into the required weighted orders.
-/

namespace ProofProject

open Asymptotics Filter Set

variable {X Y F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem pow_smul_isBigO (n : ℕ) (v : F) :
    (fun t : ℝ ↦ t ^ n • v) =O[nhds 0] (fun t : ℝ ↦ t ^ n) := by
  apply IsBigO.of_bound ‖v‖
  exact Filter.Eventually.of_forall fun t ↦ by
    simp [norm_smul, Real.norm_eq_abs, mul_comm]

private theorem pow_four_smul_isBigO_three (v : F) :
    (fun t : ℝ ↦ t ^ 4 • v) =O[nhds 0] (fun t : ℝ ↦ t ^ 3) :=
  (pow_smul_isBigO 4 v).trans (isLittleO_pow_pow (by omega)).isBigO

private theorem half_bilinear_cross
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] F) (t : ℝ) (a b : E) :
    (2 : ℝ)⁻¹ • B (t • a) (t ^ 2 • b) =
      t ^ 3 • ((2 : ℝ)⁻¹ • B a b) := by
  simp only [map_smul, smul_apply, smul_smul]
  congr 1
  ring

private theorem half_bilinear_cross_rev
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] F) (t : ℝ) (a b : E) :
    (2 : ℝ)⁻¹ • B (t ^ 2 • a) (t • b) =
      t ^ 3 • ((2 : ℝ)⁻¹ • B a b) := by
  simp only [map_smul, smul_apply, smul_smul]
  congr 1
  ring

private theorem half_bilinear_four
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] F) (t : ℝ) (a b : E) :
    (2 : ℝ)⁻¹ • B (t ^ 2 • a) (t ^ 2 • b) =
      t ^ 4 • ((2 : ℝ)⁻¹ • B a b) := by
  simp only [map_smul, smul_apply, smul_smul]
  congr 1
  ring

/-- Vanishing of the first derivative in all weight-one directions raises
the usual first-order Taylor estimate to weighted order two. -/
theorem weightedQuadraticAlongScaling_of_coreFirstZero
    (f : (X × Y) → F)
    (hf : ContDiffAt ℝ 2 f 0)
    (hzero : f 0 = 0)
    (hcoreFirst : ∀ x : X, (fderiv ℝ f 0) (x, 0) = 0)
    (x : X) (y : Y) :
    (fun t : ℝ ↦ f (t • x, t ^ 2 • y)) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 2) := by
  let phi : ℝ → X × Y := fun t ↦ (t • x, t ^ 2 • y)
  let L : (X × Y) →L[ℝ] F := fderiv ℝ f 0
  have hphiZero : phi 0 = 0 := by simp [phi]
  have hphiTendsto : Tendsto phi (nhds 0) (nhds 0) := by
    have h := (by fun_prop : ContinuousAt phi 0)
    change Tendsto phi (nhds 0) (nhds (phi 0)) at h
    rw [hphiZero] at h
    exact h
  have hphiLinear : phi =O[nhds 0] (fun t : ℝ ↦ t) := by
    have h := (by fun_prop : DifferentiableAt ℝ phi 0).isBigO_sub
    simpa only [hphiZero, sub_zero] using h
  have hphiNormSq : (fun t ↦ ‖phi t‖ ^ 2) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 2) := by
    simpa only [Real.norm_eq_abs] using hphiLinear.norm_left.pow 2
  have htaylor := ContDiffAt.quadratic_remainder_isBigO hf
  have hresidual : (fun t ↦ f (phi t) - L (phi t)) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 2) := by
    have hc := htaylor.comp_tendsto hphiTendsto
    have hright : ((fun w : X × Y ↦ ‖w - 0‖ ^ 2) ∘ phi) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 2) :=
      hphiNormSq.congr (fun t ↦ by simp) (fun _ ↦ rfl)
    exact (hc.trans hright).congr (fun t ↦ by
      simp only [Function.comp_apply, hzero, sub_zero, L]) (fun _ ↦ rfl)
  have hlinear : (fun t ↦ L (phi t)) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 2) := by
    apply (pow_smul_isBigO 2 (L (0, y))).congr
        (g₁ := fun t : ℝ ↦ t ^ 2)
    · intro t
      have hsplit : phi t = t • (x, 0) + t ^ 2 • (0, y) := by
        simp [phi]
      rw [hsplit, map_add, map_smul, map_smul, hcoreFirst]
      simp
    · intro t
      rfl
  exact (hresidual.add hlinear).congr (fun t ↦ by
    change f (phi t) - L (phi t) + L (phi t) = f (t • x, t ^ 2 • y)
    change f (phi t) - L (phi t) + L (phi t) = f (phi t)
    abel) (fun _ ↦ rfl)

/-- A function with zero constant and first jets has weighted order three
when its restriction to the weight-one face already has ordinary cubic
order. -/
theorem weightedCubicAlongScaling_of_coreCubic
    (f : (X × Y) → F)
    (hf : ContDiffAt ℝ 3 f 0)
    (hzero : f 0 = 0)
    (hfirst : ∀ w, (fderiv ℝ f 0) w = 0)
    (hcore : (fun x : X ↦ f (x, 0)) =O[nhds 0]
      (fun x : X ↦ ‖x‖ ^ 3))
    (x : X) (y : Y) :
    (fun t : ℝ ↦ f (t • x, t ^ 2 • y)) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 3) := by
  let phi : ℝ → X × Y := fun t ↦ (t • x, t ^ 2 • y)
  let psi : ℝ → X × Y := fun t ↦ (t • x, 0)
  let eta : ℝ → X × Y := fun t ↦ (0, t ^ 2 • y)
  let H : (X × Y) →L[ℝ] (X × Y) →L[ℝ] F :=
    fderiv ℝ (fderiv ℝ f) 0
  have hphiZero : phi 0 = 0 := by simp [phi]
  have hpsiZero : psi 0 = 0 := by simp [psi]
  have hphiTendsto : Tendsto phi (nhds 0) (nhds 0) := by
    have h := (by fun_prop : ContinuousAt phi 0)
    change Tendsto phi (nhds 0) (nhds (phi 0)) at h
    rw [hphiZero] at h
    exact h
  have hpsiTendsto : Tendsto psi (nhds 0) (nhds 0) := by
    have h := (by fun_prop : ContinuousAt psi 0)
    change Tendsto psi (nhds 0) (nhds (psi 0)) at h
    rw [hpsiZero] at h
    exact h
  have hphiLinear : phi =O[nhds 0] (fun t : ℝ ↦ t) := by
    have h := (by fun_prop : DifferentiableAt ℝ phi 0).isBigO_sub
    simpa only [hphiZero, sub_zero] using h
  have hpsiLinear : psi =O[nhds 0] (fun t : ℝ ↦ t) := by
    have h := (by fun_prop : DifferentiableAt ℝ psi 0).isBigO_sub
    simpa only [hpsiZero, sub_zero] using h
  have hphiNormCube : (fun t ↦ ‖phi t‖ ^ 3) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 3) := by
    simpa only [Real.norm_eq_abs] using hphiLinear.norm_left.pow 3
  have hpsiNormCube : (fun t ↦ ‖psi t‖ ^ 3) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 3) := by
    simpa only [Real.norm_eq_abs] using hpsiLinear.norm_left.pow 3
  have htaylor := ContDiffAt.cubic_remainder_fderiv_isBigO hf
  have hresPhi :
      (fun t ↦ f (phi t) - (2 : ℝ)⁻¹ • H (phi t) (phi t)) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 3) := by
    have hc := htaylor.comp_tendsto hphiTendsto
    have hright : ((fun w : X × Y ↦ ‖w - 0‖ ^ 3) ∘ phi) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 3) :=
      hphiNormCube.congr (fun t ↦ by simp) (fun _ ↦ rfl)
    have hc' := hc.trans hright
    exact hc'.congr (fun t ↦ by
      simp only [Function.comp_apply, hzero, sub_zero, hfirst, H])
      (fun _ ↦ rfl)
  have hresPsi :
      (fun t ↦ f (psi t) - (2 : ℝ)⁻¹ • H (psi t) (psi t)) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 3) := by
    have hc := htaylor.comp_tendsto hpsiTendsto
    have hright : ((fun w : X × Y ↦ ‖w - 0‖ ^ 3) ∘ psi) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 3) :=
      hpsiNormCube.congr (fun t ↦ by simp) (fun _ ↦ rfl)
    have hc' := hc.trans hright
    exact hc'.congr (fun t ↦ by
      simp only [Function.comp_apply, hzero, sub_zero, hfirst, H])
      (fun _ ↦ rfl)
  have hcoreCurve : (fun t ↦ f (psi t)) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 3) := by
    have ht : Tendsto (fun t : ℝ ↦ t • x) (nhds 0) (nhds 0) := by
      have hc := (by fun_prop : ContinuousAt (fun t : ℝ ↦ t • x) 0)
      change Tendsto (fun t : ℝ ↦ t • x) (nhds 0) (nhds (0 • x)) at hc
      simpa using hc
    have hc := hcore.comp_tendsto ht
    have hright : (fun t : ℝ ↦ ‖t • x‖ ^ 3) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 3) := by
      apply IsBigO.of_bound (‖x‖ ^ 3)
      exact Filter.Eventually.of_forall fun t ↦ by
        simp [norm_smul, Real.norm_eq_abs, mul_pow, mul_comm]
    exact (hc.trans hright).congr (fun t ↦ by rfl) (fun _ ↦ rfl)
  have hcoreH : (fun t ↦ (2 : ℝ)⁻¹ • H (psi t) (psi t)) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 3) :=
    (hcoreCurve.sub hresPsi).congr (fun t ↦ by abel) (fun _ ↦ rfl)
  have hcrossOne :
      (fun t ↦ (2 : ℝ)⁻¹ • H (psi t) (eta t)) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 3) := by
    apply (pow_smul_isBigO 3 ((2 : ℝ)⁻¹ • H (x, 0) (0, y))).congr
        (g₁ := fun t : ℝ ↦ t ^ 3)
    · intro t
      have hp : psi t = t • (x, 0) := by simp [psi]
      have he : eta t = t ^ 2 • (0, y) := by simp [eta]
      rw [hp, he]
      exact (half_bilinear_cross H t (x, 0) (0, y)).symm
    · intro t
      rfl
  have hcrossTwo :
      (fun t ↦ (2 : ℝ)⁻¹ • H (eta t) (psi t)) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 3) := by
    apply (pow_smul_isBigO 3 ((2 : ℝ)⁻¹ • H (0, y) (x, 0))).congr
        (g₁ := fun t : ℝ ↦ t ^ 3)
    · intro t
      have hp : psi t = t • (x, 0) := by simp [psi]
      have he : eta t = t ^ 2 • (0, y) := by simp [eta]
      rw [hp, he]
      exact (half_bilinear_cross_rev H t (0, y) (x, 0)).symm
    · intro t
      rfl
  have hextH :
      (fun t ↦ (2 : ℝ)⁻¹ • H (eta t) (eta t)) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 3) := by
    apply (pow_four_smul_isBigO_three ((2 : ℝ)⁻¹ • H (0, y) (0, y))).congr
        (g₁ := fun t : ℝ ↦ t ^ 3)
    · intro t
      have he : eta t = t ^ 2 • (0, y) := by simp [eta]
      rw [he]
      exact (half_bilinear_four H t (0, y) (0, y)).symm
    · intro t
      rfl
  have hquadratic :
      (fun t ↦ (2 : ℝ)⁻¹ • H (phi t) (phi t)) =O[nhds 0]
        (fun t : ℝ ↦ t ^ 3) := by
    apply (((hcoreH.add hcrossOne).add hcrossTwo).add hextH).congr
        (g₁ := fun t : ℝ ↦ t ^ 3)
    · intro t
      have hsum : phi t = psi t + eta t := by
        simp [phi, psi, eta]
      rw [hsum]
      simp only [map_add, add_apply]
      module
    · intro t
      rfl
  exact (hresPhi.add hquadratic).congr (fun t ↦ by
    change f (phi t) - _ + _ = f (t • x, t ^ 2 • y)
    change f (phi t) - _ + _ = f (phi t)
    abel) (fun _ ↦ rfl)

end ProofProject

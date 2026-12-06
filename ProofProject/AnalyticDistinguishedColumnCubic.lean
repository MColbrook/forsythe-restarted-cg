module

public import ProofProject.CubicRemainder
public import ProofProject.SixNodeActualCurvatureResponseBridge

@[expose] public section


/-!
# Cubic remainder from a stable distinguished derivative column

This is the dimension-uniform analytic Taylor lemma behind the mixed
Hessian cancellation. A function vanishes along every tangent line, its
distinguished derivative column vanishes along the tangent sheet, and its
pure distinguished Hessian is prescribed. These facts determine the full
quadratic jet and leave a cubic remainder.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter

set_option maxHeartbeats 6000000

/-- Vanishing on the tangent sheet together with stability of the
distinguished derivative column eliminates every quadratic term except the
prescribed pure distinguished one. -/
theorem analytic_sub_pureDistinguishedQuadratic_isBigO_cubic
    {m : ℕ} (hm : 0 < m)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : (Fin m → ℝ) → F) (v : F)
    (hanalytic : AnalyticAt ℝ f 0)
    (hzero : f 0 = 0)
    (hfirst : fderiv ℝ f 0 = 0)
    (htangent : ∀ t : Fin m → ℝ, t ⟨0, hm⟩ = 0 →
      (fun s : ℝ ↦ f (s • t)) =ᶠ[nhds 0] fun _ ↦ 0)
    (hstable : ∀ᶠ x in nhds (0 : Fin m → ℝ),
      x ⟨0, hm⟩ = 0 →
        (fderiv ℝ f x) (Pi.single ⟨0, hm⟩ 1) = 0)
    (hpure : (2 : ℝ)⁻¹ •
      (fderiv ℝ (fderiv ℝ f) 0)
        (Pi.single ⟨0, hm⟩ 1) (Pi.single ⟨0, hm⟩ 1) = v) :
    (fun x : Fin m → ℝ ↦ f x - x ⟨0, hm⟩ ^ 2 • v) =O[nhds 0]
      (fun x : Fin m → ℝ ↦ ‖x‖ ^ 3) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let e : Fin m → ℝ := Pi.single i₀ 1
  let H := fderiv ℝ (fderiv ℝ f) 0
  let tangent : (Fin m → ℝ) → (Fin m → ℝ) :=
    fun x ↦ x - x i₀ • e
  have hsmooth : ContDiffAt ℝ 3 f 0 := hanalytic.contDiffAt
  have hHsymm (x y : Fin m → ℝ) : H x y = H y x := by
    have htwo : ContDiffAt ℝ 2 f 0 := hanalytic.contDiffAt
    exact (htwo.isSymmSndFDerivAt (by norm_num)) x y
  have heval : e i₀ = 1 := by simp [e]
  have htangentZero (x : Fin m → ℝ) : tangent x i₀ = 0 := by
    simp [tangent, heval]
  have htangentH (t : Fin m → ℝ) (ht : t i₀ = 0) :
      H t t = 0 := by
    have hhess :=
      fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine
        (hanalytic.contDiffAt (n := 2)) (v := t)
    have heq :
        (fun s : ℝ ↦ f (sixNodeCoordinateLine 0 t s)) =ᶠ[nhds 0]
          fun _ ↦ 0 := by
      simpa [sixNodeCoordinateLine] using htangent t (by simpa only [i₀] using ht)
    rw [heq.iteratedDeriv_eq 2] at hhess
    change H t t = 0
    simpa using hhess
  have hmixed (t : Fin m → ℝ) (ht : t i₀ = 0) : H e t = 0 := by
    let D := fderiv ℝ f
    let line : ℝ → (Fin m → ℝ) := fun s ↦ s • t
    have hD1 : ContDiffAt ℝ 1 D 0 := by
      exact (hanalytic.contDiffAt (n := 2)).fderiv_right
        (m := 1) (by norm_num)
    have hline : HasDerivAt line t 0 := by
      simpa [line] using (hasDerivAt_id (x := (0 : ℝ))).smul_const t
    have hlineZero : line 0 = 0 := by simp [line]
    have hDline : HasDerivAt (fun s ↦ D (line s)) (H t) 0 := by
      exact hD1.differentiableAt (by norm_num)
        |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hlineZero.symm
    have he : HasDerivAt (fun _ : ℝ ↦ e)
        (0 : Fin m → ℝ) 0 := hasDerivAt_const 0 e
    have hcolumn : HasDerivAt (fun s ↦ D (line s) e) (H t e) 0 := by
      simpa using hDline.clm_apply he
    have hlineTendsto : Tendsto line (nhds 0) (nhds 0) := by
      simpa only [hlineZero] using hline.continuousAt.tendsto
    have hevent : (fun s ↦ D (line s) e) =ᶠ[nhds 0] fun _ ↦ (0 : F) := by
      filter_upwards [hlineTendsto.eventually hstable] with s hs
      have hsheet : line s i₀ = 0 := by
        change s * t i₀ = 0
        rw [ht, mul_zero]
      simpa only [D, e, i₀] using hs hsheet
    have hconst : HasDerivAt (fun s ↦ D (line s) e) 0 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) (0 : F)).congr_of_eventuallyEq hevent
    have hte : H t e = 0 := hcolumn.unique hconst
    exact (hHsymm e t).trans hte
  have hquadratic (x : Fin m → ℝ) :
      (2 : ℝ)⁻¹ • H x x = x i₀ ^ 2 • v := by
    let t := tangent x
    let u := x i₀
    have hx : x = u • e + t := by
      dsimp only [t, u, tangent]
      module
    have ht0 : t i₀ = 0 := htangentZero x
    have htt : H t t = 0 := htangentH t ht0
    have het : H e t = 0 := hmixed t ht0
    have hte : H t e = 0 := by rw [hHsymm t e, het]
    have hpure' : (2 : ℝ)⁻¹ • H e e = v := by
      simpa only [H, e, i₀] using hpure
    calc
      (2 : ℝ)⁻¹ • H x x =
          (2 : ℝ)⁻¹ • (u ^ 2 • H e e) := by
            rw [hx]
            simp only [map_add, map_smul, add_apply, smul_apply]
            rw [htt, het, hte]
            module
      _ = u ^ 2 • ((2 : ℝ)⁻¹ • H e e) := by module
      _ = u ^ 2 • v := by rw [hpure']
  have htaylor := ContDiffAt.cubic_remainder_fderiv_isBigO hsmooth
  have heq :
      (fun x : Fin m → ℝ ↦
        f x - f 0 - (fderiv ℝ f 0) (x - 0) -
          (2 : ℝ)⁻¹ • H (x - 0) (x - 0)) =
      fun x ↦ f x - x i₀ ^ 2 • v := by
    funext x
    rw [hzero, hfirst, hquadratic]
    simp
  rw [heq] at htaylor
  simpa only [i₀, sub_zero] using htaylor

end

end ProofProject

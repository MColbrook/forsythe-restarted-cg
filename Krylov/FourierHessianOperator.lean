module
public import Krylov.FourierHessianProfiles

@[expose] public section
noncomputable section
namespace KrylovAnalysis.FourierHessian
open ForsytheCG ProofProject Set Filter MeasureTheory
open scoped Topology ContDiff

variable {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

def pointValue (G : ℝ → Z → Z) (z : ℝ → Z) (q : ℝ) (v : Inputs Z) : Z :=
  fderiv ℝ (prescribedTranslatedField G z q v.1.1) ((v.2.2*v.1.2) • v.2.1) v.2.1

omit [CompleteSpace Z] in
theorem pointValueSmooth (G : ℝ → Z → Z) (z : ℝ → Z) (q : ℝ) (v : Inputs Z)
    (hz : ContDiffAt ℝ 2 z (q+v.1.1))
    (hF : ContDiffAt ℝ 3 (Function.uncurry G)
      (q+v.1.1,z (q+v.1.1)+(v.2.2*v.1.2) • v.2.1)) :
    ContDiffAt ℝ 2 (pointValue G z q) v := by
  let Q := fun u : Inputs Z ↦ q+u.1.1
  let φ := fun u : Inputs Z ↦ (Q u,z (Q u)+(u.2.2*u.1.2) • u.2.1)
  have hQ : ContDiff ℝ 2 Q := by unfold Q; fun_prop
  have hZ := hz.comp (f := Q) v hQ.contDiffAt
  have hrest : ContDiff ℝ 2 (fun u : Inputs Z ↦ (u.2.2*u.1.2) • u.2.1) := by fun_prop
  have hφ : ContDiffAt ℝ 2 φ v := hQ.contDiffAt.prodMk (hZ.add hrest.contDiffAt)
  let J := fderiv ℝ (Function.uncurry G)
  let P : ((ℝ × Z) →L[ℝ] Z) →L[ℝ] (Z →L[ℝ] Z) :=
    (ContinuousLinearMap.compL ℝ Z (ℝ × Z) Z).flip (.inr ℝ ℝ Z)
  have hJ : ContDiffAt ℝ 2 J (φ v) := hF.fderiv_right (by norm_num)
  have hW : ContDiff ℝ 2 (fun u : Inputs Z ↦ u.2.1) := by fun_prop
  have hPJ := P.contDiff.contDiffAt.comp v (hJ.comp v hφ)
  apply (hPJ.clm_apply hW.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hφ.continuousAt.eventually (hF.eventually (by norm_num))] with u hu
  exact congrArg (fun L : Z →L[ℝ] Z ↦ L u.2.1)
    (literalRayFromJointDerivative Z G z q u.1.1 ((u.2.2*u.1.2) • u.2.1) _
      (hu.differentiableAt (by norm_num)).hasFDerivAt)

omit [CompleteSpace Z] in
/-- Smooth dependence of the integrand on the ray gives a smooth periodic residual in L² by
Bochner integration. -/
theorem hopfOperatorOfProfile (G : ℝ → Z → Z) (z : ℝ → Z) (q omega : ℝ)
    (profiles : PrescribedHopfProfiles X Z)
    (E₀ : X →L[ℝ] C(PrescribedPeriodCircle,Z))
    (E' : X →L[ℝ] PrescribedStateL2 Z) (ψ' : PrescribedStateL2 Z)
    (hm : Continuous profiles.mode)
    (he : ∀ h θ, E₀ h θ = profiles.perturbation h θ)
    (hmode : (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative)
    (hpert : ∀ h, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h)
    (x : Variables X) (g : Variables X → C(K,Z))
    (hg : ContDiffAt ℝ 2 g x)
    (heq : ∀ᶠ y in 𝓝 x, ∀ k, g y k = pointValue G z q
      (inputs ⟨profiles.mode,hm⟩ E₀ y k)) :
    ContDiffAt ℝ 2 (fun y : Variables X ↦ prescribedHopfOperator G z q omega profiles y.1 y.2) x := by
  let Y := PrescribedStateL2 Z
  let ray := fun y ↦ rayIntegral (g y)
  let R := fun y ↦ ContinuousMap.toLp 2 (volume : Measure PrescribedPeriodCircle) ℝ (ray y)
  let V := fun y : Variables X ↦ (omega+y.1.2.2) • (ψ'+E' y.1.1)
  have hR := (ContinuousMap.toLp 2 (volume : Measure PrescribedPeriodCircle) ℝ (E := Z)).contDiff.contDiffAt.comp x
    ((rayIntegral (Z := Z)).contDiff.contDiffAt.comp x hg)
  have hV : ContDiff ℝ 2 V := by unfold V; fun_prop
  apply (hV.contDiffAt.sub (show ContDiffAt ℝ 2 R x from hR)).congr_of_eventuallyEq
  filter_upwards [heq] with y hy
  have hRay (θ : PrescribedPeriodCircle) : ray y θ = prescribedHopfRayPointwise G z q profiles y θ := by
    unfold ray
    rw [rayIntegral_apply]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
    dsimp only
    rw [hy]
    change fderiv ℝ (prescribedTranslatedField G z q y.1.2.1)
      (((unitTimeProj s).val*y.2) • (profiles.mode θ+E₀ y.1.1 θ)) (profiles.mode θ+E₀ y.1.1 θ) = _
    rw [he, show (unitTimeProj s).val = s by exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs')]
  have hrep : (⇑(V y-R y : Y) : PrescribedPeriodCircle → Z) =ᵐ[volume]
      prescribedHopfPointwise G z q omega profiles y.1 y.2 := by
    have hL := ContinuousMap.coeFn_toLp (volume : Measure PrescribedPeriodCircle) (ray y) (p := 2) (𝕜 := ℝ)
    have hs := Lp.coeFn_sub (V y) (R y)
    have hv := Lp.coeFn_smul (omega+y.1.2.2) (ψ'+E' y.1.1)
    have ha := Lp.coeFn_add ψ' (E' y.1.1)
    filter_upwards [hL,hs,hv,ha,hmode,hpert y.1.1] with θ hl hsub hsm hadd hm' hp
    calc (V y-R y : Y) θ = (V y) θ - (R y) θ := hsub
         _ = (omega+y.1.2.2) • ((ψ'+E' y.1.1 : Y) θ) - (ray y) θ := by
           rw [show V y θ = (omega+y.1.2.2) • ((ψ'+E' y.1.1 : Y) θ) from hsm, show (R y) θ = _ from hl]
         _ = _ := by rw [show (ψ'+E' y.1.1 : Y) θ = ψ' θ+E' y.1.1 θ from hadd,hm',hp,hRay]; rfl
  have hmem := (memLp_congr_ae hrep).mp (Lp.memLp (V y-R y))
  unfold prescribedHopfOperator
  rw [dite_eq_left hmem]
  exact Lp.ext (hmem.coeFn_toLp.trans hrep.symm)

end KrylovAnalysis.FourierHessian

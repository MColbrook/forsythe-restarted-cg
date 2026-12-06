module

public import RestartedCG.QuarticExampleLiteralLinearizationStatement
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section


open MeasureTheory

namespace ForsytheCG

theorem prescribedLiteralHopfLinearization : PrescribedLiteralHopfLinearization := by
  intro X Z _ _ _ _ _ G equilibrium qStar ω profiles E E' ψ ψ' J J'
  dsimp only
  intro hψ hψ' hE hE' hJ hJ'
  let Y := PrescribedStateL2 Z
  let H := prescribedHopfOperator G equilibrium qStar ω profiles
  let L := prescribedL2Operator (Z := Z)
  let F (u : X × ℝ × ℝ) : Y :=
    (ω + u.2.2) • (ψ' + E' u.1) - L (J u.2.1) (ψ + E u.1)
  have hF (u : X × ℝ × ℝ) : H u 0 = F u := by
    let w : Y := ψ + E u.1
    let w' : Y := ψ' + E' u.1
    let Jy : Y := L (J u.2.1) w
    have hJw : (Jy : PrescribedPeriodCircle → Z) =ᵐ[volume] fun θ ↦ J u.2.1 (w θ) :=
      (J u.2.1).coeFn_compLp w
    have hSub := Lp.coeFn_sub ((ω + u.2.2) • w') Jy
    have hSmul := Lp.coeFn_smul (ω + u.2.2) w'
    have hRep : (F u : PrescribedPeriodCircle → Z) =ᵐ[volume]
        prescribedHopfPointwise G equilibrium qStar ω profiles u 0 := by
      filter_upwards [hψ, hψ', hE u.1, hE' u.1, Lp.coeFn_add ψ (E u.1),
        Lp.coeFn_add ψ' (E' u.1), hJw, hSub, hSmul] with θ hθ hθ' hu hu' hw hw' hJy hsub hsmul
      change ((ω + u.2.2) • w' - Jy : Y) θ = _
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hJy]
      simp only [Pi.add_apply, w, w'] at hw hw' ⊢
      rw [hw, hw', hθ, hθ', hu, hu']
      simp [prescribedHopfPointwise, hJ, intervalIntegral.integral_const]
    have hMem := (memLp_congr_ae hRep).mp (Lp.memLp (F u))
    unfold H prescribedHopfOperator
    rw [dif_pos hMem]
    apply Lp.ext
    exact hMem.coeFn_toLp.trans hRep.symm
  refine ⟨hF, by simpa only [F, Prod.fst_zero, Prod.snd_zero, add_zero, map_zero] using hF 0, ?_⟩
  change HasFDerivAt (fun u ↦ H u 0) _ 0
  rw [show (fun u ↦ H u 0) = F from funext hF]
  let h := ContinuousLinearMap.fst ℝ X (ℝ × ℝ)
  let p := ContinuousLinearMap.snd ℝ X (ℝ × ℝ)
  let μ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp p
  let ν := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp p
  have hν := (ν.hasFDerivAt (x := (0 : X × ℝ × ℝ))).const_add ω
  have hW := ((E.comp h).hasFDerivAt (x := (0 : X × ℝ × ℝ))).const_add ψ
  have hW' := ((E'.comp h).hasFDerivAt (x := (0 : X × ℝ × ℝ))).const_add ψ'
  have hL : HasDerivAt (fun a ↦ L (J a)) (L J') 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hJ'
  have hL₀ : HasDerivAt (fun a ↦ L (J a)) (L J') (μ (0 : X × ℝ × ℝ)) := by
    simpa only [map_zero] using hL
  have hJμ := hL₀.hasFDerivAt.comp 0 μ.hasFDerivAt
  have hDerivative := (hν.smul hW').sub (hJμ.clm_apply hW)
  let A : (X × ℝ × ℝ) →L[ℝ] Y :=
    (ω + ν 0) • E'.comp h + ν.smulRight (ψ' + (E'.comp h) 0) -
      ((L (J (μ 0))).comp (E.comp h) +
        ((ContinuousLinearMap.toSpanSingleton ℝ (L J')).comp μ).flip (ψ + (E.comp h) 0))
  change HasFDerivAt F A 0 at hDerivative
  have hA : prescribedHopfLinearization E E' ψ ψ' (J 0) J' ω = A := by
    apply ContinuousLinearMap.ext
    intro u
    simp [A, prescribedHopfLinearization, h, μ, ν, p, L, ContinuousLinearMap.smulRight_apply]
    abel
  rw [hA]
  exact hDerivative

end ForsytheCG

#print axioms ForsytheCG.prescribedLiteralHopfLinearization

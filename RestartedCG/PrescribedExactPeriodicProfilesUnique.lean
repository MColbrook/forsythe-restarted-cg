module

public import RestartedCG.PrescribedExactPeriodicProfilesUniqueStatement

@[expose] public section


open MeasureTheory

namespace ForsytheCG

theorem prescribedExactPeriodicProfilesUnique : PrescribedExactPeriodicProfilesUnique := by
  intro n C F c₁ c₂ a X Z p₁ p₂ hcoeff h₁ h₂
  obtain ⟨E₀₁,E₁,E₁',ψ₁,ψ₁',_,_,he₁,hc₁,_,hm₁,hmd₁,hp₁,hpd₁,
    hfm₁,hfmd₁,hfp₁,hfpd₁⟩ := h₁
  obtain ⟨E₀₂,E₂,E₂',ψ₂,ψ₂',_,_,he₂,hc₂,_,hm₂,hmd₂,hp₂,hpd₂,
    hfm₂,hfmd₂,hfp₂,hfpd₂⟩ := h₂
  have hψ : ψ₁ = ψ₂ := by
    apply F.injective
    funext k
    rw [hfm₁,hfm₂,hcoeff]
  have hψ' : ψ₁' = ψ₂' := by
    apply F.injective
    funext k
    rw [hfmd₁,hfmd₂,hcoeff]
  have hE (h : X) : E₁ h = E₂ h := by
    apply F.injective
    funext k
    rw [hfp₁,hfp₂]
  have hE' (h : X) : E₁' h = E₂' h := by
    apply F.injective
    funext k
    rw [hfpd₁,hfpd₂]
  have hMode : p₁.mode = p₂.mode := by
    apply (hc₁.ae_eq_iff_eq volume hc₂).mp
    exact hm₁.symm.trans (hψ ▸ hm₂)
  have hPerturbation : p₁.perturbation = p₂.perturbation := by
    funext h
    have hpCont₁ : Continuous (p₁.perturbation h) := by
      convert (E₀₁ h).continuous using 1
      exact (funext (he₁ h)).symm
    have hpCont₂ : Continuous (p₂.perturbation h) := by
      convert (E₀₂ h).continuous using 1
      exact (funext (he₂ h)).symm
    apply (hpCont₁.ae_eq_iff_eq volume hpCont₂).mp
    exact (hp₁ h).symm.trans (hE h ▸ hp₂ h)
  have hMode' : p₁.modeDerivative =ᵐ[volume] p₂.modeDerivative :=
    hmd₁.symm.trans (hψ' ▸ hmd₂)
  have hPerturbation' (h : X) :
      p₁.perturbationDerivative h =ᵐ[volume] p₂.perturbationDerivative h :=
    (hpd₁ h).symm.trans (hE' h ▸ hpd₂ h)
  refine ⟨hMode,hPerturbation,hMode',hPerturbation',?_⟩
  intro G z q ω u ε
  have hPoint :
      prescribedHopfPointwise G z q ω p₁ u ε =ᵐ[volume]
        prescribedHopfPointwise G z q ω p₂ u ε := by
    filter_upwards [hMode',hPerturbation' u.1] with θ hm hp
    simp only [prescribedHopfPointwise,hMode,hPerturbation,hm,hp]
  unfold prescribedHopfOperator
  have hIff : MemLp (prescribedHopfPointwise G z q ω p₁ u ε) 2 volume ↔
      MemLp (prescribedHopfPointwise G z q ω p₂ u ε) 2 volume :=
    memLp_congr_ae hPoint
  by_cases hmem : MemLp (prescribedHopfPointwise G z q ω p₁ u ε) 2 volume
  · have hmem' := hIff.mp hmem
    rw [dif_pos hmem,dif_pos hmem']
    apply Lp.ext
    exact hmem.coeFn_toLp.trans (hPoint.trans hmem'.coeFn_toLp.symm)
  · rw [dif_neg hmem,dif_neg (fun h ↦ hmem (hIff.mpr h))]

end ForsytheCG

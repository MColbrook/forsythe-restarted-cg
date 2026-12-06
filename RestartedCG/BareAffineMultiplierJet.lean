module

public import RestartedCG.BareAffineMultiplierJetStatement
public import RestartedCG.BareNeutralCoreMultiplierJet

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareAffineMultiplierJet : BareAffineMultiplierJet := by
  intro s hs ξ η h w a c H B iU iC Δ vH cT uT HT w₁ P Q M L hc hw hE hNeg hExact
  have hC₀ : cT 0 = c := by simp [cT]
  have hU₀ : uT 0 = 0 := by simp [uT]
  have hC : HasDerivAt cT (B iC) 0 := by
    simpa [cT] using ((hasDerivAt_id (0 : ℝ)).mul_const (B iC)).const_add c
  have hU : HasDerivAt uT (B iU) 0 := by
    simpa [uT] using (hasDerivAt_id (0 : ℝ)).mul_const (B iU)
  have hH : HasDerivAt (fun t ↦ (HT t).eval (η h)) (vH.eval (η h)) 0 := by
    simpa [HT,eval_add,eval_mul,eval_C] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (vH.eval (η h))).const_add (H.eval (η h)))
  have hh := bareNeutralCoreMultiplierJet s ξ η h w a c cT uT HT (B iC) (B iU)
    (vH.eval (η h)) hc hNeg hE hC₀ hU₀ hw hC hU hH hExact
  convert hh using 2 <;> dsimp only [L,weightedLogNormal,weightedLogTangential,Δ,vH,iU,iC] <;> ring

end RestartedCG

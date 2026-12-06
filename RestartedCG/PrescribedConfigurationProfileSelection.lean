module

public import RestartedCG.PrescribedConfigurationProfileSelectionStatement

@[expose] public section


open ProofProject

namespace ForsytheCG

theorem prescribedConfigurationProfileSelectionFromJet : PrescribedConfigurationProfileSelectionFromJet := by
  intro d C F c a profiles J₁ J Jc hd hConj ha hJ hJ₁ hPrime hP hProfiles
  refine ⟨F,c,J₁,hd,hConj,ha,hJ,hJ₁,hPrime,hP,?_,?_,hProfiles⟩
  · have h := c.J_v
    rw [hJ,hd] at h
    exact h
  · exact (ha c.v).symm.trans c.a_v

end ForsytheCG

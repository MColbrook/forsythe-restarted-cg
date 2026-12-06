module

public import RestartedCG.PrescribedNormalizedCentrePairUniqueStatement

@[expose] public section


namespace ForsytheCG

theorem prescribedNormalizedCentrePairUnique : PrescribedNormalizedCentrePairUnique := by
  intro E _ _ c₁ c₂ hP ha
  have hProj : c₁.P 2 c₂.v = c₂.v := by
    rw [hP,c₂.projector_centre,c₂.ell_v,one_smul]
  have hSc : c₁.ell c₂.v = 1 := by
    have h := congrArg (fun x ↦ c₁.a x) hProj
    rw [c₁.projector_centre,map_smul,c₁.a_v,smul_eq_mul,mul_one,ha,c₂.a_v] at h
    exact h
  have hV : c₁.v = c₂.v := by
    rwa [c₁.projector_centre,hSc,one_smul] at hProj
  refine ⟨hV,?_⟩
  ext x
  have h := congrArg (fun L : E →L[ℂ] E ↦ c₁.a (L x)) hP
  change c₁.a (c₁.P 2 x) = c₁.a (c₂.P 2 x) at h
  rw [c₁.projector_centre,c₂.projector_centre,← hV,map_smul,map_smul,c₁.a_v] at h
  simpa using h

end ForsytheCG

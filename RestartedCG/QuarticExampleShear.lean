module

public import RestartedCG.QuarticExampleShearStatement

@[expose] public section


namespace ForsytheCG

open Polynomial ProofProject

/-- Polynomial splitting and degree bounds for the pure normal shear at restart length four. -/
theorem prescribedPureNormalShear : PrescribedPureNormalShear := by
  intro d q a u h hq hh
  dsimp only
  let R := restartFourPureNormalQuotient d q a u
  let r := restartFourPureNormalRemainder d q a u
  let S := X - C a
  let δS (j : ℕ) := -(j : ℝ) * r / h
  have hdiv : restartFourDelta d q * C u = S * R + C r := by
    simpa only [mul_comm (restartFourDelta d q) (C u)] using
      restartFourPureNormal_division_identity d q a u
  have hδ (j : ℕ) : C h * C (δS j) = -C ((j : ℝ) * r) := by
    rw [← map_mul, ← map_neg]
    congr 1
    dsimp only [δS]
    field_simp [hh]
  have hphase (pq : Polynomial.degreeLT ℝ 4 × Polynomial.degreeLT ℝ 4)
      (hpq : restartFourQ q * pq.1.1 + restartFourP * pq.2.1 = R)
      (j : Fin 2) :
      C h * C (δS j) + S * (restartFourQ q * pq.1.1 + restartFourP * pq.2.1) =
        restartFourDelta d q * C u + C h * C (δS ((j : ℕ) + 1)) := by
    rw [hδ, hδ, hpq, hdiv]
    push_cast
    rw [add_mul, one_mul, map_add]
    ring
  obtain ⟨pq, hpq, huniq⟩ := restartFour_existsUnique_pureNormalPhaseSplitting hq d a u
  refine ⟨restartFourPureNormalQuotient_natDegree_le_five d q a u, hdiv,
    ⟨pq, ⟨hpq, hphase pq hpq⟩, fun z hz ↦ huniq z hz.1⟩, ?_, ?_⟩
  · simp
  · norm_num

end ForsytheCG
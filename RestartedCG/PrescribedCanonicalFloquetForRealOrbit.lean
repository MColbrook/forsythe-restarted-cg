module

public import RestartedCG.PrescribedCanonicalFloquetForRealOrbitStatement
public import RestartedCG.PrescribedCanonicalRealFloquet
public import RestartedCG.FiniteMaxComplexification
public import RestartedCG.PrescribedFloquetFundamentalBounds
public import RestartedCG.QuarticExampleMonodromy

@[expose] public section


open Set NormedSpace

namespace ForsytheCG

set_option maxHeartbeats 1000000 in
theorem prescribedCanonicalFloquetForRealOrbit : PrescribedCanonicalFloquetForRealOrbit := by
  unfold PrescribedCanonicalFloquetForRealOrbit
  intro E Z R S J A X Y Q T ω Jc hT hT' hd hSum hJ hQQ hRank hQ hA hX₀ hX hY hN
  obtain ⟨L,hL,hIso,hRest,hReal⟩ := finiteMaxComplexification 7
  obtain ⟨hRI,hCI,hIRC,hI,hRe,hConj⟩ := finiteMaxRealForm 7
  let Lc : R →L[ℝ] S := ⟨L.toLinearMap,hIso.continuous⟩
  let U : ℝ → S := fun t ↦ L (X t)
  let V : ℝ → S := fun t ↦ L (Y t)
  let D : ℝ → S := fun t ↦ L (A t-J)
  have hT₀ : 0 ≤ T := by linarith
  have hNorm (A : R) : ‖L A‖ = ‖A‖ := by
    have h := hIso.dist_eq A 0
    simpa only [map_zero,dist_eq_norm,sub_zero] using h
  have hJc : L J = Jc := hL J
  have hU₀ : U 0 = 1 := by simp [U,hX₀]
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt U ((Jc+D t)*U t) t := by
    have h := Lc.hasFDerivAt.comp_hasDerivAt t (hX t ht)
    have he : Jc+D t = L (A t) := by
      change Jc+L (A t-J) = L (A t)
      rw [← hJc,map_sub]
      abel
    rw [he, show U t = L (X t) from rfl, ← map_mul]
    exact h
  have hUV (t : ℝ) (ht : t ∈ Icc 0 T) : U t*V t = 1 := by
    change L (X t)*L (Y t) = 1
    rw [← map_mul,hY t ht,map_one]
  have hDN (t : ℝ) (ht : t ∈ Icc 0 T) : ‖D t‖ ≤ supplementDyadic (-300000000) := by
    change ‖L (A t-J)‖ ≤ _
    rw [hNorm]
    exact hN t ht
  have hDC : ContinuousOn D (Icc 0 T) :=
    hIso.continuous.comp_continuousOn (hA.sub continuousOn_const)
  have hGrowth := prescribedFloquetFundamentalBounds S Jc Q ω T D U V hT₀ hT' hSum
    (fun j ↦ (hJ j).1) hQQ hQ hDC hU₀ hU hDN hUV
  have hNear := (prescribedMonodromyComparison S Jc Q ω T D U hT₀ hT' hSum
    (fun j ↦ (hJ j).1) hQQ hQ hDC hU₀ hU hDN).2
  have hNear' : ‖U T-exp ((T : ℂ) • Jc)‖ < supplementDyadic (-263799978) := by
    rw [show (T : ℂ) • Jc = T • Jc from IsScalarTower.algebraMap_smul ℂ T Jc]
    exact hNear
  obtain ⟨B,P,hWitness,hB,hP,hBP,hNormB,hTime,hSt,hCu⟩ := prescribedCanonicalRealFloquet E Z (finiteRealInclusion 7)
    (finiteRealPart 7) (finiteComplexConjugation 7) Jc (U T) Q T ω hT hT' hd hRI hCI hIRC
    hI hRe hConj (hReal (X T)) hSum hJ hQQ hRank hQ hNear'
  have hWitness' : PrescribedCanonicalRealFloquetWitness E Z (finiteRealInclusion 7) (finiteRealPart 7)
      (complexifyMaxMatrix 7 (X T)) T B P := (hL (X T)) ▸ hWitness
  refine ⟨?_,⟨B,P,hWitness',?_,hP,hBP,hNormB,hTime,hSt,hCu⟩⟩
  · intro t ht
    have h := hGrowth t ht
    change ‖L (X t)‖+‖L (Y t)‖ < _ at h
    simpa only [hNorm] using h
  · exact hB.trans (hRest (X T))

end ForsytheCG

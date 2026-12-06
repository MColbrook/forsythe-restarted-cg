module

public import RestartedCG.PrescribedRealFloquetStatement
public import RestartedCG.PrescribedFloquetSpectralSplit
public import RestartedCG.PrescribedFloquetHolomorphic
public import RestartedCG.PrescribedFloquetReality
public import RestartedCG.RealFloquetRestriction

@[expose] public section


open Set Metric NormedSpace

namespace ForsytheCG

private theorem dyadicLe {i j : ℤ} (h : i ≤ j) : supplementDyadic i ≤ supplementDyadic j :=
  zpow_le_zpow_right₀ (by norm_num) h

set_option maxHeartbeats 1000000 in
theorem prescribedRealFloquet : PrescribedRealFloquet := by
  intro E Z _ _ _ _ _ _ _ _ I Re C J M Q T ω Mᵣ hT hT' hd hRI hCI hRC hI hRe hC hCM
    hSum hJ hQQ hRank hQ hNear
  obtain ⟨R,hCont,hRes,_⟩ := prescribedFloquetSpectralSplit Z T ω J M Q hT hT' hd
    hSum hJ hQQ hRank hQ hNear
  let B := prescribedFloquetGenerator T R
  let P := normalizedContourIntegral R (floquetDiskCentre T 0 : ℂ) (floquetDiskRadius 0)
  let rest := restrictToRealForm I Re
  have hInv z hz (x : Z) : R z ((z • (1 : Z →L[ℂ] Z)-M) x) = x :=
    congrArg (fun L : Z →L[ℂ] Z ↦ L x) (hRes z hz).2.1
  obtain ⟨hExp,hProj,hB,hTime,hStable,hOther⟩ :=
    prescribedFloquetHolomorphic Z M R T hT hT' hCont hInv (fun z hz ↦ (hRes z hz).2.2)
  obtain ⟨hCB,hCP⟩ := prescribedFloquetReality Z C M R T hT hT' hC hCM hCont
    (fun z hz ↦ ⟨(hRes z hz).1,(hRes z hz).2.1⟩)
  obtain ⟨hNorm,hOne,_,hMul,hE⟩ := realFloquetRestriction E Z I Re C hRI hCI hRC hI hRe
  have hRP : ∀ x, C (P x) = P (C x) := hCP 0
  have hRB : ∀ x, C (B x) = B (C x) := hCB
  have hRU : ∀ x, C ((1-P) x) = (1-P) (C x) := by
    intro x
    change C (x - P x) = C x - P (C x)
    rw [map_sub,hRP]
  have hSub : rest (1-P) = 1-rest P := by
    ext x
    change Re (I x-P (I x)) = x-Re (P (I x))
    rw [map_sub,hRI]
  have hExpᵣ (t : ℝ) : rest (exp ((t : ℂ) • B)) = exp (t • rest B) := hE B t hRB
  have hBP : rest B * rest P = rest P * rest B := by
    rw [← hMul B P hRP, ← hMul P B hRB]
    exact congrArg rest (hProj 0).2.eq
  have hPP : rest P * rest P = rest P := by
    rw [← hMul P P hRP]
    exact congrArg rest (hProj 0).1
  have hTime' (t : ℝ) : ‖exp (t • rest B)‖ ≤ ‖exp ((t : ℂ) • B)‖ := by
    rw [← hExpᵣ t]
    exact hNorm _
  have hExpExact : exp (T • rest B) = Mᵣ := by
    rw [← hExpᵣ T]
    exact congrArg rest hExp
  refine ⟨rest B,rest P,hExpExact,hPP,hBP,(hNorm B).trans_lt hB,
    fun t ht ↦ ⟨(hTime' t).trans_lt (hTime t ht).1,(hTime' (-t)).trans_lt (hTime t ht).2⟩,?_,?_⟩
  · intro t ht
    rw [← hExpᵣ t, ← hMul _ P hRP]
    exact ((hNorm _).trans (hStable t ht)).trans
      (mul_le_mul_of_nonneg_right (dyadicLe (by norm_num)) (Real.exp_pos _).le)
  · intro t ht
    rw [← hExpᵣ (-t), ← hSub, ← hMul _ (1-P) hRU]
    have hs : 3*supplementDyadic 18100006 ≤ supplementDyadic 20000000 := by
      have hP : 0 ≤ supplementDyadic 18100006 := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
      calc
        _ ≤ 4*supplementDyadic 18100006 := mul_le_mul_of_nonneg_right (by norm_num) hP
        _ = supplementDyadic 18100008 := by
          rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic]]
          exact (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) 2 18100006).symm
        _ ≤ _ := dyadicLe (by norm_num)
    exact ((hNorm _).trans (hOther t ht)).trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)

end ForsytheCG

module

public import RestartedCG.PrescribedFloquetResolventStatement
public import RestartedCG.FloquetSpectralLocations
public import RestartedCG.DiagonalSpectralResolvent
public import RestartedCG.ProjectorExponential
public import RestartedCG.ResolventPerturbation

@[expose] public section


open Set Metric NormedSpace

namespace ForsytheCG

private theorem resolventOnContinuous {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    (L : A) (R : ℂ → A) (X : Set ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hInv : ∀ z ∈ X, (z • (1 : A)-L)*R z = 1 ∧ R z*(z • (1 : A)-L) = 1 ∧ ‖R z‖ ≤ C) :
    ContinuousOn R X := by
  have hIdentity (z w : ℂ) (hz : z ∈ X) (hw : w ∈ X) :
      R z-R w = R z * ((w-z) • (1 : A)) * R w := by
    have hdiff : (w-z) • (1 : A) = (w • (1 : A)-L)-(z • (1 : A)-L) := by
      rw [sub_smul]
      abel
    rw [hdiff, mul_sub, sub_mul, mul_assoc (R z) _ (R w), (hInv w hw).1, mul_one,
      (hInv z hz).2.1, one_mul]
  refine (show LipschitzOnWith ⟨C^2, sq_nonneg _⟩ R X from ?_).continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [dist_eq_norm, hIdentity z w hz hw, dist_eq_norm, norm_sub_rev z w]
  calc
    _ ≤ ‖R z‖ * ‖(w-z) • (1 : A)‖ * ‖R w‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖R z‖ * ‖w-z‖ * ‖R w‖ := by rw [norm_smul, norm_one, mul_one]
    _ ≤ C * ‖w-z‖ * C := mul_le_mul
      (mul_le_mul_of_nonneg_right (hInv z hz).2.2 (norm_nonneg _))
      (hInv w hw).2.2 (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
    _ = _ := by change _ = C^2 * ‖w-z‖; ring

private theorem dyadicMul (i j : ℤ) :
    supplementDyadic i * supplementDyadic j = supplementDyadic (i+j) :=
  (zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num) _ _).symm

private theorem dyadicPos (i : ℤ) : 0 < supplementDyadic i := zpow_pos (by norm_num) _
private theorem dyadicLt {i j : ℤ} (h : i < j) : supplementDyadic i < supplementDyadic j :=
  zpow_lt_zpow_right₀ (by norm_num) h

set_option maxHeartbeats 900000 in
theorem prescribedFloquetResolvent : PrescribedFloquetResolvent := by
  classical
  intro A _ _ _ _ T ω J M P M₀ c r X C hT hT' hd hSum hJ hPP hP hNear
  have hC : 0 < C := dyadicPos _
  let eig := fun j ↦ Complex.exp ((T : ℂ) * fourierSpectrumValue ω j)
  let R₀ : ℂ → A := fun z ↦ ∑ j, (z-eig j)⁻¹ • P j
  have hLocation := (prescribedFloquetSpectralLocations T ω hT hT' hd).2
  have hEig (j : Fin 7) : M₀ * P j = eig j • P j ∧ P j * M₀ = eig j • P j := by
    change exp ((T : ℂ) • J) * P j = eig j • P j ∧ P j * exp ((T : ℂ) • J) = eig j • P j
    rw [projectorExponential A (Fin 7) J P (fourierSpectrumValue ω) hSum (fun j ↦ (hJ j).1)]
    constructor
    · simp [Finset.sum_mul, smul_mul_assoc, hPP, Finset.sum_ite_eq', eig]
    · simp [Finset.mul_sum, mul_smul_comm, hPP, Finset.sum_ite_eq, eig]
  have hBase (z : ℂ) (hz : z ∈ X) :
      (z • (1 : A)-M₀) * R₀ z = 1 ∧ R₀ z * (z • (1 : A)-M₀) = 1 ∧ ‖R₀ z‖ ≤ C := by
    obtain ⟨ha, hb, hc⟩ := diagonalSpectralResolvent A (Fin 7) M₀ P eig z
      (supplementDyadic 18100000) (1/64) (dyadicPos _).le (by norm_num) hSum hEig hP (hLocation z hz)
    refine ⟨ha,hb,hc.trans ?_⟩
    rw [Fintype.card_fin]
    calc
      _ = 448 * supplementDyadic 18100000 := by ring
      _ ≤ 512 * supplementDyadic 18100000 := mul_le_mul_of_nonneg_right (by norm_num) (dyadicPos _).le
      _ = C := by
        change _ = supplementDyadic 18100009
        rw [show (512 : ℝ) = supplementDyadic 9 by norm_num [supplementDyadic], dyadicMul]
        congr 1 <;> norm_num
  have hSmall : C * ‖M₀-M‖ < supplementDyadic (-245000000) := by
    rw [norm_sub_rev, show C = supplementDyadic 18100009 from rfl]
    calc
      _ < supplementDyadic 18100009 * supplementDyadic (-263799978) :=
        mul_lt_mul_of_pos_left hNear hC
      _ = supplementDyadic (-245699969) := by rw [dyadicMul]; rfl
      _ < _ := dyadicLt (by norm_num)
  have hSmall' : C * ‖M₀-M‖ ≤ 1/2 := by
    apply hSmall.le.trans
    rw [show (1/2 : ℝ) = supplementDyadic (-1) by norm_num [supplementDyadic]]
    exact (dyadicLt (by norm_num)).le
  have hDouble : 2*C = supplementDyadic 18100010 := by
    change 2 * supplementDyadic 18100009 = _
    rw [show (2 : ℝ) = supplementDyadic 1 from (zpow_one _).symm, dyadicMul]
    congr 1 <;> norm_num
  have hDiffSmall : 2*C^2*‖M-M₀‖ < 1 := by
    calc
      _ = (2*C)*(C*‖M₀-M‖) := by rw [norm_sub_rev M₀ M]; ring
      _ < (2*C)*supplementDyadic (-245000000) :=
        mul_lt_mul_of_pos_left hSmall (mul_pos (by norm_num) hC)
      _ = supplementDyadic (-226899990) := by rw [hDouble,dyadicMul]; congr 1 <;> norm_num
      _ < 1 := dyadicLt (show (-226899990 : ℤ) < 0 by norm_num)
  have hAll (z : ℂ) (hz : z ∈ X) : ∃ R : A,
      (z • (1 : A)-M) * R = 1 ∧ R * (z • (1 : A)-M) = 1 ∧
      ‖R‖ ≤ supplementDyadic 18100010 ∧ ‖R-R₀ z‖ ≤ 2*C^2*‖M-M₀‖ := by
    obtain ⟨ha,hb,hc⟩ := hBase z hz
    obtain ⟨u, hL, hR, hU, hD⟩ := resolventPerturbation A (z • (1 : A)-M₀) (R₀ z)
      (M₀-M) C hC.le ha hb hc hSmall'
    rw [show z • (1 : A)-M₀+(M₀-M) = z • (1 : A)-M by abel] at hL hR
    rw [hDouble] at hU
    rw [norm_sub_rev M₀ M] at hD
    exact ⟨u,hL,hR,hU,hD⟩
  let R : ℂ → A := fun z ↦ if h : z ∈ X then Classical.choose (hAll z h) else 0
  have hR (z : ℂ) (hz : z ∈ X) :
      (z • (1 : A)-M) * R z = 1 ∧ R z * (z • (1 : A)-M) = 1 ∧
      ‖R z‖ ≤ supplementDyadic 18100010 ∧ ‖R z-R₀ z‖ ≤ 2*C^2*‖M-M₀‖ := by
    simp only [R, dif_pos hz]
    exact Classical.choose_spec (hAll z hz)
  refine ⟨R₀,R,resolventOnContinuous M₀ R₀ X C hC.le hBase, ?_, ?_⟩
  · refine resolventOnContinuous M R X (supplementDyadic 18100010) (dyadicPos _).le fun z hz ↦ ?_
    obtain ⟨ha, hb, hc, _⟩ := hR z hz
    exact ⟨ha, hb, hc⟩
  · intro z hz
    obtain ⟨ha,hb,hc⟩ := hBase z hz
    obtain ⟨hL,hR,hU,hD⟩ := hR z hz
    exact ⟨ha,hb,hL,hR,hc,hU,hD,hD.trans_lt hDiffSmall⟩

end ForsytheCG

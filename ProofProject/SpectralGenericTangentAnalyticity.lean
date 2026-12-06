module

public import ProofProject.SpectralAnalyticPolynomialFamilies

@[expose] public section


/-!
# Joint analyticity of the generic tangent column

This file applies the local analytic polynomial ring infrastructure to the
generic tangent construction. It proves that the exact quotient formula
used by `scalarConstructedTangent` is coefficientwise analytic for arbitrary
restart length, provided the three input polynomial families remain monic
of their prescribed degrees and the recovery denominators stay nonzero at
the base point.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem spectral_X_sub_C_coeffAnalyticAt
    {origin : E} {z : E → ℝ} (hz : AnalyticAt ℝ z origin) :
    SpectralPolynomialCoeffAnalyticAt
      (fun y ↦ (X - C (z y) : ℝ[X])) origin := by
  intro j
  apply polynomial_coeff_analyticAt_of_fixed_degree_evaluation 1 j
  · intro t
    have hconst : AnalyticAt ℝ (fun _ : E ↦ t) origin := analyticAt_const
    apply (hconst.sub hz).congr
    filter_upwards [] with y
    simp only [Pi.sub_apply, eval_sub, eval_X, eval_C]
  · filter_upwards [] with y
    exact (isMonicOfDegree_X_sub_one (z y)).natDegree_eq.le

theorem spectral_X_sub_C_monic_eventually
    {origin : E} (z : E → ℝ) :
    ∀ᶠ y in nhds origin,
      IsMonicOfDegree (X - C (z y) : ℝ[X]) 1 := by
  filter_upwards [] with y
  exact isMonicOfDegree_X_sub_one (z y)

theorem scalarTangentVC_analyticAt_of_coeffAnalytic
    {origin : E} {P : E → ℝ[X]} {z : E → ℝ}
    {C0 : ℝ} {n : ℕ}
    (hP : SpectralPolynomialCoeffAnalyticAt P origin)
    (hPMonic : ∀ᶠ y in nhds origin, IsMonicOfDegree (P y) n)
    (hz : AnalyticAt ℝ z origin) :
    AnalyticAt ℝ (fun y ↦ scalarTangentVC (P y) C0 (z y)) origin := by
  have hPdegree : ∀ᶠ y in nhds origin, (P y).natDegree < n + 1 := by
    filter_upwards [hPMonic] with y hy
    rw [hy.natDegree_eq]
    omega
  have hPz := hP.eval hPdegree hz
  unfold scalarTangentVC
  exact analyticAt_const.mul ((hPz.pow 2).add analyticAt_const)

theorem scalarTangentNormal_analyticAt_of_coeffAnalytic
    {origin : E} {P Q : E → ℝ[X]} {a z : E → ℝ}
    {n : ℕ}
    (hP : SpectralPolynomialCoeffAnalyticAt P origin)
    (hQ : SpectralPolynomialCoeffAnalyticAt Q origin)
    (hPMonic : ∀ᶠ y in nhds origin, IsMonicOfDegree (P y) n)
    (hQMonic : ∀ᶠ y in nhds origin, IsMonicOfDegree (Q y) n)
    (ha : AnalyticAt ℝ a origin) (hz : AnalyticAt ℝ z origin)
    (hPa : (P origin).eval (a origin) ≠ 0)
    (hQa : (Q origin).eval (a origin) ≠ 0)
    (hza : z origin ≠ a origin) :
    AnalyticAt ℝ
      (fun y ↦ scalarTangentNormal (P y) (Q y) (a y) (z y)) origin := by
  have hPdegree : ∀ᶠ y in nhds origin, (P y).natDegree < n + 1 := by
    filter_upwards [hPMonic] with y hy
    rw [hy.natDegree_eq]
    omega
  have hQdegree : ∀ᶠ y in nhds origin, (Q y).natDegree < n + 1 := by
    filter_upwards [hQMonic] with y hy
    rw [hy.natDegree_eq]
    omega
  have hPz := hP.eval hPdegree hz
  have hQz := hQ.eval hQdegree hz
  have hPaA := hP.eval hPdegree ha
  have hQaA := hQ.eval hQdegree ha
  unfold scalarTangentNormal
  exact ((analyticAt_const.mul hPz).div (hz.sub ha)
      (sub_ne_zero.mpr hza)).mul
    ((hPz.div hPaA hPa).sub (hQz.div hQaA hQa))

/-- The exact factor-normal polynomial in Hopf crossing is coefficientwise analytic
in all external parameters. -/
theorem scalarTangentVH_coeffAnalyticAt
    {origin : E} {P Q Delta : E → ℝ[X]} {a z : E → ℝ}
    {C0 : ℝ} {n : ℕ} (hn : 4 ≤ n)
    (hP : SpectralPolynomialCoeffAnalyticAt P origin)
    (hQ : SpectralPolynomialCoeffAnalyticAt Q origin)
    (hDelta : SpectralPolynomialCoeffAnalyticAt Delta origin)
    (hPMonic : ∀ᶠ y in nhds origin, IsMonicOfDegree (P y) n)
    (hQMonic : ∀ᶠ y in nhds origin, IsMonicOfDegree (Q y) n)
    (hDeltaMonic : ∀ᶠ y in nhds origin,
      IsMonicOfDegree (Delta y) (n + 2))
    (ha : AnalyticAt ℝ a origin) (hz : AnalyticAt ℝ z origin)
    (hPa : (P origin).eval (a origin) ≠ 0)
    (hQa : (Q origin).eval (a origin) ≠ 0)
    (hza : z origin ≠ a origin) :
    SpectralPolynomialCoeffAnalyticAt
      (fun y ↦ scalarTangentVH (P y) (Q y) C0 (Delta y) (a y) (z y))
      origin := by
  let AP : E → ℝ[X] := fun y ↦ scalarTangentAP (Delta y) (P y)
  let BP : E → ℝ[X] := fun y ↦ scalarTangentBP (Delta y) (P y)
  let AQ : E → ℝ[X] := fun y ↦ scalarTangentAP (Delta y) (Q y)
  let BQ : E → ℝ[X] := fun y ↦ scalarTangentBP (Delta y) (Q y)
  have hPdegree : ∀ᶠ y in nhds origin, (P y).natDegree < n + 1 := by
    filter_upwards [hPMonic] with y hy
    rw [hy.natDegree_eq]
    omega
  have hQdegree : ∀ᶠ y in nhds origin, (Q y).natDegree < n + 1 := by
    filter_upwards [hQMonic] with y hy
    rw [hy.natDegree_eq]
    omega
  have hDdegree : ∀ᶠ y in nhds origin,
      (Delta y).natDegree < n + 3 := by
    filter_upwards [hDeltaMonic] with y hy
    rw [hy.natDegree_eq]
    omega
  have hAP : SpectralPolynomialCoeffAnalyticAt AP origin := by
    simpa [AP, scalarTangentAP] using
      hDelta.divByMonic hP hDdegree hPMonic
  have hBP : SpectralPolynomialCoeffAnalyticAt BP origin := by
    simpa [BP, scalarTangentBP] using
      hDelta.modByMonic hP hDdegree hPMonic
  have hAQ : SpectralPolynomialCoeffAnalyticAt AQ origin := by
    simpa [AQ, scalarTangentAP] using
      hDelta.divByMonic hQ hDdegree hQMonic
  have hBQ : SpectralPolynomialCoeffAnalyticAt BQ origin := by
    simpa [BQ, scalarTangentBP] using
      hDelta.modByMonic hQ hDdegree hQMonic
  have hBPdegree : ∀ᶠ y in nhds origin, (BP y).natDegree < n := by
    filter_upwards [hPMonic] with y hy
    exact scalarTangentBP_natDegree_lt (by omega) hy
  have hBQdegree : ∀ᶠ y in nhds origin, (BQ y).natDegree < n := by
    filter_upwards [hQMonic] with y hy
    exact scalarTangentBP_natDegree_lt (by omega) hy
  have hPaA := hP.eval hPdegree ha
  have hQaA := hQ.eval hQdegree ha
  have hBPa := hBP.eval hBPdegree ha
  have hBQa := hBQ.eval hBQdegree ha
  have hratioP : AnalyticAt ℝ
      (fun y ↦ (BP y).eval (a y) / (P y).eval (a y)) origin :=
    hBPa.div hPaA hPa
  have hratioQ : AnalyticAt ℝ
      (fun y ↦ (BQ y).eval (a y) / (Q y).eval (a y)) origin :=
    hBQa.div hQaA hQa
  let UNP : E → ℝ[X] :=
    fun y ↦ scalarTangentUNumerator (P y) (BP y) (a y)
  let UNQ : E → ℝ[X] :=
    fun y ↦ scalarTangentUNumerator (Q y) (BQ y) (a y)
  have hUNP : SpectralPolynomialCoeffAnalyticAt UNP origin := by
    simpa [UNP, scalarTangentUNumerator] using
      (spectralPolynomialC_coeffAnalyticAt hratioP).mul hP |>.sub hBP
  have hUNQ : SpectralPolynomialCoeffAnalyticAt UNQ origin := by
    simpa [UNQ, scalarTangentUNumerator] using
      (spectralPolynomialC_coeffAnalyticAt hratioQ).mul hQ |>.sub hBQ
  have hUNPdegree : ∀ᶠ y in nhds origin, (UNP y).natDegree < n + 1 := by
    filter_upwards [hPMonic, hBPdegree] with y hyP hyBP
    unfold UNP scalarTangentUNumerator
    have hfirst :
        (C ((BP y).eval (a y) / (P y).eval (a y)) * P y).natDegree ≤ n :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_C _).le
        hyP.natDegree_eq.le)).trans (by omega)
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (Nat.lt_succ_of_le hfirst) (hyBP.trans (by omega)))
  have hUNQdegree : ∀ᶠ y in nhds origin, (UNQ y).natDegree < n + 1 := by
    filter_upwards [hQMonic, hBQdegree] with y hyQ hyBQ
    unfold UNQ scalarTangentUNumerator
    have hfirst :
        (C ((BQ y).eval (a y) / (Q y).eval (a y)) * Q y).natDegree ≤ n :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_C _).le
        hyQ.natDegree_eq.le)).trans (by omega)
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (Nat.lt_succ_of_le hfirst) (hyBQ.trans (by omega)))
  let LA : E → ℝ[X] := fun y ↦ X - C (a y)
  have hLA : SpectralPolynomialCoeffAnalyticAt LA origin := by
    simpa [LA] using spectral_X_sub_C_coeffAnalyticAt ha
  have hLAMonic : ∀ᶠ y in nhds origin,
      IsMonicOfDegree (LA y) 1 := by
    simpa [LA] using spectral_X_sub_C_monic_eventually (origin := origin) a
  let UP : E → ℝ[X] :=
    fun y ↦ scalarTangentUPolynomial C0 (P y) (BP y) (a y)
  let UQ : E → ℝ[X] :=
    fun y ↦ scalarTangentUPolynomial C0 (Q y) (BQ y) (a y)
  have hCinv : SpectralPolynomialCoeffAnalyticAt
      (fun _ : E ↦ C C0⁻¹) origin :=
    spectralPolynomialC_coeffAnalyticAt analyticAt_const
  have hUP : SpectralPolynomialCoeffAnalyticAt UP origin := by
    have hquot := hUNP.divByMonic hLA hUNPdegree hLAMonic
    simpa [UP, UNP, LA, scalarTangentUPolynomial] using hCinv.mul hquot
  have hUQ : SpectralPolynomialCoeffAnalyticAt UQ origin := by
    have hquot := hUNQ.divByMonic hLA hUNQdegree hLAMonic
    simpa [UQ, UNQ, LA, scalarTangentUPolynomial] using hCinv.mul hquot
  have hUPdegree : ∀ᶠ y in nhds origin, (UP y).natDegree < n := by
    filter_upwards [hPMonic, hBPdegree] with y hyP hyBP
    exact scalarTangentUPolynomial_natDegree_lt (by omega) hyP hyBP
  have hUQdegree : ∀ᶠ y in nhds origin, (UQ y).natDegree < n := by
    filter_upwards [hQMonic, hBQdegree] with y hyQ hyBQ
    exact scalarTangentUPolynomial_natDegree_lt (by omega) hyQ hyBQ
  have hUPz := hUP.eval hUPdegree hz
  have hUQz := hUQ.eval hUQdegree hz
  have hPz := hP.eval hPdegree hz
  have hQz := hQ.eval hQdegree hz
  let KNP : E → ℝ[X] :=
    fun y ↦ scalarTangentKernelNumerator (P y) (UP y) (z y)
  let KNQ : E → ℝ[X] :=
    fun y ↦ scalarTangentKernelNumerator (Q y) (UQ y) (z y)
  have hKNP : SpectralPolynomialCoeffAnalyticAt KNP origin := by
    simpa [KNP, scalarTangentKernelNumerator] using
      (spectralPolynomialC_coeffAnalyticAt hUPz).mul hP |>.sub
        ((spectralPolynomialC_coeffAnalyticAt hPz).mul hUP)
  have hKNQ : SpectralPolynomialCoeffAnalyticAt KNQ origin := by
    simpa [KNQ, scalarTangentKernelNumerator] using
      (spectralPolynomialC_coeffAnalyticAt hUQz).mul hQ |>.sub
        ((spectralPolynomialC_coeffAnalyticAt hQz).mul hUQ)
  have hKNPdegree : ∀ᶠ y in nhds origin, (KNP y).natDegree < n + 1 := by
    filter_upwards [hPMonic, hUPdegree] with y hyP hyUP
    unfold KNP scalarTangentKernelNumerator
    have hleft : (C ((UP y).eval (z y)) * P y).natDegree ≤ n :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_C _).le
        hyP.natDegree_eq.le)).trans (by omega)
    have hright : (C ((P y).eval (z y)) * UP y).natDegree < n + 1 :=
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt
        (natDegree_C _).le hyUP)).trans_le (by omega)
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (Nat.lt_succ_of_le hleft) hright)
  have hKNQdegree : ∀ᶠ y in nhds origin, (KNQ y).natDegree < n + 1 := by
    filter_upwards [hQMonic, hUQdegree] with y hyQ hyUQ
    unfold KNQ scalarTangentKernelNumerator
    have hleft : (C ((UQ y).eval (z y)) * Q y).natDegree ≤ n :=
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_C _).le
        hyQ.natDegree_eq.le)).trans (by omega)
    have hright : (C ((Q y).eval (z y)) * UQ y).natDegree < n + 1 :=
      (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt
        (natDegree_C _).le hyUQ)).trans_le (by omega)
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (Nat.lt_succ_of_le hleft) hright)
  let LZ : E → ℝ[X] := fun y ↦ X - C (z y)
  have hLZ : SpectralPolynomialCoeffAnalyticAt LZ origin := by
    simpa [LZ] using spectral_X_sub_C_coeffAnalyticAt hz
  have hLZMonic : ∀ᶠ y in nhds origin,
      IsMonicOfDegree (LZ y) 1 := by
    simpa [LZ] using spectral_X_sub_C_monic_eventually (origin := origin) z
  let KP : E → ℝ[X] :=
    fun y ↦ scalarTangentKernelPolynomial (P y) (UP y) (z y)
  let KQ : E → ℝ[X] :=
    fun y ↦ scalarTangentKernelPolynomial (Q y) (UQ y) (z y)
  have hKP : SpectralPolynomialCoeffAnalyticAt KP origin := by
    have hquot := hKNP.divByMonic hLZ hKNPdegree hLZMonic
    simpa [KP, KNP, LZ, scalarTangentKernelPolynomial] using hquot
  have hKQ : SpectralPolynomialCoeffAnalyticAt KQ origin := by
    have hquot := hKNQ.divByMonic hLZ hKNQdegree hLZMonic
    simpa [KQ, KNQ, LZ, scalarTangentKernelPolynomial] using hquot
  have hKPdegree : ∀ᶠ y in nhds origin, (KP y).natDegree < n := by
    filter_upwards [hPMonic, hUPdegree] with y hyP hyUP
    exact scalarTangentKernelPolynomial_natDegree_lt (by omega) hyP hyUP
  have hKQdegree : ∀ᶠ y in nhds origin, (KQ y).natDegree < n := by
    filter_upwards [hQMonic, hUQdegree] with y hyQ hyUQ
    exact scalarTangentKernelPolynomial_natDegree_lt (by omega) hyQ hyUQ
  have hDa := hDelta.eval hDdegree ha
  let LN : E → ℝ[X] := fun y ↦ Delta y - C ((Delta y).eval (a y))
  have hLN : SpectralPolynomialCoeffAnalyticAt LN origin := by
    simpa [LN] using hDelta.sub (spectralPolynomialC_coeffAnalyticAt hDa)
  have hLNdegree : ∀ᶠ y in nhds origin, (LN y).natDegree < n + 3 := by
    filter_upwards [hDeltaMonic] with y hyD
    unfold LN
    exact (natDegree_sub_le _ _).trans_lt
      (max_lt (hyD.natDegree_eq.symm ▸ by omega)
        ((natDegree_C _).trans_lt (by omega)))
  let L : E → ℝ[X] := fun y ↦ scalarTangentLPolynomial (Delta y) (a y)
  have hL : SpectralPolynomialCoeffAnalyticAt L origin := by
    have hquot := hLN.divByMonic hLA hLNdegree hLAMonic
    simpa [L, LN, LA, scalarTangentLPolynomial] using hquot
  have hVC := scalarTangentVC_analyticAt_of_coeffAnalytic
    hP hPMonic hz (C0 := C0)
  have hnormal := scalarTangentNormal_analyticAt_of_coeffAnalytic
    hP hQ hPMonic hQMonic ha hz hPa hQa hza
  let pG : E → ℝ[X] := fun y ↦ C (-4 * (P y).eval (z y)) * KP y
  let qG : E → ℝ[X] := fun y ↦ C (4 * (P y).eval (z y)) * KQ y
  have hpG : SpectralPolynomialCoeffAnalyticAt pG origin := by
    simpa [pG] using
      (spectralPolynomialC_coeffAnalyticAt
        (analyticAt_const.mul hPz).neg).mul hKP
  have hqG : SpectralPolynomialCoeffAnalyticAt qG origin := by
    simpa [qG] using
      (spectralPolynomialC_coeffAnalyticAt
        (analyticAt_const.mul hPz)).mul hKQ
  let N : E → ℝ[X] := fun y ↦
    scalarTangentNumerator (P y) (Q y) C0 (Delta y) (a y) (z y)
  have hN : SpectralPolynomialCoeffAnalyticAt N origin := by
    have hformula := ((hpG.mul hQ).add (hP.mul hqG)).sub
      (spectralPolynomialC_coeffAnalyticAt hVC) |>.sub
        ((spectralPolynomialC_coeffAnalyticAt hnormal).mul hL)
    simpa [N, scalarTangentNumerator, AP, BP, AQ, BQ, UP, UQ, KP, KQ,
      pG, qG, L] using hformula
  have hNdegree : ∀ᶠ y in nhds origin, (N y).natDegree < 2 * n := by
    filter_upwards [hPMonic, hQMonic, hDeltaMonic] with y hyP hyQ hyD
    exact scalarTangentNumerator_natDegree_lt_two_mul hn hyP hyQ hyD
  have hVH := hN.divByMonic hDelta hNdegree hDeltaMonic
  simpa [N, scalarTangentVH] using hVH

/-- The actual finite tangent coordinate vector is jointly analytic. -/
theorem scalarConstructedTangent_analyticAt
    {origin : E} {P Q Delta : E → ℝ[X]} {a z : E → ℝ}
    {C0 : ℝ} {n : ℕ} (hn : 4 ≤ n)
    (hP : SpectralPolynomialCoeffAnalyticAt P origin)
    (hQ : SpectralPolynomialCoeffAnalyticAt Q origin)
    (hDelta : SpectralPolynomialCoeffAnalyticAt Delta origin)
    (hPMonic : ∀ᶠ y in nhds origin, IsMonicOfDegree (P y) n)
    (hQMonic : ∀ᶠ y in nhds origin, IsMonicOfDegree (Q y) n)
    (hDeltaMonic : ∀ᶠ y in nhds origin,
      IsMonicOfDegree (Delta y) (n + 2))
    (ha : AnalyticAt ℝ a origin) (hz : AnalyticAt ℝ z origin)
    (hPa : (P origin).eval (a origin) ≠ 0)
    (hQa : (Q origin).eval (a origin) ≠ 0)
    (hza : z origin ≠ a origin) (j : Fin (n - 1)) :
    AnalyticAt ℝ
      (fun y ↦ scalarConstructedTangent (by omega : 2 ≤ n)
        (P y) (Q y) C0 (Delta y) (a y) (z y) j) origin := by
  have hVC := scalarTangentVC_analyticAt_of_coeffAnalytic
    hP hPMonic hz (C0 := C0)
  have hVH := scalarTangentVH_coeffAnalyticAt hn hP hQ hDelta
    hPMonic hQMonic hDeltaMonic ha hz hPa hQa hza (C0 := C0)
  unfold scalarConstructedTangent
  split_ifs
  · exact hVC
  · exact hVH (j.1 - 1)

end

end ProofProject

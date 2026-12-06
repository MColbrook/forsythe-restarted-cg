module

public import ProofProject.RestartFourSpectralAlphaKernel

@[expose] public section


/-!
# Exact alpha-derivative bridge for the restart-four spectral cells

The retained interval certificates evaluate the diagonal and off-diagonal
kernel formulae after the endpoint collision has already been removed.  This
file proves that their first-alpha jets are the derivatives of the actual
reduced tangent rates.  No numerical estimate is used here.
-/

namespace ProofProject

noncomputable section

open Filter Set

lemma restartFourReducedBaseZDerivArithmetic_comp_hasDerivAt
    {Da Ra : ℝ → ℝ}
    {da dda ra dra dz ddz rz drz a z : ℝ}
    (hDa : HasDerivAt Da dda a) (hDaValue : Da a = da)
    (hRa : HasDerivAt Ra dra a) (hRaValue : Ra a = ra)
    (hra : ra ≠ 0) (hza : z ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourReducedBaseZDerivArithmetic
        (Da t) (Ra t) 0 dz ddz rz drz t z)
      (restartFourReducedBaseZAlphaDerivArithmetic
        da dda ra dra dz ddz rz drz a z) a := by
  let B : ℝ → ℝ := fun t ↦ Da t / Ra t
  let b := da / ra
  let db := (dda * ra - da * dra) / ra ^ 2
  let N : ℝ → ℝ := fun t ↦ B t * rz - dz
  let NZ : ℝ → ℝ := fun t ↦ B t * drz - ddz
  let V : ℝ → ℝ := fun t ↦ restartFourC * (z - t)
  have hB : HasDerivAt B db a := by
    change HasDerivAt (Da / Ra) db a
    simpa only [db, hDaValue, hRaValue] using
      hDa.div hRa (hRaValue.trans_ne hra)
  have hBValue : B a = b := by simp [B, b, hDaValue, hRaValue]
  have hN : HasDerivAt N (db * rz) a := by
    simpa [N] using (hB.mul_const rz).sub_const dz
  have hNZ : HasDerivAt NZ (db * drz) a := by
    simpa [NZ] using (hB.mul_const drz).sub_const ddz
  have hV : HasDerivAt V (-restartFourC) a := by
    have hzsub0 := (hasDerivAt_const (x := a) z).sub (hasDerivAt_id a)
    have hzsub : HasDerivAt (fun t : ℝ ↦ z - t) (-1) a := by
      refine (hzsub0.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards [] with t
      rfl
    simpa [V] using hzsub.const_mul restartFourC
  have hVne : V a ≠ 0 := by
    simp only [V]
    exact mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hza)
  have hTop : HasDerivAt
      (fun t ↦ NZ t * V t - N t * restartFourC)
      ((db * drz) * V a + NZ a * (-restartFourC) -
        (db * rz) * restartFourC) a := by
    exact (hNZ.mul hV).sub (hN.mul_const restartFourC)
  have hV2 : HasDerivAt (fun t ↦ V t ^ 2)
      (2 * V a * (-restartFourC)) a := by
    have hvv := hV.mul hV
    refine (hvv.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [] with t
      simp only [pow_two, Pi.mul_apply]
    · ring
  have h := hTop.div hV2 (pow_ne_zero 2 hVne)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp only [restartFourReducedBaseZDerivArithmetic, B, N, NZ, V,
      Pi.div_apply]
  · simp only [restartFourReducedBaseZAlphaDerivArithmetic,
      B, b, db, N, NZ, V, hDaValue, hRaValue, hBValue]

lemma restartFourPReducedKernelDiagonalSynthetic_hasDerivAt_alpha
    {q a h0 h1 x : ℝ}
    (hpa : restartFourPArithmeticValue a ≠ 0) (hxa : x ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourPReducedKernelDiagonalSyntheticArithmetic
        q t h0 h1 x)
      (restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x) a := by
  let Da : ℝ → ℝ := fun t ↦ restartFourDeltaSyntheticArithmetic q h0 h1 t
  let Ra : ℝ → ℝ := restartFourPArithmeticValue
  let da := Da a
  let dda := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 a
  let ra := Ra a
  let dra := restartFourPArithmeticDeriv a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let ddx := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 x
  let px := restartFourPArithmeticValue x
  let dpx := restartFourPArithmeticDeriv x
  have hDa : HasDerivAt Da dda a := by
    exact restartFourDeltaSynthetic_hasDerivAt q h0 h1 a
  have hRa : HasDerivAt Ra dra a := by
    exact restartFourPArithmeticValue_hasDerivAt a
  have hU := restartFourReducedBase_comp_hasDerivAt
    hDa rfl hRa rfl hpa hxa (dz := dx) (rz := px)
  have hUZ := restartFourReducedBaseZDerivArithmetic_comp_hasDerivAt
    hDa rfl hRa rfl hpa hxa (dz := dx) (ddz := ddx)
      (rz := px) (drz := dpx)
  have h := (hU.mul_const dpx).sub (hUZ.mul_const px) |>.sub_const
    (px ^ 2 / restartFourC)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    rfl
  · rfl

lemma restartFourQReducedKernelDiagonalSynthetic_hasDerivAt_alpha
    {q a h0 h1 x : ℝ}
    (hqa : restartFourQArithmeticValue q a ≠ 0) (hxa : x ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourQReducedKernelDiagonalSyntheticArithmetic
        q t h0 h1 x)
      (restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x) a := by
  let Da : ℝ → ℝ := fun t ↦ restartFourDeltaSyntheticArithmetic q h0 h1 t
  let Ra : ℝ → ℝ := restartFourQArithmeticValue q
  let da := Da a
  let dda := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 a
  let ra := Ra a
  let dra := restartFourQArithmeticDeriv q a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let ddx := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 x
  let qx := -restartFourC / restartFourPArithmeticValue x
  let dqx := restartFourQArithmeticDeriv q x
  have hDa : HasDerivAt Da dda a := by
    exact restartFourDeltaSynthetic_hasDerivAt q h0 h1 a
  have hRa : HasDerivAt Ra dra a := by
    exact restartFourQArithmeticValue_hasDerivAt q a
  have hU := restartFourReducedBase_comp_hasDerivAt
    hDa rfl hRa rfl hqa hxa (dz := dx) (rz := qx)
  have hUZ := restartFourReducedBaseZDerivArithmetic_comp_hasDerivAt
    hDa rfl hRa rfl hqa hxa (dz := dx) (ddz := ddx)
      (rz := qx) (drz := dqx)
  have h := (hU.mul_const dqx).sub (hUZ.mul_const qx) |>.sub_const
    (qx ^ 2 / restartFourC)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    rfl
  · rfl

lemma restartFourPReducedKernelOffDiagonalSynthetic_hasDerivAt_alpha
    {q a h0 h1 x z : ℝ}
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hxa : x ≠ a) (hza : z ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourPReducedKernelOffDiagonalSyntheticArithmetic
        q t h0 h1 x z)
      (restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x z) a := by
  let Da : ℝ → ℝ := fun t ↦ restartFourDeltaSyntheticArithmetic q h0 h1 t
  let Ra : ℝ → ℝ := restartFourPArithmeticValue
  let da := Da a
  let dda := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 a
  let ra := Ra a
  let dra := restartFourPArithmeticDeriv a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaPlusArithmetic h0 h1 z
  let px := restartFourPArithmeticValue x
  let pz := restartFourPArithmeticValue z
  have hDa : HasDerivAt Da dda a :=
    restartFourDeltaSynthetic_hasDerivAt q h0 h1 a
  have hRa : HasDerivAt Ra dra a := restartFourPArithmeticValue_hasDerivAt a
  have hBx := restartFourReducedBase_comp_hasDerivAt
    hDa rfl hRa rfl hpa hxa (dz := dx) (rz := px)
  have hBz := restartFourReducedBase_comp_hasDerivAt
    hDa rfl hRa rfl hpa hza (dz := dz) (rz := pz)
  have h := ((hBz.mul_const px).sub (hBx.mul_const pz)).div_const (x - z)
    |>.sub_const (pz * px / restartFourC)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp only [restartFourPReducedKernelOffDiagonalSyntheticArithmetic,
      restartFourReducedKernel, Da, Ra, dx, dz, px, pz,
      Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  · rfl

lemma restartFourQReducedKernelOffDiagonalSynthetic_hasDerivAt_alpha
    {q a h0 h1 x z : ℝ}
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hxa : x ≠ a) (hza : z ≠ a) :
    HasDerivAt
      (fun t ↦ restartFourQReducedKernelOffDiagonalSyntheticArithmetic
        q t h0 h1 x z)
      (restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
        q a h0 h1 x z) a := by
  let Da : ℝ → ℝ := fun t ↦ restartFourDeltaSyntheticArithmetic q h0 h1 t
  let Ra : ℝ → ℝ := restartFourQArithmeticValue q
  let da := Da a
  let dda := restartFourDeltaSyntheticZDerivArithmetic q h0 h1 a
  let ra := Ra a
  let dra := restartFourQArithmeticDeriv q a
  let dx := restartFourDeltaPlusArithmetic h0 h1 x
  let dz := restartFourDeltaPlusArithmetic h0 h1 z
  let qx := -restartFourC / restartFourPArithmeticValue x
  let qz := -restartFourC / restartFourPArithmeticValue z
  have hDa : HasDerivAt Da dda a :=
    restartFourDeltaSynthetic_hasDerivAt q h0 h1 a
  have hRa : HasDerivAt Ra dra a := restartFourQArithmeticValue_hasDerivAt q a
  have hBx := restartFourReducedBase_comp_hasDerivAt
    hDa rfl hRa rfl hqa hxa (dz := dx) (rz := qx)
  have hBz := restartFourReducedBase_comp_hasDerivAt
    hDa rfl hRa rfl hqa hza (dz := dz) (rz := qz)
  have h := ((hBz.mul_const qx).sub (hBx.mul_const qz)).div_const (x - z)
    |>.sub_const (qz * qx / restartFourC)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp only [restartFourQReducedKernelOffDiagonalSyntheticArithmetic,
      restartFourReducedKernel, Da, Ra, dx, dz, qx, qz,
      Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  · rfl

lemma restartFourDeltaRatioSynthetic_hasDerivAt_alpha
    {q a h0 h1 x : ℝ} (hxa : x ≠ a) :
    HasDerivAt
      (fun t ↦
        (restartFourDeltaPlusArithmetic h0 h1 x -
            restartFourDeltaSyntheticArithmetic q h0 h1 t) / (x - t))
      (restartFourDeltaRatioSyntheticAlphaDerivArithmetic q a h0 h1 x) a := by
  have hnum := (hasDerivAt_const (x := a)
      (restartFourDeltaPlusArithmetic h0 h1 x)).sub
    (restartFourDeltaSynthetic_hasDerivAt q h0 h1 a)
  have hden : HasDerivAt (fun t : ℝ ↦ x - t) (-1) a := by
    have hden0 := (hasDerivAt_const (x := a) x).sub (hasDerivAt_id a)
    refine (hden0.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [] with t
    rfl
  have h := hnum.div hden (sub_ne_zero.mpr hxa)
  refine h.congr_deriv ?_
  simp only [restartFourDeltaRatioSyntheticAlphaDerivArithmetic,
    Pi.sub_apply]
  ring

lemma restartFourScaledTangentBracketDiagonalSynthetic_hasDerivAt_alpha
    {q a h0 h1 x : ℝ}
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0) (hxa : x ≠ a) :
    HasDerivAt
      (fun t ↦ (-2 / restartFourC) *
        restartFourTangentBracketDiagonalSyntheticArithmetic q t h0 h1 x)
      (restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic
        q a h0 h1 x
        (restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x)
        (restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x)) a := by
  have hkp := restartFourPReducedKernelDiagonalSynthetic_hasDerivAt_alpha
    (q := q) (a := a) (h0 := h0) (h1 := h1) (x := x) hpa hxa
  have hkq := restartFourQReducedKernelDiagonalSynthetic_hasDerivAt_alpha
    (q := q) (a := a) (h0 := h0) (h1 := h1) (x := x) hqa hxa
  have hrq := restartFourDeltaRatioSynthetic_hasDerivAt_alpha
    (q := q) (h0 := h0) (h1 := h1) hxa
  have hn := restartFourDirectNormalPlusArithmetic_hasDerivAt hpa hqa hxa
  have hbracket :=
    ((((hkp.const_mul (4 * restartFourC)).add
      (hkq.const_mul (4 * restartFourPArithmeticValue x ^ 2))).add_const
        (restartFourVCArithmetic x)).sub (hn.mul hrq)).const_mul
          (-2 / restartFourC)
  refine (hbracket.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp only [restartFourTangentBracketDiagonalSyntheticArithmetic,
      Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  · simp only [restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic]

lemma restartFourScaledTangentBracketOffDiagonalSynthetic_hasDerivAt_alpha
    {q a h0 h1 x y : ℝ}
    (hpa : restartFourPArithmeticValue a ≠ 0)
    (hqa : restartFourQArithmeticValue q a ≠ 0)
    (hxa : x ≠ a) (hya : y ≠ a) :
    HasDerivAt
      (fun t ↦ (-2 / restartFourC) *
        restartFourTangentBracketOffDiagonalSyntheticArithmetic
          q t h0 h1 x y)
      (restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic
        q a h0 h1 x y
        (restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x y)
        (restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
          q a h0 h1 x y)) a := by
  have hkp := restartFourPReducedKernelOffDiagonalSynthetic_hasDerivAt_alpha
    (q := q) (a := a) (h0 := h0) (h1 := h1) (x := x) (z := y)
    hpa hxa hya
  have hkq := restartFourQReducedKernelOffDiagonalSynthetic_hasDerivAt_alpha
    (q := q) (a := a) (h0 := h0) (h1 := h1) (x := x) (z := y)
    hqa hxa hya
  have hrq := restartFourDeltaRatioSynthetic_hasDerivAt_alpha
    (q := q) (h0 := h0) (h1 := h1) hya
  have hn := restartFourDirectNormalPlusArithmetic_hasDerivAt hpa hqa hxa
  let px := restartFourPArithmeticValue x
  let py := restartFourPArithmeticValue y
  have hkernel : HasDerivAt
      (fun t ↦ 4 * px *
        (restartFourC *
            restartFourPReducedKernelOffDiagonalSyntheticArithmetic
              q t h0 h1 x y / py +
          py * restartFourQReducedKernelOffDiagonalSyntheticArithmetic
              q t h0 h1 x y))
      (4 * px *
        (restartFourC *
            restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
              q a h0 h1 x y / py +
          py * restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic
              q a h0 h1 x y)) a := by
    have h0 := ((hkp.const_mul restartFourC).div_const py).add
      (hkq.const_mul py) |>.const_mul (4 * px)
    refine (h0.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [] with t
      simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply]
    · ring
  have hbracket := ((hkernel.add_const (restartFourVCArithmetic x)).sub
    (hn.mul hrq)).const_mul (-2 / restartFourC)
  refine (hbracket.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [] with t
    simp only [restartFourTangentBracketOffDiagonalSyntheticArithmetic,
      px, py, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  · simp only [restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic,
      px, py]

private lemma restartFourAlphaInterior_eventually_mem_for_spectral
    {a : ℝ}
    (ha : a ∈ Ioo restartFourAlphaLowerEndpoint
      restartFourAlphaUpperEndpoint) :
    ∀ᶠ t in nhds a, t ∈ restartFourAlphaInterval := by
  filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
  simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
    restartFourAlphaUpperEndpoint] using ⟨ht.1.le, ht.2.le⟩

theorem restartFourTangentRatePlusAlphaDeriv_eq_diagonalKernelCells
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ Ioo restartFourAlphaLowerEndpoint
      restartFourAlphaUpperEndpoint) (g : Fin 2) :
    restartFourTangentRatePlusAlphaDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q g)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)) =
      restartFourTangentRateDiagonalAlphaFromKernelCellsArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourPReducedKernelDiagonalSyntheticAlphaDerivArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g))
        (restartFourQReducedKernelDiagonalSyntheticAlphaDerivArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)) := by
  have haClosed : a ∈ restartFourAlphaInterval := by
    simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
      restartFourAlphaUpperEndpoint] using ⟨ha.1.le, ha.2.le⟩
  have hpa := restartFourPArithmetic_alpha_ne_zero haClosed
  have hqa := restartFourQArithmetic_alpha_ne_zero hq haClosed
  have hxa := restartFourExternalScalar_ne_alpha hq haClosed g
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x := restartFourExternalScalar q g
  let dy := restartFourDeltaPlusArithmetic h0 h1 x
  have hactual := restartFourTangentRatePlusArithmetic_hasDerivAt
    (q := q) (a := a) (h0 := h0) (h1 := h1) (x := x) (y := x) (dy := dy)
    (by
      apply mul_ne_zero <;> apply sub_ne_zero.mpr
      · have hh := restartFourCritical_removedZero_mem hq
        dsimp [h0]
        norm_num [restartFourAlphaInterval] at haClosed hh ⊢
        linarith
      · have hh := restartFourCritical_removedOne_mem hq
        dsimp [h1]
        norm_num [restartFourAlphaInterval] at haClosed hh ⊢
        linarith)
    hpa hqa hxa (restartFourAlpha_ne_zero haClosed).symm
      (restartFourAlpha_ne_one haClosed).symm
  have hsynthetic :=
    restartFourScaledTangentBracketDiagonalSynthetic_hasDerivAt_alpha
      (q := q) (a := a) (h0 := h0) (h1 := h1) (x := x) hpa hqa hxa
  have heq :
      (fun t ↦ restartFourTangentRatePlusArithmetic q t h0 h1 x x dy) =ᶠ[
        nhds a]
      (fun t ↦ (-2 / restartFourC) *
        restartFourTangentBracketDiagonalSyntheticArithmetic q t h0 h1 x) := by
    filter_upwards [restartFourAlphaInterior_eventually_mem_for_spectral ha]
      with t ht
    rw [restartFourTangentRatePlus_eq_bracketReducedArithmetic]
    rw [restartFourTangentBracketDiagonalSynthetic_eq_reduced hq ht g]
  have hslope := hactual.congr_of_eventuallyEq heq.symm |>.unique hsynthetic
  simpa [h0, h1, x, dy] using hslope

theorem restartFourTangentRatePlusAlphaDeriv_eq_offDiagonalKernelCells
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ Ioo restartFourAlphaLowerEndpoint
      restartFourAlphaUpperEndpoint) {g h : Fin 2} (hgh : g ≠ h) :
    restartFourTangentRatePlusAlphaDerivArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h)
        (restartFourDeltaPlusArithmetic
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q h)) =
      restartFourTangentRateOffDiagonalAlphaFromKernelCellsArithmetic q a
        (restartFourMinusRootBranch q 2)
        (restartFourMinusRootBranch q 5)
        (restartFourExternalScalar q g)
        (restartFourExternalScalar q h)
        (restartFourPReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)
          (restartFourExternalScalar q h))
        (restartFourQReducedKernelOffDiagonalSyntheticAlphaDerivArithmetic q a
          (restartFourMinusRootBranch q 2)
          (restartFourMinusRootBranch q 5)
          (restartFourExternalScalar q g)
          (restartFourExternalScalar q h)) := by
  have haClosed : a ∈ restartFourAlphaInterval := by
    simpa [restartFourAlphaInterval, restartFourAlphaLowerEndpoint,
      restartFourAlphaUpperEndpoint] using ⟨ha.1.le, ha.2.le⟩
  have hpa := restartFourPArithmetic_alpha_ne_zero haClosed
  have hqa := restartFourQArithmetic_alpha_ne_zero hq haClosed
  have hxa := restartFourExternalScalar_ne_alpha hq haClosed g
  have hya := restartFourExternalScalar_ne_alpha hq haClosed h
  let h0 := restartFourMinusRootBranch q 2
  let h1 := restartFourMinusRootBranch q 5
  let x := restartFourExternalScalar q g
  let y := restartFourExternalScalar q h
  let dy := restartFourDeltaPlusArithmetic h0 h1 y
  have hactual := restartFourTangentRatePlusArithmetic_hasDerivAt
    (q := q) (a := a) (h0 := h0) (h1 := h1) (x := x) (y := y) (dy := dy)
    (by
      apply mul_ne_zero <;> apply sub_ne_zero.mpr
      · have hh := restartFourCritical_removedZero_mem hq
        dsimp [h0]
        norm_num [restartFourAlphaInterval] at haClosed hh ⊢
        linarith
      · have hh := restartFourCritical_removedOne_mem hq
        dsimp [h1]
        norm_num [restartFourAlphaInterval] at haClosed hh ⊢
        linarith)
    hpa hqa hxa (restartFourAlpha_ne_zero haClosed).symm
      (restartFourAlpha_ne_one haClosed).symm
  have hsynthetic :=
    restartFourScaledTangentBracketOffDiagonalSynthetic_hasDerivAt_alpha
      (q := q) (a := a) (h0 := h0) (h1 := h1) (x := x) (y := y)
      hpa hqa hxa hya
  have heq :
      (fun t ↦ restartFourTangentRatePlusArithmetic q t h0 h1 x y dy) =ᶠ[
        nhds a]
      (fun t ↦ (-2 / restartFourC) *
        restartFourTangentBracketOffDiagonalSyntheticArithmetic
          q t h0 h1 x y) := by
    filter_upwards [restartFourAlphaInterior_eventually_mem_for_spectral ha]
      with t ht
    rw [restartFourTangentRatePlus_eq_bracketReducedArithmetic]
    rw [restartFourTangentBracketOffDiagonalSynthetic_eq_reduced hq ht hgh]
  have hslope := hactual.congr_of_eventuallyEq heq.symm |>.unique hsynthetic
  simpa [h0, h1, x, y, dy] using hslope

end

end ProofProject

module

public import ProofProject.RestartFourSpectralBranchPrimitiveSlopeCells
public import ProofProject.RestartFourSpectralAlphaBridge

@[expose] public section


/-!
# Directional jets for the reduced alpha-kernel cells

These are the six cancellation-preserving kernel cells already used for the
first alpha derivative, now evaluated in the total q direction.  The removed
quadratic is represented by its exact quotient jet; on the critical root
branches this agrees with the coefficient-level synthetic quotient.
-/

namespace ProofProject

noncomputable section

open Filter Set
open RestartFourScalarJet

def restartFourReducedBaseZAlphaDerivCellJet
    (da dda ra dra dz ddz rz drz a z : RestartFourScalarJet) :
    RestartFourScalarJet :=
  let n := sub (mul (div da ra) rz) dz
  let nz := sub (mul (div da ra) drz) ddz
  let du := div (sub (mul dda ra) (mul da dra)) (mul ra ra)
  let dn := mul du rz
  let dnz := mul du drz
  let v := mul (const restartFourC) (sub z a)
  let dv := const (-restartFourC)
  let top := sub (mul nz v) (mul n (const restartFourC))
  let dtop := sub (add (mul dnz v) (mul nz dv))
    (mul dn (const restartFourC))
  let v2 := mul v v
  div (sub (mul dtop v2)
      (mul top (mul (mul (const 2) v) dv)))
    (mul v2 v2)

@[simp] theorem restartFourReducedBaseZAlphaDerivCellJet_value
    (da dda ra dra dz ddz rz drz a z : RestartFourScalarJet) :
    (restartFourReducedBaseZAlphaDerivCellJet
      da dda ra dra dz ddz rz drz a z).value =
      restartFourReducedBaseZAlphaDerivArithmetic
        da.value dda.value ra.value dra.value dz.value ddz.value
        rz.value drz.value a.value z.value := by
  simp only [restartFourReducedBaseZAlphaDerivCellJet,
    restartFourReducedBaseZAlphaDerivArithmetic,
    RestartFourScalarJet.const, RestartFourScalarJet.add,
    RestartFourScalarJet.sub, RestartFourScalarJet.mul,
    RestartFourScalarJet.div, pow_two]

theorem restartFourReducedBaseZAlphaDerivCellJet_realizesAt
    {da dda ra dra dz ddz rz drz a z : RestartFourScalarJet}
    {Da DDa Ra DRa Dz DDz Rz DRz A Z : ℝ → ℝ} {t : ℝ}
    (hda : da.RealizesAt Da t) (hdda : dda.RealizesAt DDa t)
    (hra : ra.RealizesAt Ra t) (hdra : dra.RealizesAt DRa t)
    (hdz : dz.RealizesAt Dz t) (hddz : ddz.RealizesAt DDz t)
    (hrz : rz.RealizesAt Rz t) (hdrz : drz.RealizesAt DRz t)
    (ha : a.RealizesAt A t) (hz : z.RealizesAt Z t)
    (hraNe : ra.value ≠ 0) (hza : z.value ≠ a.value) :
    (restartFourReducedBaseZAlphaDerivCellJet
      da dda ra dra dz ddz rz drz a z).RealizesAt
      (fun s ↦ restartFourReducedBaseZAlphaDerivArithmetic
        (Da s) (DDa s) (Ra s) (DRa s) (Dz s) (DDz s)
        (Rz s) (DRz s) (A s) (Z s)) t := by
  have hratio := hda.div hra hraNe
  have hn := (hratio.mul hrz).sub hdz
  have hnz := (hratio.mul hdrz).sub hddz
  have hra2 := hra.mul hra
  have hra2Ne : (mul ra ra).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hraNe hraNe
  have hdu := ((hdda.mul hra).sub (hda.mul hdra)).div hra2 hra2Ne
  have hdn := hdu.mul hrz
  have hdnz := hdu.mul hdrz
  have hv := (realizesAt_const restartFourC t).mul (hz.sub ha)
  have hdv := realizesAt_const (-restartFourC) t
  have hvNe : (mul (const restartFourC) (sub z a)).value ≠ 0 := by
    simp only [RestartFourScalarJet.mul, RestartFourScalarJet.const,
      RestartFourScalarJet.sub]
    exact mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hza)
  have hv2 := hv.mul hv
  have hv2Ne : (mul (mul (const restartFourC) (sub z a))
      (mul (const restartFourC) (sub z a))).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hvNe hvNe
  have htop := (hnz.mul hv).sub (hn.mul (realizesAt_const restartFourC t))
  have hdtop := ((hdnz.mul hv).add (hnz.mul hdv)).sub
    (hdn.mul (realizesAt_const restartFourC t))
  have htwovdv := ((realizesAt_const (2 : ℝ) t).mul hv).mul hdv
  have hnum := (hdtop.mul hv2).sub (htop.mul htwovdv)
  have hden := hv2.mul hv2
  have hdenNe : (mul
      (mul (mul (const restartFourC) (sub z a))
        (mul (const restartFourC) (sub z a)))
      (mul (mul (const restartFourC) (sub z a))
        (mul (const restartFourC) (sub z a)))).value ≠ 0 := by
    simpa only [RestartFourScalarJet.mul] using mul_ne_zero hv2Ne hv2Ne
  apply (hnum.div hden hdenNe).congr_fun
  funext s
  simp only [restartFourReducedBaseZAlphaDerivArithmetic, pow_two,
    Pi.div_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]

def restartFourPDiagonalKernelAlphaCellJet
    (da dda pa dpa dx ddx px dpx a x : RestartFourScalarJet) :
    RestartFourScalarJet :=
  let dux := restartFourReducedBaseAlphaDerivJet
    da dda pa dpa dx px a x
  let ddux := restartFourReducedBaseZAlphaDerivCellJet
    da dda pa dpa dx ddx px dpx a x
  sub (mul dux dpx) (mul ddux px)

def restartFourQDiagonalKernelAlphaCellJet
    (da dda qa dqa dx ddx qx dqx a x : RestartFourScalarJet) :
    RestartFourScalarJet :=
  let dux := restartFourReducedBaseAlphaDerivJet
    da dda qa dqa dx qx a x
  let ddux := restartFourReducedBaseZAlphaDerivCellJet
    da dda qa dqa dx ddx qx dqx a x
  sub (mul dux dqx) (mul ddux qx)

def restartFourPOffDiagonalKernelAlphaCellJet
    (da dda pa dpa dx dz px pz a x z : RestartFourScalarJet) :
    RestartFourScalarJet :=
  let dbx := restartFourReducedBaseAlphaDerivJet
    da dda pa dpa dx px a x
  let dbz := restartFourReducedBaseAlphaDerivJet
    da dda pa dpa dz pz a z
  div (sub (mul dbz px) (mul dbx pz)) (sub x z)

def restartFourQOffDiagonalKernelAlphaCellJet
    (da dda qa dqa dx dz qx qz a x z : RestartFourScalarJet) :
    RestartFourScalarJet :=
  let dbx := restartFourReducedBaseAlphaDerivJet
    da dda qa dqa dx qx a x
  let dbz := restartFourReducedBaseAlphaDerivJet
    da dda qa dqa dz qz a z
  div (sub (mul dbz qx) (mul dbx qz)) (sub x z)

def restartFourPDiagonalKernelAlphaBranchJet
    (q a h0 h1 x : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDerivJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let ddx := restartFourDeltaQuotientAlphaDerivJet q h0 h1 x
  restartFourPDiagonalKernelAlphaCellJet da dda
    (restartFourPArithmeticJet a) (restartFourPArithmeticDerivJet a)
    dx ddx (restartFourPArithmeticJet x) (restartFourPArithmeticDerivJet x)
    a x

def restartFourQDiagonalKernelAlphaBranchJet
    (q a h0 h1 x : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDerivJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let ddx := restartFourDeltaQuotientAlphaDerivJet q h0 h1 x
  let px := restartFourPArithmeticJet x
  let qx := div (const (-restartFourC)) px
  restartFourQDiagonalKernelAlphaCellJet da dda
    (restartFourQArithmeticJet q a) (restartFourQArithmeticDerivJet q a)
    dx ddx qx (restartFourQArithmeticDerivJet q x) a x

def restartFourPOffDiagonalKernelAlphaBranchJet
    (q a h0 h1 x z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDerivJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let dz := restartFourDeltaPlusJet h0 h1 z
  restartFourPOffDiagonalKernelAlphaCellJet da dda
    (restartFourPArithmeticJet a) (restartFourPArithmeticDerivJet a)
    dx dz (restartFourPArithmeticJet x) (restartFourPArithmeticJet z) a x z

def restartFourQOffDiagonalKernelAlphaBranchJet
    (q a h0 h1 x z : RestartFourScalarJet) : RestartFourScalarJet :=
  let da := restartFourDeltaQuotientJet q h0 h1 a
  let dda := restartFourDeltaQuotientAlphaDerivJet q h0 h1 a
  let dx := restartFourDeltaPlusJet h0 h1 x
  let dz := restartFourDeltaPlusJet h0 h1 z
  let px := restartFourPArithmeticJet x
  let pz := restartFourPArithmeticJet z
  let qx := div (const (-restartFourC)) px
  let qz := div (const (-restartFourC)) pz
  restartFourQOffDiagonalKernelAlphaCellJet da dda
    (restartFourQArithmeticJet q a) (restartFourQArithmeticDerivJet q a)
    dx dz qx qz a x z

def restartFourPDiagonalKernelAlphaBranchSlopeArithmetic
    (q a alphaSlope h0 h1 x : ℝ) : ℝ :=
  (restartFourPDiagonalKernelAlphaBranchJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourQDiagonalKernelAlphaBranchSlopeArithmetic
    (q a alphaSlope h0 h1 x : ℝ) : ℝ :=
  (restartFourQDiagonalKernelAlphaBranchJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩).slope

def restartFourPOffDiagonalKernelAlphaBranchSlopeArithmetic
    (q a alphaSlope h0 h1 x z : ℝ) : ℝ :=
  (restartFourPOffDiagonalKernelAlphaBranchJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
    ⟨z, restartFourPlusRootQDerivArithmetic z⟩).slope

def restartFourQOffDiagonalKernelAlphaBranchSlopeArithmetic
    (q a alphaSlope h0 h1 x z : ℝ) : ℝ :=
  (restartFourQOffDiagonalKernelAlphaBranchJet
    ⟨q, 1⟩ ⟨a, alphaSlope⟩
    ⟨h0, restartFourMinusRootQDerivArithmetic h0⟩
    ⟨h1, restartFourMinusRootQDerivArithmetic h1⟩
    ⟨x, restartFourPlusRootQDerivArithmetic x⟩
    ⟨z, restartFourPlusRootQDerivArithmetic z⟩).slope

end

end ProofProject

module

public import ProofProject.SmoothLocalSquareCancellation

@[expose] public section


/-!
# Geometry inherited through an outer signed-amplitude square

Coordinates are `((((x,H),y),s),z)`: `x` is the primary signed amplitude,
`y` the opposite signed amplitude, `s` the opposite normal, and `z` the
primary normal.  If `delta = x² q`, then corner vanishing, the opposite
normal first jet, deleted-face vanishing, and opposite-amplitude evenness
pass from `delta` to the regular quotient `q`.  The only issue is the slice
`x = 0`; local square cancellation handles it uniformly.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

abbrev OuterSquareRemainder := ℝ × ℝ
abbrev OuterSquarePoint := (((OuterSquareRemainder × ℝ) × ℝ) × ℝ)

/-- All four collision-germ properties descend through an outer signed
amplitude square factor. -/
theorem outerSquareGeometry_of_factor
    {delta q : OuterSquarePoint → ℝ} {H₀ : ℝ}
    (hq : ContDiffAt ℝ 4 q (((((0, H₀), 0), 0), 0)))
    (hfactor : ∀ᶠ p in nhds (((((0, H₀), 0), 0), 0)),
      delta p = p.1.1.1.1 ^ 2 * q p)
    (hcornerDelta : ∀ᶠ ry in nhds (((0, H₀), 0)),
      delta ((ry, 0), 0) = 0)
    (hoppositeLinearDelta : ∀ᶠ ry in nhds (((0, H₀), 0)),
      fderiv ℝ (fun p : (OuterSquareRemainder × ℝ) × ℝ ↦
        delta (p, 0)) (ry, 0) (0, 1) = 0)
    (hoppositeFaceDelta : ∀ᶠ rs in nhds (((0, H₀), 0)),
      delta ((((rs.1.1, rs.1.2), 0), rs.2), 0) = 0)
    (hamplitudeEvenDelta :
      (fun p : (OuterSquareRemainder × ℝ) × ℝ ↦
        delta ((((p.1.1.1, p.1.1.2), -p.1.2), p.2), 0)) =ᶠ[
          nhds ((((0, H₀), 0), 0))]
      (fun p : (OuterSquareRemainder × ℝ) × ℝ ↦
        delta ((((p.1.1.1, p.1.1.2), p.1.2), p.2), 0))) :
    (∀ᶠ ry in nhds (((0, H₀), 0)), q ((ry, 0), 0) = 0) ∧
    (∀ᶠ ry in nhds (((0, H₀), 0)),
      fderiv ℝ (fun p : (OuterSquareRemainder × ℝ) × ℝ ↦
        q (p, 0)) (ry, 0) (0, 1) = 0) ∧
    (∀ᶠ rs in nhds (((0, H₀), 0)),
      q ((((rs.1.1, rs.1.2), 0), rs.2), 0) = 0) ∧
    ((fun p : (OuterSquareRemainder × ℝ) × ℝ ↦
        q ((((p.1.1.1, p.1.1.2), -p.1.2), p.2), 0)) =ᶠ[
          nhds ((((0, H₀), 0), 0))]
      (fun p : (OuterSquareRemainder × ℝ) × ℝ ↦
        q ((((p.1.1.1, p.1.1.2), p.1.2), p.2), 0))) := by
  let base : OuterSquarePoint := ((((0, H₀), 0), 0), 0)

  /- Corner zero. -/
  let cornerAssoc : ℝ × (ℝ × ℝ) → OuterSquarePoint :=
    fun p ↦ (((((p.1, p.2.1), p.2.2), 0), 0))
  let cornerQ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ q (cornerAssoc p)
  have hcornerAssoc : ContDiff ℝ 4 cornerAssoc := by
    dsimp [cornerAssoc]
    fun_prop
  have hcornerAssocBase : cornerAssoc (0, (H₀, 0)) = base := by
    rfl
  have hcornerQ : ContDiffAt ℝ 4 cornerQ (0, (H₀, 0)) := by
    have houter : ContDiffAt ℝ 4 q (cornerAssoc (0, (H₀, 0))) := by
      rw [hcornerAssocBase]
      exact hq
    exact houter.comp (0, (H₀, 0)) hcornerAssoc.contDiffAt
  have hcornerAssocT : Tendsto cornerAssoc
      (nhds (0, (H₀, 0))) (nhds base) := by
    rw [← hcornerAssocBase]
    exact hcornerAssoc.continuous.continuousAt.tendsto
  have hfactorCorner := hcornerAssocT.eventually hfactor
  let cornerToRy : ℝ × (ℝ × ℝ) → OuterSquareRemainder × ℝ :=
    fun p ↦ ((p.1, p.2.1), p.2.2)
  have hcornerToRy : ContinuousAt cornerToRy (0, (H₀, 0)) := by
    dsimp [cornerToRy]
    fun_prop
  have hcornerToRyBase : cornerToRy (0, (H₀, 0)) = ((0, H₀), 0) := by
    rfl
  have hcornerDelta' : ∀ᶠ p in nhds (0, (H₀, 0)),
      delta (cornerAssoc p) = 0 := by
    have ht : Tendsto cornerToRy (nhds (0, (H₀, 0)))
        (nhds ((0, H₀), 0)) := by
      rw [← hcornerToRyBase]
      exact hcornerToRy.tendsto
    simpa [cornerAssoc, cornerToRy] using ht.eventually hcornerDelta
  have hcornerFactor : ∀ᶠ p in nhds (0, (H₀, 0)),
      p.1 ^ 2 * cornerQ p = 0 := by
    filter_upwards [hfactorCorner, hcornerDelta'] with p hf hd
    calc
      p.1 ^ 2 * cornerQ p = delta (cornerAssoc p) := by
        simpa [cornerQ, cornerAssoc] using hf.symm
      _ = 0 := hd
  have hcornerQZero : ∀ᶠ p in nhds (0, (H₀, 0)), cornerQ p = 0 :=
    eventually_eq_zero_of_contDiffAt_of_fst_sq_mul_eq_zero
      hcornerQ hcornerFactor
  let ryToCorner : OuterSquareRemainder × ℝ → ℝ × (ℝ × ℝ) :=
    fun ry ↦ (ry.1.1, (ry.1.2, ry.2))
  have hryToCorner : ContinuousAt ryToCorner ((0, H₀), 0) := by
    dsimp [ryToCorner]
    fun_prop
  have hryToCornerBase : ryToCorner ((0, H₀), 0) = (0, (H₀, 0)) := by
    rfl
  have hcornerQFinal : ∀ᶠ ry in nhds ((0, H₀), 0),
      q ((ry, 0), 0) = 0 := by
    have ht : Tendsto ryToCorner (nhds ((0, H₀), 0))
        (nhds (0, (H₀, 0))) := by
      rw [← hryToCornerBase]
      exact hryToCorner.tendsto
    simpa [cornerQ, cornerAssoc, ryToCorner] using
      ht.eventually hcornerQZero

  /- Deleted-support face zero. -/
  let faceAssoc : ℝ × (ℝ × ℝ) → OuterSquarePoint :=
    fun p ↦ (((((p.1, p.2.1), 0), p.2.2), 0))
  let faceQ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ q (faceAssoc p)
  have hfaceAssoc : ContDiff ℝ 4 faceAssoc := by
    dsimp [faceAssoc]
    fun_prop
  have hfaceAssocBase : faceAssoc (0, (H₀, 0)) = base := by
    rfl
  have hfaceQ : ContDiffAt ℝ 4 faceQ (0, (H₀, 0)) := by
    have houter : ContDiffAt ℝ 4 q (faceAssoc (0, (H₀, 0))) := by
      rw [hfaceAssocBase]
      exact hq
    exact houter.comp (0, (H₀, 0)) hfaceAssoc.contDiffAt
  have hfaceAssocT : Tendsto faceAssoc
      (nhds (0, (H₀, 0))) (nhds base) := by
    rw [← hfaceAssocBase]
    exact hfaceAssoc.continuous.continuousAt.tendsto
  have hfactorFace := hfaceAssocT.eventually hfactor
  let faceToRs : ℝ × (ℝ × ℝ) → OuterSquareRemainder × ℝ :=
    fun p ↦ ((p.1, p.2.1), p.2.2)
  have hfaceToRs : ContinuousAt faceToRs (0, (H₀, 0)) := by
    dsimp [faceToRs]
    fun_prop
  have hfaceToRsBase : faceToRs (0, (H₀, 0)) = ((0, H₀), 0) := by
    rfl
  have hfaceDelta' : ∀ᶠ p in nhds (0, (H₀, 0)),
      delta (faceAssoc p) = 0 := by
    have ht : Tendsto faceToRs (nhds (0, (H₀, 0)))
        (nhds ((0, H₀), 0)) := by
      rw [← hfaceToRsBase]
      exact hfaceToRs.tendsto
    simpa [faceAssoc, faceToRs] using ht.eventually hoppositeFaceDelta
  have hfaceFactor : ∀ᶠ p in nhds (0, (H₀, 0)),
      p.1 ^ 2 * faceQ p = 0 := by
    filter_upwards [hfactorFace, hfaceDelta'] with p hf hd
    calc
      p.1 ^ 2 * faceQ p = delta (faceAssoc p) := by
        simpa [faceQ, faceAssoc] using hf.symm
      _ = 0 := hd
  have hfaceQZero : ∀ᶠ p in nhds (0, (H₀, 0)), faceQ p = 0 :=
    eventually_eq_zero_of_contDiffAt_of_fst_sq_mul_eq_zero
      hfaceQ hfaceFactor
  let rsToFace : OuterSquareRemainder × ℝ → ℝ × (ℝ × ℝ) :=
    fun rs ↦ (rs.1.1, (rs.1.2, rs.2))
  have hrsToFace : ContinuousAt rsToFace ((0, H₀), 0) := by
    dsimp [rsToFace]
    fun_prop
  have hrsToFaceBase : rsToFace ((0, H₀), 0) = (0, (H₀, 0)) := by
    rfl
  have hfaceQFinal : ∀ᶠ rs in nhds ((0, H₀), 0),
      q ((((rs.1.1, rs.1.2), 0), rs.2), 0) = 0 := by
    have ht : Tendsto rsToFace (nhds ((0, H₀), 0))
        (nhds (0, (H₀, 0))) := by
      rw [← hrsToFaceBase]
      exact hrsToFace.tendsto
    simpa [faceQ, faceAssoc, rsToFace] using ht.eventually hfaceQZero

  /- Opposite-amplitude evenness. -/
  let evenMinus : ℝ × ((ℝ × ℝ) × ℝ) → OuterSquarePoint :=
    fun p ↦ (((((p.1, p.2.1.1), -p.2.1.2), p.2.2), 0))
  let evenPlus : ℝ × ((ℝ × ℝ) × ℝ) → OuterSquarePoint :=
    fun p ↦ (((((p.1, p.2.1.1), p.2.1.2), p.2.2), 0))
  let evenDifference : ℝ × ((ℝ × ℝ) × ℝ) → ℝ :=
    fun p ↦ q (evenMinus p) - q (evenPlus p)
  have hevenMinus : ContDiff ℝ 4 evenMinus := by
    dsimp [evenMinus]
    fun_prop
  have hevenPlus : ContDiff ℝ 4 evenPlus := by
    dsimp [evenPlus]
    fun_prop
  have hevenMinusBase : evenMinus (0, ((H₀, 0), 0)) = base := by
    simp [evenMinus, base]
  have hevenPlusBase : evenPlus (0, ((H₀, 0), 0)) = base := by
    rfl
  have hevenDifference : ContDiffAt ℝ 4 evenDifference
      (0, ((H₀, 0), 0)) := by
    have hm : ContDiffAt ℝ 4 q (evenMinus (0, ((H₀, 0), 0))) := by
      rw [hevenMinusBase]
      exact hq
    have hp : ContDiffAt ℝ 4 q (evenPlus (0, ((H₀, 0), 0))) := by
      rw [hevenPlusBase]
      exact hq
    exact (hm.comp _ hevenMinus.contDiffAt).sub
      (hp.comp _ hevenPlus.contDiffAt)
  have hevenMinusT : Tendsto evenMinus (nhds (0, ((H₀, 0), 0)))
      (nhds base) := by
    rw [← hevenMinusBase]
    exact hevenMinus.continuous.continuousAt.tendsto
  have hevenPlusT : Tendsto evenPlus (nhds (0, ((H₀, 0), 0)))
      (nhds base) := by
    rw [← hevenPlusBase]
    exact hevenPlus.continuous.continuousAt.tendsto
  have hfactorEvenMinus := hevenMinusT.eventually hfactor
  have hfactorEvenPlus := hevenPlusT.eventually hfactor
  let evenToOriginal : ℝ × ((ℝ × ℝ) × ℝ) →
      (OuterSquareRemainder × ℝ) × ℝ :=
    fun p ↦ (((p.1, p.2.1.1), p.2.1.2), p.2.2)
  have hevenToOriginal : ContinuousAt evenToOriginal
      (0, ((H₀, 0), 0)) := by
    dsimp [evenToOriginal]
    fun_prop
  have hevenToOriginalBase : evenToOriginal (0, ((H₀, 0), 0)) =
      (((0, H₀), 0), 0) := by
    rfl
  have hevenDelta' := (by
    have ht : Tendsto evenToOriginal (nhds (0, ((H₀, 0), 0)))
        (nhds (((0, H₀), 0), 0)) := by
      rw [← hevenToOriginalBase]
      exact hevenToOriginal.tendsto
    exact ht.eventually hamplitudeEvenDelta)
  have hevenFactor : ∀ᶠ p in nhds (0, ((H₀, 0), 0)),
      p.1 ^ 2 * evenDifference p = 0 := by
    filter_upwards [hfactorEvenMinus, hfactorEvenPlus, hevenDelta']
      with p hm hp he
    calc
      p.1 ^ 2 * evenDifference p =
          p.1 ^ 2 * q (evenMinus p) - p.1 ^ 2 * q (evenPlus p) := by
        simp only [evenDifference]
        ring
      _ = delta (evenMinus p) - delta (evenPlus p) := by rw [← hm, ← hp]
      _ = 0 := by
        simpa [evenMinus, evenPlus, evenToOriginal] using sub_eq_zero.mpr he
  have hevenDifferenceZero : ∀ᶠ p in nhds (0, ((H₀, 0), 0)),
      evenDifference p = 0 :=
    eventually_eq_zero_of_contDiffAt_of_fst_sq_mul_eq_zero
      hevenDifference hevenFactor
  let originalToEven : (OuterSquareRemainder × ℝ) × ℝ →
      ℝ × ((ℝ × ℝ) × ℝ) :=
    fun p ↦ (p.1.1.1, ((p.1.1.2, p.1.2), p.2))
  have horiginalToEven : ContinuousAt originalToEven
      (((0, H₀), 0), 0) := by
    dsimp [originalToEven]
    fun_prop
  have horiginalToEvenBase : originalToEven (((0, H₀), 0), 0) =
      (0, ((H₀, 0), 0)) := by
    rfl
  have hevenQFinal :
      (fun p : (OuterSquareRemainder × ℝ) × ℝ ↦
        q ((((p.1.1.1, p.1.1.2), -p.1.2), p.2), 0)) =ᶠ[
          nhds ((((0, H₀), 0), 0))]
      (fun p : (OuterSquareRemainder × ℝ) × ℝ ↦
        q ((((p.1.1.1, p.1.1.2), p.1.2), p.2), 0)) := by
    have ht : Tendsto originalToEven (nhds (((0, H₀), 0), 0))
        (nhds (0, ((H₀, 0), 0))) := by
      rw [← horiginalToEvenBase]
      exact horiginalToEven.tendsto
    have hpull := ht.eventually hevenDifferenceZero
    filter_upwards [hpull] with p hp
    exact sub_eq_zero.mp (by
      simpa [evenDifference, evenMinus, evenPlus, originalToEven] using hp)

  /- Opposite-normal first jet. -/
  let resetPrimary : (OuterSquareRemainder × ℝ) × ℝ → OuterSquarePoint :=
    fun p ↦ (p, 0)
  let delta₀ : (OuterSquareRemainder × ℝ) × ℝ → ℝ :=
    fun p ↦ delta (resetPrimary p)
  let q₀ : (OuterSquareRemainder × ℝ) × ℝ → ℝ :=
    fun p ↦ q (resetPrimary p)
  let primaryAmplitude : (OuterSquareRemainder × ℝ) × ℝ → ℝ :=
    fun p ↦ p.1.1.1
  let factoredQ : (OuterSquareRemainder × ℝ) × ℝ → ℝ :=
    fun p ↦ primaryAmplitude p ^ 2 * q₀ p
  let normalBase : (OuterSquareRemainder × ℝ) × ℝ :=
    (((0, H₀), 0), 0)
  have hresetPrimary : ContDiff ℝ 4 resetPrimary := by
    dsimp [resetPrimary]
    fun_prop
  have hresetBase : resetPrimary normalBase = base := by
    rfl
  have hq₀ : ContDiffAt ℝ 4 q₀ normalBase := by
    have houter : ContDiffAt ℝ 4 q (resetPrimary normalBase) := by
      rw [hresetBase]
      exact hq
    exact houter.comp normalBase hresetPrimary.contDiffAt
  have hresetT : Tendsto resetPrimary (nhds normalBase) (nhds base) := by
    rw [← hresetBase]
    exact hresetPrimary.continuous.continuousAt.tendsto
  have hfactor₀ : delta₀ =ᶠ[nhds normalBase] factoredQ := by
    have hpull := hresetT.eventually hfactor
    filter_upwards [hpull] with p hp
    simpa [delta₀, q₀, factoredQ, primaryAmplitude, resetPrimary] using hp
  have hderivFactor : fderiv ℝ delta₀ =ᶠ[nhds normalBase]
      fderiv ℝ factoredQ := hfactor₀.fderiv
  have hq₀Diff : ∀ᶠ p in nhds normalBase, DifferentiableAt ℝ q₀ p :=
    (hq₀.eventually (by simp)).mono fun _ hp ↦
      hp.differentiableAt (by norm_num)
  have hprimaryDiff : Differentiable ℝ primaryAmplitude := by
    dsimp [primaryAmplitude]
    fun_prop
  have hprimarySqDiff : Differentiable ℝ
      (fun p ↦ primaryAmplitude p ^ 2) := hprimaryDiff.pow 2
  let oppositeDirection : (OuterSquareRemainder × ℝ) × ℝ := (0, 1)
  have hprimaryDirection (p : (OuterSquareRemainder × ℝ) × ℝ) :
      fderiv ℝ (fun p ↦ primaryAmplitude p ^ 2) p oppositeDirection = 0 := by
    let primaryCLM : ((OuterSquareRemainder × ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ OuterSquareRemainder ℝ).comp
          (ContinuousLinearMap.fst ℝ (OuterSquareRemainder × ℝ) ℝ))
    have hpa : HasFDerivAt primaryAmplitude primaryCLM p := by
      change HasFDerivAt (primaryCLM :
        ((OuterSquareRemainder × ℝ) × ℝ) → ℝ) primaryCLM p
      exact primaryCLM.hasFDerivAt
    have hsq := hpa.mul hpa
    rw [show (fun p ↦ primaryAmplitude p ^ 2) =
        primaryAmplitude * primaryAmplitude by
      funext x
      simp only [Pi.mul_apply]
      ring]
    rw [hsq.fderiv]
    simp [primaryCLM, oppositeDirection]
  have hfactoredDirectional : ∀ᶠ p in nhds normalBase,
      fderiv ℝ factoredQ p oppositeDirection =
        primaryAmplitude p ^ 2 * fderiv ℝ q₀ p oppositeDirection := by
    filter_upwards [hq₀Diff] with p hp
    rw [show factoredQ =
        (fun p ↦ (fun p ↦ primaryAmplitude p ^ 2) p * q₀ p) by rfl]
    rw [fderiv_fun_mul (hprimarySqDiff p) hp]
    change primaryAmplitude p ^ 2 * fderiv ℝ q₀ p oppositeDirection +
        q₀ p * fderiv ℝ (fun p ↦ primaryAmplitude p ^ 2) p
          oppositeDirection = _
    rw [hprimaryDirection]
    ring
  have hnormalFactorAt : ∀ᶠ ry in nhds ((0, H₀), 0),
      ry.1.1 ^ 2 *
        fderiv ℝ q₀ (ry, 0) oppositeDirection = 0 := by
    let embed : OuterSquareRemainder × ℝ →
        (OuterSquareRemainder × ℝ) × ℝ := fun ry ↦ (ry, 0)
    have hembed : ContinuousAt embed ((0, H₀), 0) := by
      dsimp [embed]
      fun_prop
    have hembedBase : embed ((0, H₀), 0) = normalBase := by
      rfl
    have ht : Tendsto embed (nhds ((0, H₀), 0)) (nhds normalBase) := by
      rw [← hembedBase]
      exact hembed.tendsto
    have hderivFactor' := ht.eventually hderivFactor
    have hfactoredDirectional' := ht.eventually hfactoredDirectional
    filter_upwards [hoppositeLinearDelta, hderivFactor',
      hfactoredDirectional'] with ry hd heq hcalc
    have heqApply := congrArg (fun T :
        (((OuterSquareRemainder × ℝ) × ℝ) →L[ℝ] ℝ) ↦
          T oppositeDirection) heq
    rw [hcalc] at heqApply
    simpa [delta₀, resetPrimary, oppositeDirection, primaryAmplitude]
      using heqApply.symm.trans hd
  let normalDerivativeAssoc : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    fderiv ℝ q₀ ((((p.1, p.2.1), p.2.2), 0)) oppositeDirection
  have hq₀fderiv : ContDiffAt ℝ 3 (fderiv ℝ q₀) normalBase :=
    hq₀.fderiv_right (m := 3) (by norm_num)
  have hnormalAssocMap : ContDiff ℝ 3
      (fun p : ℝ × (ℝ × ℝ) ↦
        ((((p.1, p.2.1), p.2.2), (0 : ℝ)) :
          (OuterSquareRemainder × ℝ) × ℝ)) := by
    fun_prop
  have hnormalAssocMapBase :
      ((((0, H₀), 0), 0) : (OuterSquareRemainder × ℝ) × ℝ) =
        normalBase := by rfl
  have hnormalDerivativeAssoc : ContDiffAt ℝ 3 normalDerivativeAssoc
      (0, (H₀, 0)) := by
    have hcomp : ContDiffAt ℝ 3
        (fun p : ℝ × (ℝ × ℝ) ↦
          fderiv ℝ q₀
            ((((p.1, p.2.1), p.2.2), (0 : ℝ)) :
              (OuterSquareRemainder × ℝ) × ℝ))
        (0, (H₀, 0)) := by
      exact hq₀fderiv.comp (0, (H₀, 0)) hnormalAssocMap.contDiffAt
    have heval : ContDiff ℝ 3
        (fun T : (((OuterSquareRemainder × ℝ) × ℝ) →L[ℝ] ℝ) ↦
          T oppositeDirection) := by
      fun_prop
    exact heval.contDiffAt.comp (0, (H₀, 0)) hcomp
  let normalRyToAssoc : OuterSquareRemainder × ℝ → ℝ × (ℝ × ℝ) :=
    fun ry ↦ (ry.1.1, (ry.1.2, ry.2))
  have hnormalRyToAssoc : ContinuousAt normalRyToAssoc ((0, H₀), 0) := by
    dsimp [normalRyToAssoc]
    fun_prop
  have hnormalRyToAssocBase : normalRyToAssoc ((0, H₀), 0) =
      (0, (H₀, 0)) := by rfl
  have hnormalFactorAssoc : ∀ᶠ p in nhds (0, (H₀, 0)),
      p.1 ^ 2 * normalDerivativeAssoc p = 0 := by
    have ht : Tendsto normalRyToAssoc (nhds ((0, H₀), 0))
        (nhds (0, (H₀, 0))) := by
      rw [← hnormalRyToAssocBase]
      exact hnormalRyToAssoc.tendsto
    -- Use the inverse association instead of `ht` to pull the known factor.
    let assocToRy : ℝ × (ℝ × ℝ) → OuterSquareRemainder × ℝ :=
      fun p ↦ ((p.1, p.2.1), p.2.2)
    have hassocToRy : ContinuousAt assocToRy (0, (H₀, 0)) := by
      dsimp [assocToRy]
      fun_prop
    have hassocToRyBase : assocToRy (0, (H₀, 0)) = ((0, H₀), 0) := by
      rfl
    have htBack : Tendsto assocToRy (nhds (0, (H₀, 0)))
        (nhds ((0, H₀), 0)) := by
      rw [← hassocToRyBase]
      exact hassocToRy.tendsto
    simpa [normalDerivativeAssoc, q₀, resetPrimary, oppositeDirection,
      assocToRy] using htBack.eventually hnormalFactorAt
  have hnormalDerivativeZero : ∀ᶠ p in nhds (0, (H₀, 0)),
      normalDerivativeAssoc p = 0 :=
    eventually_eq_zero_of_contDiffAt_of_fst_sq_mul_eq_zero
      hnormalDerivativeAssoc hnormalFactorAssoc
  have hnormalQFinal : ∀ᶠ ry in nhds ((0, H₀), 0),
      fderiv ℝ (fun p : (OuterSquareRemainder × ℝ) × ℝ ↦ q (p, 0))
        (ry, 0) (0, 1) = 0 := by
    have ht : Tendsto normalRyToAssoc (nhds ((0, H₀), 0))
        (nhds (0, (H₀, 0))) := by
      rw [← hnormalRyToAssocBase]
      exact hnormalRyToAssoc.tendsto
    simpa [normalDerivativeAssoc, q₀, resetPrimary, oppositeDirection,
      normalRyToAssoc] using ht.eventually hnormalDerivativeZero

  exact ⟨hcornerQFinal, hnormalQFinal, hfaceQFinal, hevenQFinal⟩

end

end ProofProject

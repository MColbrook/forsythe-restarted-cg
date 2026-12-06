module

public import ProofProject.RestartFourConstructedTangent

@[expose] public section


namespace ProofProject

noncomputable section

open Set Polynomial

def restartFourPScalar (z : ℝ) : ℝ :=
  ∏ i : Fin 4, (z - restartFourPRoot i)

def restartFourQScalar (q z : ℝ) : ℝ :=
  (z - q) * ∏ i : Fin 3, (z - restartFourQFixedRoot i)

def restartFourDeltaScalar (q z : ℝ) : ℝ :=
  ∏ i : Fin 6,
    (z - restartFourMinusRootBranch q (restartFourCoreIndex i))

def restartFourExternalScalar (q : ℝ) (g : Fin 2) : ℝ :=
  restartFourPlusRootBranch q (restartFourExternalIndex g)

def restartFourReducedBase
    (da ra dz rz a z : ℝ) : ℝ :=
  (da / ra * rz - dz) / (restartFourC * (z - a))

def restartFourReducedKernel
    (da ra dx rx dz rz a x z : ℝ) : ℝ :=
  (restartFourReducedBase da ra dz rz a z * rx -
      restartFourReducedBase da ra dx rx a x * rz) /
      (x - z) - rz * rx / restartFourC

theorem restartFourReducedKernel_scalar_identity
    {da ra dx rx dz rz a x z aa ax az ba bx bz : ℝ}
    (hra : ra ≠ 0)
    (hza : z ≠ a) (hxa : x ≠ a) (hxz : x ≠ z)
    (hba : ba = da - aa * ra)
    (hbx : bx = dx - ax * rx)
    (hbz : bz = dz - az * rz)
    (hquad :
      (az - aa) / (z - a) - (ax - aa) / (x - a) = z - x) :
    (((ba / ra * rz - bz) / (restartFourC * (z - a))) * rx -
        ((ba / ra * rx - bx) / (restartFourC * (x - a))) * rz) /
        (x - z) =
      (restartFourReducedBase da ra dz rz a z * rx -
          restartFourReducedBase da ra dx rx a x * rz) /
          (x - z) - rz * rx / restartFourC := by
  unfold restartFourReducedBase
  rw [hba, hbx, hbz]
  field_simp [restartFourC, hra, sub_ne_zero.mpr hza,
    sub_ne_zero.mpr hxa, sub_ne_zero.mpr hxz] at hquad ⊢
  linear_combination ra * rx * rz * hquad

def restartFourDirectNormal (q a : ℝ) (g : Fin 2) : ℝ :=
  let x := restartFourExternalScalar q g
  4 * restartFourPScalar x / (x - a) *
    (restartFourPScalar x / restartFourPScalar a -
      restartFourQScalar q x / restartFourQScalar q a)

def restartFourDirectVC (q : ℝ) (g : Fin 2) : ℝ :=
  let x := restartFourExternalScalar q g
  4 * (restartFourPScalar x ^ 2 + restartFourC)

def restartFourDirectNumeratorValue
    (q a : ℝ) (g : Fin 2) (z : ℝ) : ℝ :=
  let x := restartFourExternalScalar q g
  let da := restartFourDeltaScalar q a
  let dx := restartFourDeltaScalar q x
  let dz := restartFourDeltaScalar q z
  let pa := restartFourPScalar a
  let px := restartFourPScalar x
  let pz := restartFourPScalar z
  let qa := restartFourQScalar q a
  let qx := restartFourQScalar q x
  let qz := restartFourQScalar q z
  let kp := restartFourReducedKernel da pa dx px dz pz a x z
  let kq := restartFourReducedKernel da qa dx qx dz qz a x z
  (-4 * px * kp) * qz + pz * (4 * px * kq) -
    restartFourDirectVC q g -
    restartFourDirectNormal q a g * ((dz - da) / (z - a))

def restartFourDirectTangentVector
    (q a : ℝ) (g : Fin 2) : Fin 3 → ℝ :=
  let v0 := restartFourDirectNumeratorValue q a g 0 /
    restartFourDeltaScalar q 0
  let v1 := restartFourDirectNumeratorValue q a g 1 /
    restartFourDeltaScalar q 1
  ![restartFourDirectVC q g, v0, v1 - v0]

theorem restartFourPScalar_eq_eval (z : ℝ) :
    restartFourPScalar z = restartFourP.eval z := by
  simp [restartFourPScalar, restartFourP, eval_prod]

theorem restartFourQScalar_eq_eval (q z : ℝ) :
    restartFourQScalar q z = (restartFourQ q).eval z := by
  simp [restartFourQScalar, restartFourQ, eval_prod]

theorem restartFourDeltaScalar_eq_eval (q z : ℝ) :
    restartFourDeltaScalar q z =
      (restartFourDelta restartFourRootSkeleton q).eval z := by
  simp [restartFourDeltaScalar, restartFourDelta, restartFourCoreRoot,
    restartFourRootSkeleton, eval_prod]

theorem restartFourExternalScalar_eq_root (q : ℝ) (g : Fin 2) :
    restartFourExternalScalar q g =
      restartFourExternalRoot restartFourRootSkeleton q g := by
  rfl

theorem restartFourPScalar_ne_zero_on_alpha
    {a : ℝ} (ha : a ∈ restartFourAlphaInterval) :
    restartFourPScalar a ≠ 0 := by
  rw [restartFourPScalar_eq_eval]
  exact restartFourP_eval_ne_zero_on_alpha ha

theorem restartFourQScalar_ne_zero_on_parameter_alpha
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) :
    restartFourQScalar q a ≠ 0 := by
  rw [restartFourQScalar_eq_eval]
  exact restartFourQ_eval_ne_zero_on_parameter_alpha hq ha

theorem restartFourAlpha_ne_zero
    {a : ℝ} (ha : a ∈ restartFourAlphaInterval) : a ≠ 0 := by
  norm_num [restartFourAlphaInterval] at ha ⊢
  linarith

theorem restartFourAlpha_ne_one
    {a : ℝ} (ha : a ∈ restartFourAlphaInterval) : a ≠ 1 := by
  norm_num [restartFourAlphaInterval] at ha ⊢
  linarith

theorem restartFourExternalScalar_ne_alpha
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourExternalScalar q g ≠ a := by
  simpa [restartFourExternalScalar, restartFourExternalRoot,
    restartFourRootSkeleton, restartFourDataOf] using
    (restartFourDataOf_externalRoot_ne_alpha
      (alpha := fun _ ↦ 0) (amplitude := fun _ _ ↦ 0)
      (tangent := fun _ _ _ _ ↦ 0) (qStar := 0) (omegaStar := 0)
      hq ha g)

theorem restartFourExternalScalar_ne_zero
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourExternalScalar q g ≠ 0 := by
  have hroot := restartFourFplus_eval_plusRootBranch hq
    (restartFourExternalIndex g)
  intro hg
  unfold restartFourExternalScalar at hg
  rw [hg] at hroot
  norm_num [restartFourFplus, restartFourP, restartFourQ,
    restartFourC, restartFourPRoot, restartFourQFixedRoot, restartFourQInterval,
    eval_prod, Fin.prod_univ_succ] at hroot hq
  linarith

theorem restartFourExternalScalar_ne_one
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourExternalScalar q g ≠ 1 := by
  have hroot := restartFourFplus_eval_plusRootBranch hq
    (restartFourExternalIndex g)
  intro hg
  unfold restartFourExternalScalar at hg
  rw [hg] at hroot
  norm_num [restartFourFplus, restartFourP, restartFourQ,
    restartFourC, restartFourPRoot, restartFourQFixedRoot, restartFourQInterval,
    eval_prod, Fin.prod_univ_succ] at hroot hq
  linarith

theorem restartFourDeltaScalar_zero_ne
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDeltaScalar q 0 ≠ 0 := by
  intro hdelta
  have hfac := restartFourDataOf_Fminus_eq_H_mul_Delta
    (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0) 0 0 hq
  have hfac' : restartFourFminus q =
      restartFourH restartFourRootSkeleton q *
        restartFourDelta restartFourRootSkeleton q := by
    simpa [restartFourRootSkeleton] using hfac
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) hfac'
  simp only [eval_mul] at heval
  rw [← restartFourDeltaScalar_eq_eval, hdelta] at heval
  norm_num [restartFourFminus, restartFourP, restartFourQ,
    restartFourC, restartFourPRoot, restartFourQFixedRoot, restartFourQInterval,
    eval_prod, Fin.prod_univ_succ] at heval hq
  linarith

theorem restartFourDeltaScalar_one_ne
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourDeltaScalar q 1 ≠ 0 := by
  intro hdelta
  have hfac := restartFourDataOf_Fminus_eq_H_mul_Delta
    (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ _ ↦ 0) 0 0 hq
  have hfac' : restartFourFminus q =
      restartFourH restartFourRootSkeleton q *
        restartFourDelta restartFourRootSkeleton q := by
    simpa [restartFourRootSkeleton] using hfac
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval 1) hfac'
  simp only [eval_mul] at heval
  rw [← restartFourDeltaScalar_eq_eval, hdelta] at heval
  norm_num [restartFourFminus, restartFourP, restartFourQ,
    restartFourC, restartFourPRoot, restartFourQFixedRoot, restartFourQInterval,
    eval_prod, Fin.prod_univ_succ] at heval hq
  linarith

theorem restartFourPScalar_analyticAt_comp
    {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y ↦ restartFourPScalar (f y)) x := by
  unfold restartFourPScalar
  apply Finset.analyticAt_fun_prod
  intro i hi
  exact hf.sub analyticAt_const

theorem restartFourQScalar_analyticAt_comp
    {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y ↦ restartFourQScalar (f y) (g y)) x := by
  unfold restartFourQScalar
  apply (hg.sub hf).mul
  apply Finset.analyticAt_fun_prod
  intro i hi
  exact hg.sub analyticAt_const

theorem restartFourDeltaScalar_analyticAt_comp
    {q z : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hz : AnalyticAt ℝ z x)
    (hroot : ∀ i : Fin 6, AnalyticAt ℝ
      (fun y ↦ restartFourMinusRootBranch (q y) (restartFourCoreIndex i)) x) :
    AnalyticAt ℝ (fun y ↦ restartFourDeltaScalar (q y) (z y)) x := by
  unfold restartFourDeltaScalar
  apply Finset.analyticAt_fun_prod
  intro i hi
  exact hz.sub (hroot i)

theorem restartFourReducedBase_analyticAt_comp
    {da ra dz rz a z : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hda : AnalyticAt ℝ da x) (hra : AnalyticAt ℝ ra x)
    (hdz : AnalyticAt ℝ dz x) (hrz : AnalyticAt ℝ rz x)
    (ha : AnalyticAt ℝ a x) (hz : AnalyticAt ℝ z x)
    (hra0 : ra x ≠ 0) (hza : z x ≠ a x) :
    AnalyticAt ℝ
      (fun y ↦ restartFourReducedBase
        (da y) (ra y) (dz y) (rz y) (a y) (z y)) x := by
  unfold restartFourReducedBase
  exact (((hda.div hra hra0).mul hrz).sub hdz).div
    (analyticAt_const.mul (hz.sub ha))
    (mul_ne_zero (by norm_num [restartFourC]) (sub_ne_zero.mpr hza))

theorem restartFourReducedKernel_analyticAt_comp
    {da ra dx rx dz rz a xfun z : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hda : AnalyticAt ℝ da p) (hra : AnalyticAt ℝ ra p)
    (hdx : AnalyticAt ℝ dx p) (hrx : AnalyticAt ℝ rx p)
    (hdz : AnalyticAt ℝ dz p) (hrz : AnalyticAt ℝ rz p)
    (ha : AnalyticAt ℝ a p) (hx : AnalyticAt ℝ xfun p)
    (hz : AnalyticAt ℝ z p)
    (hra0 : ra p ≠ 0) (hza : z p ≠ a p)
    (hxa : xfun p ≠ a p) (hxz : xfun p ≠ z p) :
    AnalyticAt ℝ
      (fun y ↦ restartFourReducedKernel
        (da y) (ra y) (dx y) (rx y) (dz y) (rz y)
        (a y) (xfun y) (z y)) p := by
  have hbz := restartFourReducedBase_analyticAt_comp
    hda hra hdz hrz ha hz hra0 hza
  have hbx := restartFourReducedBase_analyticAt_comp
    hda hra hdx hrx ha hx hra0 hxa
  unfold restartFourReducedKernel
  exact ((hbz.mul hrx).sub (hbx.mul hrz)).div (hx.sub hz)
      (sub_ne_zero.mpr hxz) |>.sub
    ((hrz.mul hrx).div analyticAt_const (by norm_num [restartFourC]))

theorem restartFourDirectNumeratorValue_analyticAt_const
    {q a z : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2)
    (hza : z ≠ a) (hxz : restartFourExternalScalar q g ≠ z) :
    AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦
        restartFourDirectNumeratorValue qa.1 qa.2 g z) (q, a) := by
  let xfun : ℝ × ℝ → ℝ :=
    fun qa ↦ restartFourExternalScalar qa.1 g
  let da : ℝ × ℝ → ℝ :=
    fun qa ↦ restartFourDeltaScalar qa.1 qa.2
  let dx : ℝ × ℝ → ℝ :=
    fun qa ↦ restartFourDeltaScalar qa.1 (xfun qa)
  let dz : ℝ × ℝ → ℝ :=
    fun qa ↦ restartFourDeltaScalar qa.1 z
  let pa : ℝ × ℝ → ℝ := fun qa ↦ restartFourPScalar qa.2
  let px : ℝ × ℝ → ℝ := fun qa ↦ restartFourPScalar (xfun qa)
  let pz : ℝ × ℝ → ℝ := fun _ ↦ restartFourPScalar z
  let qaValue : ℝ × ℝ → ℝ := fun qa ↦ restartFourQScalar qa.1 qa.2
  let qx : ℝ × ℝ → ℝ := fun qa ↦ restartFourQScalar qa.1 (xfun qa)
  let qz : ℝ × ℝ → ℝ := fun qa ↦ restartFourQScalar qa.1 z
  have hfst : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.1) (q, a) :=
    analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun qa : ℝ × ℝ ↦ qa.2) (q, a) :=
    analyticAt_snd
  have hminus (i : Fin 8) : AnalyticAt ℝ
      (fun qa : ℝ × ℝ ↦ restartFourMinusRootBranch qa.1 i) (q, a) :=
    (restartFourMinusRootBranch_analyticOnNhd i q hq).comp hfst
  have hx : AnalyticAt ℝ xfun (q, a) := by
    exact (restartFourPlusRootBranch_analyticOnNhd
      (restartFourExternalIndex g) q hq).comp hfst
  have hda : AnalyticAt ℝ da (q, a) := by
    exact restartFourDeltaScalar_analyticAt_comp hsnd
      (fun i ↦ hminus (restartFourCoreIndex i))
  have hdx : AnalyticAt ℝ dx (q, a) := by
    exact restartFourDeltaScalar_analyticAt_comp hx
      (fun i ↦ hminus (restartFourCoreIndex i))
  have hdz : AnalyticAt ℝ dz (q, a) := by
    exact restartFourDeltaScalar_analyticAt_comp analyticAt_const
      (fun i ↦ hminus (restartFourCoreIndex i))
  have hpa : AnalyticAt ℝ pa (q, a) :=
    restartFourPScalar_analyticAt_comp hsnd
  have hpx : AnalyticAt ℝ px (q, a) :=
    restartFourPScalar_analyticAt_comp hx
  have hpz : AnalyticAt ℝ pz (q, a) := analyticAt_const
  have hqaValue : AnalyticAt ℝ qaValue (q, a) :=
    restartFourQScalar_analyticAt_comp hfst hsnd
  have hqx : AnalyticAt ℝ qx (q, a) :=
    restartFourQScalar_analyticAt_comp hfst hx
  have hqz : AnalyticAt ℝ qz (q, a) :=
    restartFourQScalar_analyticAt_comp hfst analyticAt_const
  have hkP : AnalyticAt ℝ
      (fun y ↦ restartFourReducedKernel
        (da y) (pa y) (dx y) (px y) (dz y) (pz y)
        y.2 (xfun y) z) (q, a) := by
    exact restartFourReducedKernel_analyticAt_comp
      hda hpa hdx hpx hdz hpz hsnd hx analyticAt_const
      (restartFourPScalar_ne_zero_on_alpha ha) hza
      (restartFourExternalScalar_ne_alpha hq ha g) hxz
  have hkQ : AnalyticAt ℝ
      (fun y ↦ restartFourReducedKernel
        (da y) (qaValue y) (dx y) (qx y) (dz y) (qz y)
        y.2 (xfun y) z) (q, a) := by
    exact restartFourReducedKernel_analyticAt_comp
      hda hqaValue hdx hqx hdz hqz hsnd hx analyticAt_const
      (restartFourQScalar_ne_zero_on_parameter_alpha hq ha) hza
      (restartFourExternalScalar_ne_alpha hq ha g) hxz
  have hvc : AnalyticAt ℝ
      (fun y ↦ 4 * (px y ^ 2 + restartFourC)) (q, a) := by
    fun_prop
  have hnormal : AnalyticAt ℝ
      (fun y ↦ 4 * px y / (xfun y - y.2) *
        (px y / pa y - qx y / qaValue y)) (q, a) := by
    exact (((analyticAt_const.mul hpx).div (hx.sub hsnd)
      (sub_ne_zero.mpr (restartFourExternalScalar_ne_alpha hq ha g))).mul
      ((hpx.div hpa (restartFourPScalar_ne_zero_on_alpha ha)).sub
        (hqx.div hqaValue
          (restartFourQScalar_ne_zero_on_parameter_alpha hq ha))))
  have hL : AnalyticAt ℝ
      (fun y ↦ (dz y - da y) / (z - y.2)) (q, a) := by
    exact (hdz.sub hda).div (analyticAt_const.sub hsnd)
      (sub_ne_zero.mpr hza)
  have hresult : AnalyticAt ℝ
      (fun y ↦
        ((-4 * px y * restartFourReducedKernel
            (da y) (pa y) (dx y) (px y) (dz y) (pz y)
            y.2 (xfun y) z) * qz y +
          pz y * (4 * px y * restartFourReducedKernel
            (da y) (qaValue y) (dx y) (qx y) (dz y) (qz y)
            y.2 (xfun y) z) -
          4 * (px y ^ 2 + restartFourC)) -
        ((4 * px y / (xfun y - y.2) *
          (px y / pa y - qx y / qaValue y)) *
          ((dz y - da y) / (z - y.2)))) (q, a) := by
    have hnegFour : AnalyticAt ℝ
        (fun _ : ℝ × ℝ ↦ (-4 : ℝ)) (q, a) := analyticAt_const
    have hfour : AnalyticAt ℝ
        (fun _ : ℝ × ℝ ↦ (4 : ℝ)) (q, a) := analyticAt_const
    have hpg := ((hnegFour.mul hpx).mul hkP).mul hqz
    have hqg := hpz.mul ((hfour.mul hpx).mul hkQ)
    exact ((hpg.add hqg).sub hvc).sub (hnormal.mul hL)
  simpa [restartFourDirectNumeratorValue, restartFourDirectVC,
    restartFourDirectNormal, xfun, da, dx, dz, pa, px, pz, qaValue, qx, qz]
    using hresult

theorem restartFourDirectTangentVector_analyticOnNhd :
    AnalyticOnNhd ℝ
      (fun qa : ℝ × ℝ ↦ restartFourDirectTangentVector qa.1 qa.2)
      (restartFourQInterval ×ˢ restartFourAlphaInterval) := by
  intro qa hqa
  have hminus (i : Fin 8) :
      AnalyticAt ℝ (fun q ↦ restartFourMinusRootBranch q i) qa.1 :=
    restartFourMinusRootBranch_analyticOnNhd i qa.1 hqa.1
  have hplus (i : Fin 8) :
      AnalyticAt ℝ (fun q ↦ restartFourPlusRootBranch q i) qa.1 :=
    restartFourPlusRootBranch_analyticOnNhd i qa.1 hqa.1
  have hfst : AnalyticAt ℝ (fun x : ℝ × ℝ ↦ x.1) qa := analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun x : ℝ × ℝ ↦ x.2) qa := analyticAt_snd
  have hminusPair (i : Fin 8) : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourMinusRootBranch x.1 i) qa :=
    (hminus i).comp hfst
  have hplusPair (i : Fin 8) : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourPlusRootBranch x.1 i) qa :=
    (hplus i).comp hfst
  have hx (g : Fin 2) : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourExternalScalar x.1 g) qa :=
    hplusPair (restartFourExternalIndex g)
  have hDeltaZero : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourDeltaScalar x.1 0) qa :=
    restartFourDeltaScalar_analyticAt_comp analyticAt_const
      (fun i ↦ hminusPair (restartFourCoreIndex i))
  have hDeltaOne : AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourDeltaScalar x.1 1) qa :=
    restartFourDeltaScalar_analyticAt_comp analyticAt_const
      (fun i ↦ hminusPair (restartFourCoreIndex i))
  apply AnalyticAt.pi
  intro g
  apply AnalyticAt.pi
  intro j
  fin_cases j
  · change AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦ restartFourDirectVC x.1 g) qa
    have hpx := restartFourPScalar_analyticAt_comp (hx g)
    unfold restartFourDirectVC
    exact analyticAt_const.mul ((hpx.pow 2).add analyticAt_const)
  · change AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦
        restartFourDirectNumeratorValue x.1 x.2 g 0 /
          restartFourDeltaScalar x.1 0) qa
    have hN := restartFourDirectNumeratorValue_analyticAt_const
      hqa.1 hqa.2 g (restartFourAlpha_ne_zero hqa.2).symm
      (restartFourExternalScalar_ne_zero hqa.1 g)
    exact hN.div hDeltaZero (restartFourDeltaScalar_zero_ne hqa.1)
  · change AnalyticAt ℝ
      (fun x : ℝ × ℝ ↦
        restartFourDirectNumeratorValue x.1 x.2 g 1 /
            restartFourDeltaScalar x.1 1 -
          restartFourDirectNumeratorValue x.1 x.2 g 0 /
            restartFourDeltaScalar x.1 0) qa
    have hN1 := restartFourDirectNumeratorValue_analyticAt_const
      hqa.1 hqa.2 g (restartFourAlpha_ne_one hqa.2).symm
      (restartFourExternalScalar_ne_one hqa.1 g)
    have hN0 := restartFourDirectNumeratorValue_analyticAt_const
      hqa.1 hqa.2 g (restartFourAlpha_ne_zero hqa.2).symm
      (restartFourExternalScalar_ne_zero hqa.1 g)
    exact (hN1.div hDeltaOne
      (restartFourDeltaScalar_one_ne hqa.1)).sub
      (hN0.div hDeltaZero (restartFourDeltaScalar_zero_ne hqa.1))

theorem restartFourReducedKernelP_eq_eval
    {q a z : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2)
    (hza : z ≠ a) (hxz : restartFourExternalScalar q g ≠ z) :
    restartFourReducedKernel
        (restartFourDeltaScalar q a) (restartFourPScalar a)
        (restartFourDeltaScalar q (restartFourExternalScalar q g))
          (restartFourPScalar (restartFourExternalScalar q g))
        (restartFourDeltaScalar q z) (restartFourPScalar z)
        a (restartFourExternalScalar q g) z =
      (restartFourKP restartFourRootSkeleton q a g).eval z := by
  let d := restartFourRootSkeleton
  let x := restartFourExternalRoot d q g
  have hPa : restartFourP.eval a ≠ 0 :=
    restartFourP_eval_ne_zero_on_alpha ha
  have hxa : x ≠ a := by
    exact restartFourDataOf_externalRoot_ne_alpha
      (alpha := fun _ ↦ 0) (amplitude := fun _ _ ↦ 0)
      (tangent := fun _ _ _ _ ↦ 0) (qStar := 0) (omegaStar := 0)
      hq ha g
  have hxz' : x ≠ z := by
    simpa [x, d, restartFourExternalScalar, restartFourRootSkeleton,
      restartFourExternalRoot] using hxz
  have hB (y : ℝ) :
      (restartFourBP d q).eval y =
        (restartFourDelta d q).eval y -
          (restartFourAP d q).eval y * restartFourP.eval y := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.eval y)
      (restartFourDelta_eq_AP_mul_P_add_BP d q)
    simp only [eval_add, eval_mul] at h
    linear_combination -h
  have hquad := monicQuadratic_secondDividedDifference
    (restartFourAP_isMonicOfDegree d q) hza hxa
  have hscalar := restartFourReducedKernel_scalar_identity
    (da := (restartFourDelta d q).eval a)
    (ra := restartFourP.eval a)
    (dx := (restartFourDelta d q).eval x)
    (rx := restartFourP.eval x)
    (dz := (restartFourDelta d q).eval z)
    (rz := restartFourP.eval z)
    (a := a) (x := x) (z := z)
    (aa := (restartFourAP d q).eval a)
    (ax := (restartFourAP d q).eval x)
    (az := (restartFourAP d q).eval z)
    (ba := (restartFourBP d q).eval a)
    (bx := (restartFourBP d q).eval x)
    (bz := (restartFourBP d q).eval z)
    hPa hza hxa hxz' (hB a) (hB x) (hB z) hquad
  rw [restartFourPScalar_eq_eval, restartFourPScalar_eq_eval,
    restartFourPScalar_eq_eval, restartFourDeltaScalar_eq_eval,
    restartFourDeltaScalar_eq_eval, restartFourDeltaScalar_eq_eval]
  change restartFourReducedKernel
      ((restartFourDelta d q).eval a) (restartFourP.eval a)
      ((restartFourDelta d q).eval x) (restartFourP.eval x)
      ((restartFourDelta d q).eval z) (restartFourP.eval z) a x z =
    (restartFourKP d q a g).eval z
  rw [restartFourKP_eval_eq d q a g hxz'.symm]
  rw [restartFourUP_eval_eq hPa hza, restartFourUP_eval_eq hPa hxa]
  exact hscalar.symm

theorem restartFourReducedKernelQ_eq_eval
    {q a z : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2)
    (hza : z ≠ a) (hxz : restartFourExternalScalar q g ≠ z) :
    restartFourReducedKernel
        (restartFourDeltaScalar q a) (restartFourQScalar q a)
        (restartFourDeltaScalar q (restartFourExternalScalar q g))
          (restartFourQScalar q (restartFourExternalScalar q g))
        (restartFourDeltaScalar q z) (restartFourQScalar q z)
        a (restartFourExternalScalar q g) z =
      (restartFourKQ restartFourRootSkeleton q a g).eval z := by
  let d := restartFourRootSkeleton
  let x := restartFourExternalRoot d q g
  have hQa : (restartFourQ q).eval a ≠ 0 :=
    restartFourQ_eval_ne_zero_on_parameter_alpha hq ha
  have hxa : x ≠ a := by
    exact restartFourDataOf_externalRoot_ne_alpha
      (alpha := fun _ ↦ 0) (amplitude := fun _ _ ↦ 0)
      (tangent := fun _ _ _ _ ↦ 0) (qStar := 0) (omegaStar := 0)
      hq ha g
  have hxz' : x ≠ z := by
    simpa [x, d, restartFourExternalScalar, restartFourRootSkeleton,
      restartFourExternalRoot] using hxz
  have hB (y : ℝ) :
      (restartFourBQ d q).eval y =
        (restartFourDelta d q).eval y -
          (restartFourAQ d q).eval y * (restartFourQ q).eval y := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.eval y)
      (restartFourDelta_eq_AQ_mul_Q_add_BQ d q)
    simp only [eval_add, eval_mul] at h
    linear_combination -h
  have hquad := monicQuadratic_secondDividedDifference
    (restartFourAQ_isMonicOfDegree d q) hza hxa
  have hscalar := restartFourReducedKernel_scalar_identity
    (da := (restartFourDelta d q).eval a)
    (ra := (restartFourQ q).eval a)
    (dx := (restartFourDelta d q).eval x)
    (rx := (restartFourQ q).eval x)
    (dz := (restartFourDelta d q).eval z)
    (rz := (restartFourQ q).eval z)
    (a := a) (x := x) (z := z)
    (aa := (restartFourAQ d q).eval a)
    (ax := (restartFourAQ d q).eval x)
    (az := (restartFourAQ d q).eval z)
    (ba := (restartFourBQ d q).eval a)
    (bx := (restartFourBQ d q).eval x)
    (bz := (restartFourBQ d q).eval z)
    hQa hza hxa hxz' (hB a) (hB x) (hB z) hquad
  rw [restartFourQScalar_eq_eval, restartFourQScalar_eq_eval,
    restartFourQScalar_eq_eval, restartFourDeltaScalar_eq_eval,
    restartFourDeltaScalar_eq_eval, restartFourDeltaScalar_eq_eval]
  change restartFourReducedKernel
      ((restartFourDelta d q).eval a) ((restartFourQ q).eval a)
      ((restartFourDelta d q).eval x) ((restartFourQ q).eval x)
      ((restartFourDelta d q).eval z) ((restartFourQ q).eval z) a x z =
    (restartFourKQ d q a g).eval z
  rw [restartFourKQ_eval_eq d q a g hxz'.symm]
  rw [restartFourUQ_eval_eq hQa hza, restartFourUQ_eval_eq hQa hxa]
  exact hscalar.symm

theorem restartFourDirectNormal_eq
    (q a : ℝ) (g : Fin 2) :
    restartFourDirectNormal q a g =
      restartFourNormalCoeff restartFourRootSkeleton q a g := by
  simp only [restartFourDirectNormal, restartFourNormalCoeff,
    restartFourExternalScalar_eq_root, restartFourPScalar_eq_eval,
    restartFourQScalar_eq_eval]

theorem restartFourDirectVC_eq
    (q : ℝ) (g : Fin 2) :
    restartFourDirectVC q g =
      restartFourVC restartFourRootSkeleton q g := by
  simp only [restartFourDirectVC, restartFourVC,
    restartFourExternalScalar_eq_root, restartFourPScalar_eq_eval]

theorem restartFourDirectLValue_eq_eval
    {q a z : ℝ} (hza : z ≠ a) :
    (restartFourDeltaScalar q z - restartFourDeltaScalar q a) / (z - a) =
      (restartFourLPolynomial restartFourRootSkeleton q a).eval z := by
  rw [restartFourDeltaScalar_eq_eval, restartFourDeltaScalar_eq_eval]
  exact (restartFourLPolynomial_eval_eq
    restartFourRootSkeleton q a hza).symm

theorem restartFourDirectNumeratorValue_eq_eval
    {q a z : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2)
    (hza : z ≠ a) (hxz : restartFourExternalScalar q g ≠ z) :
    restartFourDirectNumeratorValue q a g z =
      (restartFourTangentNumerator restartFourRootSkeleton q a g).eval z := by
  unfold restartFourDirectNumeratorValue
  dsimp only
  rw [restartFourReducedKernelP_eq_eval hq ha g hza hxz,
    restartFourReducedKernelQ_eq_eval hq ha g hza hxz,
    restartFourDirectVC_eq, restartFourDirectNormal_eq,
    restartFourDirectLValue_eq_eval hza]
  simp only [restartFourPScalar_eq_eval, restartFourQScalar_eq_eval,
    restartFourExternalScalar_eq_root]
  simp only [restartFourTangentNumerator, restartFourPG, restartFourQG,
    eval_add, eval_sub, eval_mul, eval_C]

theorem restartFourDirectNumeratorQuotient_eq_VH_eval
    {q a z : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2)
    (hza : z ≠ a) (hxz : restartFourExternalScalar q g ≠ z)
    (hdelta : restartFourDeltaScalar q z ≠ 0) :
    restartFourDirectNumeratorValue q a g z /
        restartFourDeltaScalar q z =
      (restartFourVH restartFourRootSkeleton q a g).eval z := by
  have hPa := restartFourP_eval_ne_zero_on_alpha ha
  have hQa := restartFourQ_eval_ne_zero_on_parameter_alpha hq ha
  have hfac := restartFourTangentNumerator_eq_Delta_mul_VH
    (alpha := fun _ ↦ 0) (amplitude := fun _ _ ↦ 0)
    (tangent := fun _ _ _ _ ↦ 0) (qStar := 0) (omegaStar := 0)
    hq ha hPa hQa g
  change restartFourTangentNumerator restartFourRootSkeleton q a g =
      restartFourDelta restartFourRootSkeleton q *
        restartFourVH restartFourRootSkeleton q a g at hfac
  have heval := congrArg (fun p : Polynomial ℝ ↦ p.eval z) hfac
  simp only [eval_mul] at heval
  have hdelta' :
      (restartFourDelta restartFourRootSkeleton q).eval z ≠ 0 := by
    simpa only [restartFourDeltaScalar_eq_eval] using hdelta
  rw [restartFourDirectNumeratorValue_eq_eval hq ha g hza hxz,
    restartFourDeltaScalar_eq_eval, heval]
  field_simp [hdelta']

theorem restartFourDirectTangentVector_eq_constructed
    {q a : ℝ} (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourDirectTangentVector q a g =
      restartFourConstructedTangent restartFourRootSkeleton q a g := by
  funext j
  fin_cases j
  · change restartFourDirectVC q g = restartFourVC restartFourRootSkeleton q g
    exact restartFourDirectVC_eq q g
  · have hzero := restartFourDirectNumeratorQuotient_eq_VH_eval
      hq ha g (restartFourAlpha_ne_zero ha).symm
      (restartFourExternalScalar_ne_zero hq g)
      (restartFourDeltaScalar_zero_ne hq)
    have hzeroEval :
        (restartFourVH restartFourRootSkeleton q a g).eval 0 =
          (restartFourVH restartFourRootSkeleton q a g).coeff 0 := by
      rw [restartFourVH_eq_affine]
      simp
    change restartFourDirectNumeratorValue q a g 0 /
        restartFourDeltaScalar q 0 =
      (restartFourVH restartFourRootSkeleton q a g).coeff 0
    exact hzero.trans hzeroEval
  · have hone := restartFourDirectNumeratorQuotient_eq_VH_eval
      hq ha g (restartFourAlpha_ne_one ha).symm
      (restartFourExternalScalar_ne_one hq g)
      (restartFourDeltaScalar_one_ne hq)
    have hzero := restartFourDirectNumeratorQuotient_eq_VH_eval
      hq ha g (restartFourAlpha_ne_zero ha).symm
      (restartFourExternalScalar_ne_zero hq g)
      (restartFourDeltaScalar_zero_ne hq)
    have honeEval :
        (restartFourVH restartFourRootSkeleton q a g).eval 1 =
          (restartFourVH restartFourRootSkeleton q a g).coeff 0 +
            (restartFourVH restartFourRootSkeleton q a g).coeff 1 := by
      rw [restartFourVH_eq_affine]
      simp
    have hzeroEval :
        (restartFourVH restartFourRootSkeleton q a g).eval 0 =
          (restartFourVH restartFourRootSkeleton q a g).coeff 0 := by
      rw [restartFourVH_eq_affine]
      simp
    change restartFourDirectNumeratorValue q a g 1 /
          restartFourDeltaScalar q 1 -
        restartFourDirectNumeratorValue q a g 0 /
          restartFourDeltaScalar q 0 =
      (restartFourVH restartFourRootSkeleton q a g).coeff 1
    rw [hone, hzero, honeEval, hzeroEval]
    ring

theorem restartFourDirectTangentVector_eq_constructed_data
    (alpha : ℝ → ℝ) (amplitude : ℝ → Fin 2 → ℝ)
    (qStar omegaStar : ℝ) {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    restartFourDirectTangentVector q a g =
      restartFourConstructedTangent
        (restartFourDataOf alpha amplitude restartFourDirectTangentVector
          qStar omegaStar) q a g := by
  change restartFourDirectTangentVector q a g =
    restartFourConstructedTangent restartFourRootSkeleton q a g
  exact restartFourDirectTangentVector_eq_constructed hq ha g

theorem restartFourDataOf_directTangentConstruction
    (alpha : ℝ → ℝ) (amplitude : ℝ → Fin 2 → ℝ)
    (qStar omegaStar : ℝ) {q a : ℝ}
    (hq : q ∈ restartFourQInterval)
    (ha : a ∈ restartFourAlphaInterval) (g : Fin 2) :
    IsRestartFourTangentConstruction
      (restartFourDataOf alpha amplitude restartFourDirectTangentVector
        qStar omegaStar) q a g := by
  exact restartFourDataOf_isTangentConstruction hq ha
    (restartFourP_eval_ne_zero_on_alpha ha)
    (restartFourQ_eval_ne_zero_on_parameter_alpha hq ha) g
    (restartFourDirectTangentVector_eq_constructed_data
      alpha amplitude qStar omegaStar hq ha g)

end

end ProofProject

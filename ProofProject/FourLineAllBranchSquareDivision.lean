module

public import ProofProject.FourLineZeroJetSquareDivision

@[expose] public section


/-!
# Ordinary square division from zero jets on all four tied lines

This file composes the normal-crossing square division with the final
four-line promotion.  In coordinates `(((p,c),d),b)`, put
`a = b-c-d`.  Zero full first jets on the two axes in `a=0` first give a
square decomposition in `(a,c*d)`.  Pulling that decomposition back to the
`b` chart and using the two axes in `b=0` gives ordinary square membership
for the complete-intersection pair `(a*b,c*d)`.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Replace the last `a` coordinate by `b=a+c+d`. -/
def fourLineAToB (x : ((P × ℝ) × ℝ) × ℝ) :
    ((P × ℝ) × ℝ) × ℝ :=
  (x.1, x.2 + x.1.1.2 + x.1.2)

/-- Replace the last `b` coordinate by `a=b-c-d`. -/
def fourLineBToA (x : ((P × ℝ) × ℝ) × ℝ) :
    ((P × ℝ) × ℝ) × ℝ :=
  (x.1, x.2 - x.1.1.2 - x.1.2)

@[simp]
theorem fourLineAToB_zero :
    fourLineAToB ((((0 : P), 0), 0), 0) =
      ((((0 : P), 0), 0), 0) := by
  simp [fourLineAToB]

@[simp]
theorem fourLineBToA_zero :
    fourLineBToA ((((0 : P), 0), 0), 0) =
      ((((0 : P), 0), 0), 0) := by
  simp [fourLineBToA]

@[simp]
theorem fourLineAToB_fourLineBToA
    (x : ((P × ℝ) × ℝ) × ℝ) :
    fourLineAToB (fourLineBToA x) = x := by
  ext <;> simp [fourLineAToB, fourLineBToA] <;> ring

@[simp]
theorem fourLineBToA_fourLineAToB
    (x : ((P × ℝ) × ℝ) × ℝ) :
    fourLineBToA (fourLineAToB x) = x := by
  ext <;> simp [fourLineAToB, fourLineBToA] <;> ring

theorem contDiff_fourLineAToB (n : WithTop ℕ∞) :
    ContDiff ℝ n (fourLineAToB (P := P)) := by
  unfold fourLineAToB
  fun_prop

theorem contDiff_fourLineBToA (n : WithTop ℕ∞) :
    ContDiff ℝ n (fourLineBToA (P := P)) := by
  unfold fourLineBToA
  fun_prop

/-- Zero full first jets on all four reduced fixed lines imply the ordinary
square decomposition for `((b-c-d)*b,c*d)`.

The `A`-lines are parameterized by `b=c+d`; the `B`-lines have `b=0`.
Nine derivatives are retained only to feed the two finite-order Hadamard
divisions; the output coefficients are merely continuous, exactly as needed
by the fixed-forward barrier. -/
theorem exists_contDiffAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
    {f : ((P × ℝ) × ℝ) × ℝ → ℝ} {p₀ : P}
    (hf : ContDiffAt ℝ 9 f (((p₀, 0), 0), 0))
    (hvalueAD : ∀ᶠ pd in nhds (p₀, 0),
      f (((pd.1, 0), pd.2), pd.2) = 0)
    (hlinearAD : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ f (((pd.1, 0), pd.2), pd.2) = 0)
    (hvalueAC : ∀ᶠ pc in nhds (p₀, 0),
      f (((pc.1, pc.2), 0), pc.2) = 0)
    (hlinearAC : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ f (((pc.1, pc.2), 0), pc.2) = 0)
    (hvalueBD : ∀ᶠ pd in nhds (p₀, 0),
      f (((pd.1, 0), pd.2), 0) = 0)
    (hlinearBD : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ f (((pd.1, 0), pd.2), 0) = 0)
    (hvalueBC : ∀ᶠ pc in nhds (p₀, 0),
      f (((pc.1, pc.2), 0), 0) = 0)
    (hlinearBC : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ f (((pc.1, pc.2), 0), 0) = 0) :
    ∃ quad cross opposite : ((P × ℝ) × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ 0 quad (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ 0 cross (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ 0 opposite (((p₀, 0), 0), 0) ∧
      ∀ᶠ x in nhds (((p₀, 0), 0), 0),
        f x =
          ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad x +
          ((x.2 - x.1.1.2 - x.1.2) * x.2) *
              (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let X := ((P × ℝ) × ℝ) × ℝ
  let base : X := (((p₀, 0), 0), 0)
  let toB : X → X := fourLineAToB
  let toA : X → X := fourLineBToA
  let g : X → ℝ := f ∘ toB
  have htoB : ContDiff ℝ 9 toB := by
    simpa only [toB] using contDiff_fourLineAToB (P := P) 9
  have htoA : ContDiff ℝ 5 toA := by
    simpa only [toA] using contDiff_fourLineBToA (P := P) 5
  have htoBbase : toB base = base := by
    norm_num [toB, base, fourLineAToB]
  have htoAbase : toA base = base := by
    norm_num [toA, base, fourLineBToA]
  have hg : ContDiffAt ℝ 9 g base := by
    have hout : ContDiffAt ℝ 9 f (toB base) := by
      rw [htoBbase]
      simpa only [base] using hf
    exact hout.comp base htoB.contDiffAt
  have hfdiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ f x :=
    (hf.eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt (by norm_num)
  let insertAD : P × ℝ → X := fun pd ↦
    (((pd.1, 0), pd.2), pd.2)
  let insertAC : P × ℝ → X := fun pc ↦
    (((pc.1, pc.2), 0), pc.2)
  let insertADa : P × ℝ → X := fun pd ↦
    (((pd.1, 0), pd.2), 0)
  let insertACa : P × ℝ → X := fun pc ↦
    (((pc.1, pc.2), 0), 0)
  have hADt : Tendsto insertAD (nhds (p₀, 0)) (nhds base) := by
    have h : ContinuousAt insertAD (p₀, 0) := by
      dsimp only [insertAD]
      fun_prop
    simpa only [insertAD, base] using h.tendsto
  have hACt : Tendsto insertAC (nhds (p₀, 0)) (nhds base) := by
    have h : ContinuousAt insertAC (p₀, 0) := by
      dsimp only [insertAC]
      fun_prop
    simpa only [insertAC, base] using h.tendsto
  have hdiffAD := hADt.eventually hfdiff
  have hdiffAC := hACt.eventually hfdiff
  have hgFullAD : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ g (insertADa pd) = 0 := by
    filter_upwards [hdiffAD, hlinearAD] with pd hdiff hzero
    have hmap : toB (insertADa pd) = insertAD pd := by
      dsimp only [toB, insertADa, insertAD, fourLineAToB]
      congr 1
      ring
    change fderiv ℝ (f ∘ toB) (insertADa pd) = 0
    have hinner : DifferentiableAt ℝ toB (insertADa pd) :=
      (htoB.differentiable (by norm_num)).differentiableAt
    rw [fderiv_comp (insertADa pd) (by simpa only [hmap] using hdiff) hinner]
    rw [show fderiv ℝ f (toB (insertADa pd)) = 0 by
      simpa only [hmap] using hzero]
    simp
  have hgFullAC : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ g (insertACa pc) = 0 := by
    filter_upwards [hdiffAC, hlinearAC] with pc hdiff hzero
    have hmap : toB (insertACa pc) = insertAC pc := by
      dsimp only [toB, insertACa, insertAC, fourLineAToB]
      congr 1
      ring
    change fderiv ℝ (f ∘ toB) (insertACa pc) = 0
    have hinner : DifferentiableAt ℝ toB (insertACa pc) :=
      (htoB.differentiable (by norm_num)).differentiableAt
    rw [fderiv_comp (insertACa pc) (by simpa only [hmap] using hdiff) hinner]
    rw [show fderiv ℝ f (toB (insertACa pc)) = 0 by
      simpa only [hmap] using hzero]
    simp
  have hgDiffAD : ∀ᶠ pd in nhds (p₀, 0),
      DifferentiableAt ℝ g (insertADa pd) := by
    filter_upwards [hdiffAD] with pd hdiff
    have hmap : toB (insertADa pd) = insertAD pd := by
      dsimp only [toB, insertADa, insertAD, fourLineAToB]
      congr 1
      ring
    have hout : DifferentiableAt ℝ f (toB (insertADa pd)) := by
      simpa only [hmap] using hdiff
    exact hout.comp (insertADa pd)
      (htoB.differentiable (by norm_num)).differentiableAt
  have hgDiffAC : ∀ᶠ pc in nhds (p₀, 0),
      DifferentiableAt ℝ g (insertACa pc) := by
    filter_upwards [hdiffAC] with pc hdiff
    have hmap : toB (insertACa pc) = insertAC pc := by
      dsimp only [toB, insertACa, insertAC, fourLineAToB]
      congr 1
      ring
    have hout : DifferentiableAt ℝ f (toB (insertACa pc)) := by
      simpa only [hmap] using hdiff
    exact hout.comp (insertACa pc)
      (htoB.differentiable (by norm_num)).differentiableAt
  have hgvalueAD : ∀ᶠ pd in nhds (p₀, 0),
      g (insertADa pd) = 0 := by
    filter_upwards [hvalueAD] with pd hzero
    have hmap : toB (insertADa pd) = insertAD pd := by
      dsimp only [toB, insertADa, insertAD, fourLineAToB]
      congr 1
      ring
    change f (toB (insertADa pd)) = 0
    rw [hmap]
    exact hzero
  have hgvalueAC : ∀ᶠ pc in nhds (p₀, 0),
      g (insertACa pc) = 0 := by
    filter_upwards [hvalueAC] with pc hzero
    have hmap : toB (insertACa pc) = insertAC pc := by
      dsimp only [toB, insertACa, insertAC, fourLineAToB]
      congr 1
      ring
    change f (toB (insertACa pc)) = 0
    rw [hmap]
    exact hzero
  let face : (P × ℝ) × ℝ → ℝ := fun q ↦ g (q, 0)
  have hfaceLinearAD : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ face ((pd.1, 0), pd.2) ((0, 1), 0) = 0 := by
    filter_upwards [hgFullAD, hgDiffAD] with pd hzero hgdiff
    change (fderiv ℝ (g ∘ fun q : (P × ℝ) × ℝ ↦
      (q, (0 : ℝ))) ((pd.1, 0), pd.2)) ((0, 1), 0) = 0
    rw [fderiv_comp ((pd.1, 0), pd.2) hgdiff (by fun_prop)]
    rw [hzero]
    simp
  have hfaceLinearAC : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ face ((pc.1, pc.2), 0) (0, 1) = 0 := by
    filter_upwards [hgFullAC, hgDiffAC] with pc hzero hgdiff
    change (fderiv ℝ (g ∘ fun q : (P × ℝ) × ℝ ↦
      (q, (0 : ℝ))) ((pc.1, pc.2), 0)) (0, 1) = 0
    rw [fderiv_comp ((pc.1, pc.2), 0) hgdiff (by fun_prop)]
    rw [hzero]
    simp
  have hgprimaryAD : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ g (insertADa pd) (0, 1) = 0 := by
    filter_upwards [hgFullAD] with pd hzero
    rw [hzero]
    simp
  have hgprimaryAC : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ g (insertACa pc) (0, 1) = 0 := by
    filter_upwards [hgFullAC] with pc hzero
    rw [hzero]
    simp
  obtain ⟨Aa, Ba, Ca, hAa, hBa, hCa, hdecA⟩ :=
    exists_contDiffAt_normalCrossing_pair_sq_decomposition_of_face_axis_jets
      (P := P) (n := 5) hg
        (by simpa only [face, insertACa] using hgvalueAC)
        (by simpa only [face, insertACa] using hfaceLinearAC)
        (by simpa only [face, insertADa] using hgvalueAD)
        (by simpa only [face, insertADa] using hfaceLinearAD)
        (by simpa only [insertACa] using hgprimaryAC)
        (by simpa only [insertADa] using hgprimaryAD)
  let A : X → ℝ := Aa ∘ toA
  let B : X → ℝ := Ba ∘ toA
  let C : X → ℝ := Ca ∘ toA
  have hA : ContDiffAt ℝ 5 A base := by
    have hout : ContDiffAt ℝ 5 Aa (toA base) := by
      rw [htoAbase]
      exact hAa.of_le (by norm_num)
    exact hout.comp base htoA.contDiffAt
  have hB : ContDiffAt ℝ 2 B base := by
    have hout : ContDiffAt ℝ 2 Ba (toA base) := by
      rw [htoAbase]
      exact hBa.of_le (by norm_num)
    exact hout.comp base (htoA.of_le (by norm_num)).contDiffAt
  have hC : ContDiffAt ℝ 1 C base := by
    have hout : ContDiffAt ℝ 1 Ca (toA base) := by
      rw [htoAbase]
      exact hCa.of_le (by norm_num)
    exact hout.comp base (htoA.of_le (by norm_num)).contDiffAt
  have htoAT : Tendsto toA (nhds base) (nhds base) := by
    have ht : Tendsto toA (nhds base) (nhds (toA base)) :=
      htoA.continuous.continuousAt.tendsto
    simpa only [htoAbase] using ht
  have hdec : ∀ᶠ x in nhds base,
      f x = (x.2 - x.1.1.2 - x.1.2) ^ 2 * A x +
        (x.2 - x.1.1.2 - x.1.2) * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x := by
    have hpull := htoAT.eventually hdecA
    filter_upwards [hpull] with x hx
    change g (toA x) = _ at hx
    have hginv : g (toA x) = f x := by
      change f (toB (toA x)) = f x
      rw [show toB (toA x) = x by
        simpa only [toB, toA] using
          (fourLineAToB_fourLineBToA (P := P) x)]
    rw [hginv] at hx
    change f x = _
    simpa only [A, B, C, Function.comp_apply,
      toA, fourLineBToA] using hx
  exact exists_contDiffAt_fourLine_pair_sq_decomposition_of_zero_jets
    (P := P) hA hB hC hdec hvalueBD hlinearBD hvalueBC hlinearBC

end

end ProofProject

module

public import ProofProject.AnalyticNormalCrossingPairSquareDivision
public import ProofProject.AnalyticFourLineFirstOrderDivision
public import ProofProject.FourLineAllBranchSquareDivision

@[expose] public section


/-!
# Analytic square division for the four-line complete intersection

These are analytic-category versions of the two elementary Hadamard steps
used by the smooth four-line square-division proof.  Coordinates are
`(((p,c),d),b)` and the crossing equation is `c*d`.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 5000000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- If the value and last-coordinate derivative of an analytic germ vanish
on both axes in the last-coordinate-zero face, the germ is an analytic sum
of a last-coordinate square and a crossing multiple. -/
theorem exists_analyticAt_last_sq_add_crossing_decomposition_of_axis_jets
    {A : ((P × ℝ) × ℝ) × ℝ → ℝ}
    (hA : AnalyticAt ℝ A 0)
    (hvalueD : ∀ᶠ pd : P × ℝ in nhds 0,
      A (((pd.1, 0), pd.2), 0) = 0)
    (hvalueC : ∀ᶠ pc : P × ℝ in nhds 0,
      A (((pc.1, pc.2), 0), 0) = 0)
    (hlastD : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ A (((pd.1, 0), pd.2), 0) (0, 1) = 0)
    (hlastC : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ A (((pc.1, pc.2), 0), 0) (0, 1) = 0) :
    ∃ Q E : ((P × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ Q 0 ∧ AnalyticAt ℝ E 0 ∧
      ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
        A x = x.2 ^ 2 * Q x + (x.1.1.2 * x.1.2) * E x := by
  let Face := (P × ℝ) × ℝ
  let face : Face → ℝ := fun q ↦ A (q, 0)
  let direction : Face × ℝ := (0, 1)
  let faceDeriv : Face → ℝ := fun q ↦
    fderiv ℝ A (q, 0) direction
  have hinsert : AnalyticAt ℝ (fun q : Face ↦ (q, (0 : ℝ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hface : AnalyticAt ℝ face 0 := by
    exact AnalyticAt.comp (f := fun q : Face ↦ (q, (0 : ℝ)))
      (g := A) hA hinsert
  obtain ⟨E₀, hE₀, hfaceFactor⟩ :=
    exists_analyticAt_crossing_factor_of_axis_values
      (P := P) hface
        (by simpa only [face] using hvalueC)
        (by simpa only [face] using hvalueD)
  have hfaceDeriv : AnalyticAt ℝ faceDeriv 0 := by
    let evalDirection : ((Face × ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ direction
    have hcomp : AnalyticAt ℝ
        (fun q : Face ↦ fderiv ℝ A (q, 0)) 0 :=
      AnalyticAt.comp (f := fun q : Face ↦ (q, (0 : ℝ)))
        (g := fderiv ℝ A) hA.fderiv hinsert
    exact (evalDirection.analyticAt _).comp hcomp
  obtain ⟨E₁, hE₁, hfaceDerivFactor⟩ :=
    exists_analyticAt_crossing_factor_of_axis_values
      (P := P) hfaceDeriv
        (by simpa only [faceDeriv, direction] using hlastC)
        (by simpa only [faceDeriv, direction] using hlastD)
  obtain ⟨q₁, hq₁, hfirstDivision⟩ :=
    exists_analyticAt_coordinate_hadamard_quotient hA
  have hq₁Face : ∀ᶠ q : Face in nhds 0,
      q₁ (q, 0) = faceDeriv q := by
    simpa only [faceDeriv, direction] using
      eventually_hadamard_quotient_zero_eq_fderiv hA hq₁ hfirstDivision
  let liftedDeriv : Face × ℝ → ℝ := fun x ↦ faceDeriv x.1
  let remainder : Face × ℝ → ℝ := fun x ↦
    q₁ x - liftedDeriv x
  have hliftedDeriv : AnalyticAt ℝ liftedDeriv 0 := by
    exact AnalyticAt.comp (f := fun x : Face × ℝ ↦ x.1)
      (g := faceDeriv) hfaceDeriv
        (show AnalyticAt ℝ (fun x : Face × ℝ ↦ x.1) 0 from analyticAt_fst)
  have hremainder : AnalyticAt ℝ remainder 0 := by
    exact hq₁.sub hliftedDeriv
  have hremainderFace : ∀ᶠ q : Face in nhds 0,
      remainder (q, 0) = 0 := by
    filter_upwards [hq₁Face] with q hq
    dsimp only [remainder, liftedDeriv]
    rw [hq]
    exact sub_self _
  obtain ⟨Q, hQ, hsecondDivision⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
      hremainder hremainderFace
  let E : Face × ℝ → ℝ := fun x ↦
    E₀ x.1 + x.2 * E₁ x.1
  have hE : AnalyticAt ℝ E 0 := by
    dsimp only [E]
    have hE₀lift : AnalyticAt ℝ (fun x : Face × ℝ ↦ E₀ x.1) 0 := by
      exact AnalyticAt.comp (f := fun x : Face × ℝ ↦ x.1)
        (g := E₀) hE₀
          (show AnalyticAt ℝ (fun x : Face × ℝ ↦ x.1) 0 from analyticAt_fst)
    have hE₁lift : AnalyticAt ℝ (fun x : Face × ℝ ↦ E₁ x.1) 0 := by
      exact AnalyticAt.comp (f := fun x : Face × ℝ ↦ x.1)
        (g := E₁) hE₁
          (show AnalyticAt ℝ (fun x : Face × ℝ ↦ x.1) 0 from analyticAt_fst)
    exact hE₀lift.add
      ((show AnalyticAt ℝ (fun x : Face × ℝ ↦ x.2) 0 from analyticAt_snd).mul
        hE₁lift)
  have hfstT : Tendsto (fun x : Face × ℝ ↦ x.1)
      (nhds 0) (nhds 0) := continuousAt_fst.tendsto
  refine ⟨Q, E, hQ, hE, ?_⟩
  filter_upwards [hfirstDivision, hsecondDivision,
      hfstT.eventually hfaceFactor, hfstT.eventually hfaceDerivFactor]
      with x hfirst hsecond hfaceEq hderivEq
  change A x - A (x.1, 0) = x.2 * q₁ x at hfirst
  change remainder x = x.2 * Q x at hsecond
  change face x.1 = (x.1.1.2 * x.1.2) * E₀ x.1 at hfaceEq
  change faceDeriv x.1 =
    (x.1.1.2 * x.1.2) * E₁ x.1 at hderivEq
  change A x = x.2 ^ 2 * Q x +
    (x.1.1.2 * x.1.2) * E x
  dsimp only [remainder, liftedDeriv] at hsecond
  dsimp only [face, faceDeriv, E] at hfaceEq hderivEq ⊢
  have hfirst' : A x = A (x.1, 0) + x.2 * q₁ x := by
    linarith [hfirst]
  have hsecond' : q₁ x =
      fderiv ℝ A (x.1, 0) direction + x.2 * Q x := by
    linarith [hsecond]
  rw [hfirst', hfaceEq, hsecond', hderivEq]
  ring

/-- An analytic germ vanishing on both crossing axes in the zero-last face
is an analytic sum of a last-coordinate multiple and a crossing multiple. -/
theorem exists_analyticAt_last_add_crossing_decomposition_of_axis_values
    {g : ((P × ℝ) × ℝ) × ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0)
    (hvalueD : ∀ᶠ pd : P × ℝ in nhds 0,
      g (((pd.1, 0), pd.2), 0) = 0)
    (hvalueC : ∀ᶠ pc : P × ℝ in nhds 0,
      g (((pc.1, pc.2), 0), 0) = 0) :
    ∃ R S : ((P × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ R 0 ∧ AnalyticAt ℝ S 0 ∧
      ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
        g x = x.2 * R x + (x.1.1.2 * x.1.2) * S x := by
  let Face := (P × ℝ) × ℝ
  let face : Face → ℝ := fun q ↦ g (q, 0)
  have hinsert : AnalyticAt ℝ (fun q : Face ↦ (q, (0 : ℝ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hface : AnalyticAt ℝ face 0 :=
    AnalyticAt.comp (f := fun q : Face ↦ (q, (0 : ℝ)))
      (g := g) hg hinsert
  obtain ⟨S₀, hS₀, hfaceFactor⟩ :=
    exists_analyticAt_crossing_factor_of_axis_values
      (P := P) hface
        (by simpa only [face] using hvalueC)
        (by simpa only [face] using hvalueD)
  obtain ⟨R, hR, hdivision⟩ :=
    exists_analyticAt_coordinate_hadamard_quotient hg
  let S : Face × ℝ → ℝ := fun x ↦ S₀ x.1
  have hS : AnalyticAt ℝ S 0 := by
    exact AnalyticAt.comp (f := fun x : Face × ℝ ↦ x.1)
      (g := S₀) hS₀
        (show AnalyticAt ℝ (fun x : Face × ℝ ↦ x.1) 0 from analyticAt_fst)
  have hfstT : Tendsto (fun x : Face × ℝ ↦ x.1)
      (nhds 0) (nhds 0) := continuousAt_fst.tendsto
  refine ⟨R, S, hR, hS, ?_⟩
  filter_upwards [hdivision, hfstT.eventually hfaceFactor]
      with x hx hfaceEq
  change g x - g (x.1, 0) = x.2 * R x at hx
  change face x.1 = (x.1.1.2 * x.1.2) * S₀ x.1 at hfaceEq
  change g x = x.2 * R x + (x.1.1.2 * x.1.2) * S x
  dsimp only [face, S] at hfaceEq ⊢
  linarith

/-- Algebraic completion after the two analytic Hadamard divisions. -/
theorem exists_analyticAt_fourLine_pair_sq_decomposition_of_intermediate_data
    {f A B C E Q : ((P × ℝ) × ℝ) × ℝ → ℝ}
    (hB : AnalyticAt ℝ B 0) (hC : AnalyticAt ℝ C 0)
    (hE : AnalyticAt ℝ E 0) (hQ : AnalyticAt ℝ Q 0)
    (hf : ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
      f x = (x.2 - x.1.1.2 - x.1.2) ^ 2 * A x +
        (x.2 - x.1.1.2 - x.1.2) * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x)
    (hA : ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
      A x = x.2 ^ 2 * Q x + (x.1.1.2 * x.1.2) * E x)
    (hgD : ∀ᶠ pd : P × ℝ in nhds 0,
      ((0 : ℝ) - 0 - pd.2) * E (((pd.1, 0), pd.2), 0) +
        B (((pd.1, 0), pd.2), 0) = 0)
    (hgC : ∀ᶠ pc : P × ℝ in nhds 0,
      ((0 : ℝ) - pc.2 - 0) * E (((pc.1, pc.2), 0), 0) +
        B (((pc.1, pc.2), 0), 0) = 0) :
    ∃ quad cross opposite : ((P × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ quad 0 ∧ AnalyticAt ℝ cross 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
        f x = ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad x +
          ((x.2 - x.1.1.2 - x.1.2) * x.2) *
              (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let a : ((P × ℝ) × ℝ) × ℝ → ℝ := fun x ↦
    x.2 - x.1.1.2 - x.1.2
  let g : ((P × ℝ) × ℝ) × ℝ → ℝ := fun x ↦
    a x * E x + B x
  have ha : AnalyticAt ℝ a 0 := by
    dsimp only [a]
    have hb : AnalyticAt ℝ
        (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.2) 0 := analyticAt_snd
    have hd : AnalyticAt ℝ
        (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.2) 0 := by
      exact AnalyticAt.comp
        (f := fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1)
        (g := fun q : (P × ℝ) × ℝ ↦ q.2)
        (show AnalyticAt ℝ (fun q : (P × ℝ) × ℝ ↦ q.2) 0
          from analyticAt_snd)
        (show AnalyticAt ℝ
          (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1) 0 from analyticAt_fst)
    have hc : AnalyticAt ℝ
        (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.1.2) 0 := by
      have hinner : AnalyticAt ℝ
          (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.1) 0 := by
        exact AnalyticAt.comp
          (f := fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1)
          (g := fun q : (P × ℝ) × ℝ ↦ q.1)
          (show AnalyticAt ℝ (fun q : (P × ℝ) × ℝ ↦ q.1) 0
            from analyticAt_fst)
          (show AnalyticAt ℝ
            (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1) 0 from analyticAt_fst)
      exact AnalyticAt.comp
        (f := fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.1)
        (g := fun p : P × ℝ ↦ p.2)
        (show AnalyticAt ℝ (fun p : P × ℝ ↦ p.2) 0 from analyticAt_snd)
        hinner
    exact (hb.sub hc).sub hd
  have hg : AnalyticAt ℝ g 0 := by
    dsimp only [g, a]
    exact (ha.mul hE).add hB
  obtain ⟨R, S, hR, hS, hgFactor⟩ :=
    exists_analyticAt_last_add_crossing_decomposition_of_axis_values
      (P := P) hg
        (by simpa only [g, a] using hgD)
        (by simpa only [g, a] using hgC)
  let opposite : ((P × ℝ) × ℝ) × ℝ → ℝ := fun x ↦
    C x + a x * S x
  have hopposite : AnalyticAt ℝ opposite 0 := by
    dsimp only [opposite, a]
    exact hC.add (ha.mul hS)
  refine ⟨Q, R, opposite, hQ, hR, hopposite, ?_⟩
  filter_upwards [hf, hA, hgFactor] with x hfx hAx hgx
  change f x = (a x * x.2) ^ 2 * Q x +
    (a x * x.2) * (x.1.1.2 * x.1.2) * R x +
      (x.1.1.2 * x.1.2) ^ 2 * opposite x
  change f x = a x ^ 2 * A x +
      a x * (x.1.1.2 * x.1.2) * B x +
      (x.1.1.2 * x.1.2) ^ 2 * C x at hfx
  change A x = x.2 ^ 2 * Q x +
    (x.1.1.2 * x.1.2) * E x at hAx
  change g x = x.2 * R x + (x.1.1.2 * x.1.2) * S x at hgx
  dsimp only [g] at hgx
  dsimp only [opposite]
  rw [hfx, hAx]
  have hBpoint : B x = x.2 * R x +
      (x.1.1.2 * x.1.2) * S x - a x * E x := by
    linarith [hgx]
  rw [hBpoint]
  ring

/-- Analytic four-line square division from the coefficient-axis identities
forced by the second pair of zero-jet branches. -/
theorem exists_analyticAt_fourLine_pair_sq_decomposition_of_coefficient_axis_data
    {f A B C : ((P × ℝ) × ℝ) × ℝ → ℝ}
    (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0)
    (hC : AnalyticAt ℝ C 0)
    (hf : ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
      f x = (x.2 - x.1.1.2 - x.1.2) ^ 2 * A x +
        (x.2 - x.1.1.2 - x.1.2) * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x)
    (hvalueD : ∀ᶠ pd : P × ℝ in nhds 0,
      A (((pd.1, 0), pd.2), 0) = 0)
    (hvalueC : ∀ᶠ pc : P × ℝ in nhds 0,
      A (((pc.1, pc.2), 0), 0) = 0)
    (hlastD : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ A (((pd.1, 0), pd.2), 0) (0, 1) = 0)
    (hlastC : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ A (((pc.1, pc.2), 0), 0) (0, 1) = 0)
    (hcrossD : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ A (((pd.1, 0), pd.2), 0) ((((0 : P), 1), 0), 0) =
        B (((pd.1, 0), pd.2), 0))
    (hcrossC : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ A (((pc.1, pc.2), 0), 0) ((((0 : P), 0), 1), 0) =
        B (((pc.1, pc.2), 0), 0)) :
    ∃ quad cross opposite : ((P × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ quad 0 ∧ AnalyticAt ℝ cross 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
        f x = ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad x +
          ((x.2 - x.1.1.2 - x.1.2) * x.2) *
              (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let X := ((P × ℝ) × ℝ) × ℝ
  let base : X := 0
  obtain ⟨Q, E, hQ, hE, hAdec⟩ :=
    exists_analyticAt_last_sq_add_crossing_decomposition_of_axis_jets
      (P := P) hA hvalueD hvalueC hlastD hlastC
  let rhsA : X → ℝ := fun x ↦
    x.2 ^ 2 * Q x + (x.1.1.2 * x.1.2) * E x
  have hAeq : A =ᶠ[nhds base] rhsA := by
    change ∀ᶠ x in nhds base, A x = rhsA x
    simpa only [rhsA, base] using hAdec
  have hderivEq : fderiv ℝ A =ᶠ[nhds base] fderiv ℝ rhsA :=
    hAeq.fderiv
  have hQDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ Q x :=
    hQ.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hEDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ E x :=
    hE.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  let insertD : P × ℝ → X := fun pd ↦ (((pd.1, 0), pd.2), 0)
  let insertC : P × ℝ → X := fun pc ↦ (((pc.1, pc.2), 0), 0)
  have hinsertDT : Tendsto insertD (nhds 0) (nhds base) := by
    have h : ContinuousAt insertD 0 := by
      dsimp only [insertD]
      fun_prop
    have hzero : insertD 0 = base := by
      ext <;> simp [insertD, base]
    rw [← hzero]
    exact h.tendsto
  have hinsertCT : Tendsto insertC (nhds 0) (nhds base) := by
    have h : ContinuousAt insertC 0 := by
      dsimp only [insertC]
      fun_prop
    have hzero : insertC 0 = base := by
      ext <;> simp [insertC, base]
    rw [← hzero]
    exact h.tendsto
  have hgD : ∀ᶠ pd : P × ℝ in nhds 0,
      ((0 : ℝ) - 0 - pd.2) * E (insertD pd) + B (insertD pd) = 0 := by
    have hdeq := hinsertDT.eventually hderivEq
    have hqd := hinsertDT.eventually hQDiff
    have hed := hinsertDT.eventually hEDiff
    filter_upwards [hdeq, hqd, hed, hcrossD]
      with pd hdeq hqd hed hcross
    let eC : X := (((0, 1), 0), 0)
    have hcoordB : DifferentiableAt ℝ
        (fun x : X ↦ x.2 ^ 2) (insertD pd) := by fun_prop
    have hcoordT : DifferentiableAt ℝ
        (fun x : X ↦ x.1.1.2 * x.1.2) (insertD pd) := by fun_prop
    have hcoordBdir :
        fderiv ℝ (fun x : X ↦ x.2 ^ 2) (insertD pd) eC = 0 := by
      have hb : HasFDerivAt (fun x : X ↦ x.2)
          (ContinuousLinearMap.snd ℝ ((P × ℝ) × ℝ) ℝ)
          (insertD pd) := hasFDerivAt_snd
      rw [(hb.pow 2).fderiv]
      simp [insertD, eC]
    have hcoordTdir :
        fderiv ℝ (fun x : X ↦ x.1.1.2 * x.1.2)
          (insertD pd) eC = pd.2 := by
      have hc : HasFDerivAt (fun x : X ↦ x.1.1.2)
          ((ContinuousLinearMap.snd ℝ P ℝ).comp
            ((ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).comp
              (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ)))
          (insertD pd) := by fun_prop
      have hd : HasFDerivAt (fun x : X ↦ x.1.2)
          ((ContinuousLinearMap.snd ℝ (P × ℝ) ℝ).comp
            (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ))
          (insertD pd) := by fun_prop
      change (fderiv ℝ
        ((fun x : X ↦ x.1.1.2) * (fun x ↦ x.1.2))
          (insertD pd)) eC = pd.2
      rw [(hc.mul hd).fderiv]
      simp [insertD, eC, X]
    have hcalc : fderiv ℝ rhsA (insertD pd) eC =
        pd.2 * E (insertD pd) := by
      change fderiv ℝ
        ((fun x : X ↦ x.2 ^ 2) * Q +
          (fun x ↦ x.1.1.2 * x.1.2) * E) (insertD pd) eC = _
      rw [fderiv_add (hcoordB.mul hqd) (hcoordT.mul hed),
        fderiv_mul hcoordB hqd, fderiv_mul hcoordT hed]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hcoordBdir, hcoordTdir]
      ring
    have heq := congrArg (fun L : (X →L[ℝ] ℝ) ↦ L eC) hdeq
    rw [hcalc] at heq
    change fderiv ℝ A (insertD pd) eC = B (insertD pd) at hcross
    change ((0 : ℝ) - 0 - pd.2) * E (insertD pd) +
      B (insertD pd) = 0
    rw [← hcross, heq]
    ring
  have hgC : ∀ᶠ pc : P × ℝ in nhds 0,
      ((0 : ℝ) - pc.2 - 0) * E (insertC pc) + B (insertC pc) = 0 := by
    have hdeq := hinsertCT.eventually hderivEq
    have hqd := hinsertCT.eventually hQDiff
    have hed := hinsertCT.eventually hEDiff
    filter_upwards [hdeq, hqd, hed, hcrossC]
      with pc hdeq hqd hed hcross
    let eD : X := (((0, 0), 1), 0)
    have hcoordB : DifferentiableAt ℝ
        (fun x : X ↦ x.2 ^ 2) (insertC pc) := by fun_prop
    have hcoordT : DifferentiableAt ℝ
        (fun x : X ↦ x.1.1.2 * x.1.2) (insertC pc) := by fun_prop
    have hcoordBdir :
        fderiv ℝ (fun x : X ↦ x.2 ^ 2) (insertC pc) eD = 0 := by
      have hb : HasFDerivAt (fun x : X ↦ x.2)
          (ContinuousLinearMap.snd ℝ ((P × ℝ) × ℝ) ℝ)
          (insertC pc) := hasFDerivAt_snd
      rw [(hb.pow 2).fderiv]
      simp [insertC, eD]
    have hcoordTdir :
        fderiv ℝ (fun x : X ↦ x.1.1.2 * x.1.2)
          (insertC pc) eD = pc.2 := by
      have hc : HasFDerivAt (fun x : X ↦ x.1.1.2)
          ((ContinuousLinearMap.snd ℝ P ℝ).comp
            ((ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).comp
              (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ)))
          (insertC pc) := by fun_prop
      have hd : HasFDerivAt (fun x : X ↦ x.1.2)
          ((ContinuousLinearMap.snd ℝ (P × ℝ) ℝ).comp
            (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ))
          (insertC pc) := by fun_prop
      change (fderiv ℝ
        ((fun x : X ↦ x.1.1.2) * (fun x ↦ x.1.2))
          (insertC pc)) eD = pc.2
      rw [(hc.mul hd).fderiv]
      simp [insertC, eD, X]
    have hcalc : fderiv ℝ rhsA (insertC pc) eD =
        pc.2 * E (insertC pc) := by
      change fderiv ℝ
        ((fun x : X ↦ x.2 ^ 2) * Q +
          (fun x ↦ x.1.1.2 * x.1.2) * E) (insertC pc) eD = _
      rw [fderiv_add (hcoordB.mul hqd) (hcoordT.mul hed),
        fderiv_mul hcoordB hqd, fderiv_mul hcoordT hed]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hcoordBdir, hcoordTdir]
      ring
    have heq := congrArg (fun L : (X →L[ℝ] ℝ) ↦ L eD) hdeq
    rw [hcalc] at heq
    change fderiv ℝ A (insertC pc) eD = B (insertC pc) at hcross
    change ((0 : ℝ) - pc.2 - 0) * E (insertC pc) +
      B (insertC pc) = 0
    rw [← hcross, heq]
    ring
  exact exists_analyticAt_fourLine_pair_sq_decomposition_of_intermediate_data
    (P := P) hB hC hE hQ hf hAdec
      (by simpa only [insertD] using hgD)
      (by simpa only [insertC] using hgC)

/-- Once an analytic decomposition in `(a,c*d)^2` is known, zero full
first jets on the two `b=0` branches promote it analytically to a square
decomposition in `(a*b,c*d)`. -/
theorem exists_analyticAt_fourLine_pair_sq_decomposition_of_zero_jets
    {f A B C : ((P × ℝ) × ℝ) × ℝ → ℝ}
    (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0)
    (hC : AnalyticAt ℝ C 0)
    (hf : ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
      f x = (x.2 - x.1.1.2 - x.1.2) ^ 2 * A x +
        (x.2 - x.1.1.2 - x.1.2) * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x)
    (hvalueD : ∀ᶠ pd : P × ℝ in nhds 0,
      f (((pd.1, 0), pd.2), 0) = 0)
    (hlinearD : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ f (((pd.1, 0), pd.2), 0) = 0)
    (hvalueC : ∀ᶠ pc : P × ℝ in nhds 0,
      f (((pc.1, pc.2), 0), 0) = 0)
    (hlinearC : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ f (((pc.1, pc.2), 0), 0) = 0) :
    ∃ quad cross opposite : ((P × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ quad 0 ∧ AnalyticAt ℝ cross 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
        f x = ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad x +
          ((x.2 - x.1.1.2 - x.1.2) * x.2) *
              (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let X := ((P × ℝ) × ℝ) × ℝ
  let base : X := 0
  let a : X → ℝ := fun x ↦ x.2 - x.1.1.2 - x.1.2
  let t : X → ℝ := fun x ↦ x.1.1.2 * x.1.2
  let rhs : X → ℝ := fun x ↦
    a x ^ 2 * A x + a x * t x * B x + t x ^ 2 * C x
  let insertD : P × ℝ → X := fun pd ↦ (((pd.1, 0), pd.2), 0)
  let insertC : P × ℝ → X := fun pc ↦ (((pc.1, pc.2), 0), 0)
  let eB : X := (0, 1)
  let eC : X := ((((0 : P), 1), 0), 0)
  let eD : X := ((((0 : P), 0), 1), 0)
  have hinsertD : ContDiff ℝ 5 insertD := by
    dsimp only [insertD]
    fun_prop
  have hinsertC : ContDiff ℝ 5 insertC := by
    dsimp only [insertC]
    fun_prop
  have hinsertD0 : insertD 0 = base := by
    ext <;> simp [insertD, base]
  have hinsertC0 : insertC 0 = base := by
    ext <;> simp [insertC, base]
  have hinsertDT : Tendsto insertD (nhds 0) (nhds base) := by
    rw [← hinsertD0]
    exact hinsertD.continuous.continuousAt.tendsto
  have hinsertCT : Tendsto insertC (nhds 0) (nhds base) := by
    rw [← hinsertC0]
    exact hinsertC.continuous.continuousAt.tendsto
  have hfEq : f =ᶠ[nhds base] rhs := by
    change ∀ᶠ x in nhds base, f x = rhs x
    simpa only [base, rhs, a, t] using hf
  have hA5 : ContDiffAt ℝ 5 A base := by
    simpa only [base] using hA.contDiffAt
  have hB2 : ContDiffAt ℝ 2 B base := by
    exact (show ContDiffAt ℝ (⊤ : WithTop ℕ∞) B base by
      simpa only [base] using hB.contDiffAt).of_le (by simp)
  have hC1 : ContDiffAt ℝ 1 C base := by
    exact (show ContDiffAt ℝ (⊤ : WithTop ℕ∞) C base by
      simpa only [base] using hC.contDiffAt).of_le (by simp)
  have hAinsertD : ContDiffAt ℝ 5
      (fun pd ↦ A (insertD pd)) 0 := by
    have hout : ContDiffAt ℝ 5 A (insertD 0) := by
      rw [hinsertD0]
      exact hA5
    exact hout.comp 0 hinsertD.contDiffAt
  have hAinsertC : ContDiffAt ℝ 5
      (fun pc ↦ A (insertC pc)) 0 := by
    have hout : ContDiffAt ℝ 5 A (insertC 0) := by
      rw [hinsertC0]
      exact hA5
    exact hout.comp 0 hinsertC.contDiffAt
  have hAvalueDProduct : ∀ᶠ pd : P × ℝ in nhds 0,
      pd.2 ^ 2 * A (insertD pd) = 0 := by
    have hpull := hinsertDT.eventually hfEq
    filter_upwards [hpull, hvalueD] with pd hfac hzero
    change f (insertD pd) = rhs (insertD pd) at hfac
    change f (insertD pd) = 0 at hzero
    have hrhs : rhs (insertD pd) = pd.2 ^ 2 * A (insertD pd) := by
      simp [rhs, a, t, insertD]
    rw [hzero, hrhs] at hfac
    exact hfac.symm
  have hAvalueCProduct : ∀ᶠ pc : P × ℝ in nhds 0,
      pc.2 ^ 2 * A (insertC pc) = 0 := by
    have hpull := hinsertCT.eventually hfEq
    filter_upwards [hpull, hvalueC] with pc hfac hzero
    change f (insertC pc) = rhs (insertC pc) at hfac
    change f (insertC pc) = 0 at hzero
    have hrhs : rhs (insertC pc) = pc.2 ^ 2 * A (insertC pc) := by
      simp [rhs, a, t, insertC]
    rw [hzero, hrhs] at hfac
    exact hfac.symm
  have hAvalueD' : ∀ᶠ pd : P × ℝ in nhds 0,
      A (insertD pd) = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hAinsertD hAvalueDProduct
  have hAvalueC' : ∀ᶠ pc : P × ℝ in nhds 0,
      A (insertC pc) = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      hAinsertC hAvalueCProduct
  have hderivEq : fderiv ℝ f =ᶠ[nhds base] fderiv ℝ rhs := hfEq.fderiv
  have hADiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ A x :=
    hA.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hBDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ B x :=
    hB.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hCDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ C x :=
    hC.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  let bL : X →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ ((P × ℝ) × ℝ) ℝ
  let dL : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (P × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ)
  let cL : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P ℝ).comp
      ((ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ))
  have haFD (x : X) : HasFDerivAt a (bL - cL - dL) x := by
    have hb : HasFDerivAt (fun y : X ↦ y.2) bL x := hasFDerivAt_snd
    have hc : HasFDerivAt (fun y : X ↦ y.1.1.2) cL x := by
      exact hasFDerivAt_snd.comp x
        (hasFDerivAt_fst.comp x hasFDerivAt_fst)
    have hd : HasFDerivAt (fun y : X ↦ y.1.2) dL x := by
      exact hasFDerivAt_snd.comp x hasFDerivAt_fst
    change HasFDerivAt
      (((fun y : X ↦ y.2) - fun y ↦ y.1.1.2) - fun y ↦ y.1.2)
        (bL - cL - dL) x
    exact (hb.sub hc).sub hd
  have htFD (x : X) :
      HasFDerivAt t (x.1.1.2 • dL + x.1.2 • cL) x := by
    have hc : HasFDerivAt (fun y : X ↦ y.1.1.2) cL x := by
      exact hasFDerivAt_snd.comp x
        (hasFDerivAt_fst.comp x hasFDerivAt_fst)
    have hd : HasFDerivAt (fun y : X ↦ y.1.2) dL x := by
      exact hasFDerivAt_snd.comp x hasFDerivAt_fst
    change HasFDerivAt ((fun y : X ↦ y.1.1.2) * fun y ↦ y.1.2)
      (x.1.1.2 • dL + x.1.2 • cL) x
    exact hc.mul hd
  have haDiff (x : X) : DifferentiableAt ℝ a x := (haFD x).differentiableAt
  have htDiff (x : X) : DifferentiableAt ℝ t x := (htFD x).differentiableAt
  have hinsertDA : AnalyticAt ℝ insertD 0 := by
    dsimp only [insertD]
    exact (show P × ℝ →L[ℝ] X from
      ((((ContinuousLinearMap.fst ℝ P ℝ).prod
        (0 : P × ℝ →L[ℝ] ℝ)).prod
        (ContinuousLinearMap.snd ℝ P ℝ)).prod
        (0 : P × ℝ →L[ℝ] ℝ))).analyticAt 0
  have hinsertCA : AnalyticAt ℝ insertC 0 := by
    dsimp only [insertC]
    exact (show P × ℝ →L[ℝ] X from
      (((ContinuousLinearMap.id ℝ (P × ℝ)).prod
        (0 : P × ℝ →L[ℝ] ℝ)).prod
        (0 : P × ℝ →L[ℝ] ℝ))).analyticAt 0
  have hAderivBInsertD : AnalyticAt ℝ
      (fun pd ↦ fderiv ℝ A (insertD pd) eB) 0 := by
    let evalB : (X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ eB
    have hcomp : AnalyticAt ℝ (fun pd ↦ fderiv ℝ A (insertD pd)) 0 :=
      AnalyticAt.comp (f := insertD) (g := fderiv ℝ A)
        hA.fderiv hinsertDA
    exact (evalB.analyticAt _).comp hcomp
  have hAderivBInsertC : AnalyticAt ℝ
      (fun pc ↦ fderiv ℝ A (insertC pc) eB) 0 := by
    let evalB : (X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ eB
    have hcomp : AnalyticAt ℝ (fun pc ↦ fderiv ℝ A (insertC pc)) 0 :=
      AnalyticAt.comp (f := insertC) (g := fderiv ℝ A)
        hA.fderiv hinsertCA
    exact (evalB.analyticAt _).comp hcomp
  have hlastDProduct : ∀ᶠ pd : P × ℝ in nhds 0,
      pd.2 ^ 2 * fderiv ℝ A (insertD pd) eB = 0 := by
    have hdeq := hinsertDT.eventually hderivEq
    have haD := hinsertDT.eventually hADiff
    have hbD := hinsertDT.eventually hBDiff
    have hcD := hinsertDT.eventually hCDiff
    filter_upwards [hdeq, haD, hbD, hcD, hAvalueD', hlinearD]
      with pd hdeq haD hbD hcD hAval hzero
    have hrhsFD :=
      ((((haDiff (insertD pd)).hasFDerivAt.pow 2).mul haD.hasFDerivAt).add
        (((haDiff (insertD pd)).hasFDerivAt.mul
          (htDiff (insertD pd)).hasFDerivAt).mul hbD.hasFDerivAt)).add
            (((htDiff (insertD pd)).hasFDerivAt.pow 2).mul hcD.hasFDerivAt)
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertD pd) = _ at hrhsFDeriv
    have haB : fderiv ℝ a (insertD pd) eB = 1 := by
      rw [(haFD (insertD pd)).fderiv]
      change eB.2 - eB.1.1.2 - eB.1.2 = 1
      simp [eB, X]
    have htB : fderiv ℝ t (insertD pd) eB = 0 := by
      rw [(htFD (insertD pd)).fderiv]
      change (insertD pd).1.1.2 * eB.1.2 +
        (insertD pd).1.2 * eB.1.1.2 = 0
      simp [insertD, eB, X]
    have hcalc : fderiv ℝ rhs (insertD pd) eB =
        pd.2 ^ 2 * fderiv ℝ A (insertD pd) eB := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [haB, htB]
      simp [rhs, a, t, insertD, hAval] <;> ring
    have hzeroB := congrArg (fun L : X →L[ℝ] ℝ ↦ L eB) hzero
    rw [hdeq, hcalc] at hzeroB
    simpa using hzeroB
  have hlastCProduct : ∀ᶠ pc : P × ℝ in nhds 0,
      pc.2 ^ 2 * fderiv ℝ A (insertC pc) eB = 0 := by
    have hdeq := hinsertCT.eventually hderivEq
    have haC := hinsertCT.eventually hADiff
    have hbC := hinsertCT.eventually hBDiff
    have hcC := hinsertCT.eventually hCDiff
    filter_upwards [hdeq, haC, hbC, hcC, hAvalueC', hlinearC]
      with pc hdeq haC hbC hcC hAval hzero
    have hrhsFD :=
      ((((haDiff (insertC pc)).hasFDerivAt.pow 2).mul haC.hasFDerivAt).add
        (((haDiff (insertC pc)).hasFDerivAt.mul
          (htDiff (insertC pc)).hasFDerivAt).mul hbC.hasFDerivAt)).add
            (((htDiff (insertC pc)).hasFDerivAt.pow 2).mul hcC.hasFDerivAt)
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertC pc) = _ at hrhsFDeriv
    have haB : fderiv ℝ a (insertC pc) eB = 1 := by
      rw [(haFD (insertC pc)).fderiv]
      change eB.2 - eB.1.1.2 - eB.1.2 = 1
      simp [eB, X]
    have htB : fderiv ℝ t (insertC pc) eB = 0 := by
      rw [(htFD (insertC pc)).fderiv]
      change (insertC pc).1.1.2 * eB.1.2 +
        (insertC pc).1.2 * eB.1.1.2 = 0
      simp [insertC, eB, X]
    have hcalc : fderiv ℝ rhs (insertC pc) eB =
        pc.2 ^ 2 * fderiv ℝ A (insertC pc) eB := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [haB, htB]
      simp [rhs, a, t, insertC, hAval] <;> ring
    have hzeroB := congrArg (fun L : X →L[ℝ] ℝ ↦ L eB) hzero
    rw [hdeq, hcalc] at hzeroB
    simpa using hzeroB
  have hlastD' : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ A (insertD pd) eB = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      (P := P) (p₀ := (0 : P)) (n := ⊤)
      hAderivBInsertD.contDiffAt hlastDProduct
  have hlastC' : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ A (insertC pc) eB = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      (P := P) (p₀ := (0 : P)) (n := ⊤)
      hAderivBInsertC.contDiffAt hlastCProduct
  let crossD : P × ℝ → ℝ := fun pd ↦
    fderiv ℝ A (insertD pd) eC - B (insertD pd)
  let crossC : P × ℝ → ℝ := fun pc ↦
    fderiv ℝ A (insertC pc) eD - B (insertC pc)
  have hcrossDA : AnalyticAt ℝ crossD 0 := by
    let evalC : (X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ eC
    have hderivComp : AnalyticAt ℝ
        (fun pd ↦ fderiv ℝ A (insertD pd)) 0 :=
      AnalyticAt.comp (f := insertD) (g := fderiv ℝ A)
        hA.fderiv hinsertDA
    have heval : AnalyticAt ℝ
        (fun pd ↦ fderiv ℝ A (insertD pd) eC) 0 :=
      (evalC.analyticAt _).comp hderivComp
    have hBcomp : AnalyticAt ℝ (fun pd ↦ B (insertD pd)) 0 :=
      AnalyticAt.comp (f := insertD) (g := B) hB hinsertDA
    exact heval.sub hBcomp
  have hcrossCA : AnalyticAt ℝ crossC 0 := by
    let evalD : (X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ eD
    have hderivComp : AnalyticAt ℝ
        (fun pc ↦ fderiv ℝ A (insertC pc)) 0 :=
      AnalyticAt.comp (f := insertC) (g := fderiv ℝ A)
        hA.fderiv hinsertCA
    have heval : AnalyticAt ℝ
        (fun pc ↦ fderiv ℝ A (insertC pc) eD) 0 :=
      (evalD.analyticAt _).comp hderivComp
    have hBcomp : AnalyticAt ℝ (fun pc ↦ B (insertC pc)) 0 :=
      AnalyticAt.comp (f := insertC) (g := B) hB hinsertCA
    exact heval.sub hBcomp
  have hcrossDProduct : ∀ᶠ pd : P × ℝ in nhds 0,
      pd.2 ^ 2 * crossD pd = 0 := by
    have hdeq := hinsertDT.eventually hderivEq
    have haD := hinsertDT.eventually hADiff
    have hbD := hinsertDT.eventually hBDiff
    have hcD := hinsertDT.eventually hCDiff
    filter_upwards [hdeq, haD, hbD, hcD, hAvalueD', hlinearD]
      with pd hdeq haD hbD hcD hAval hzero
    have hrhsFD :=
      ((((haDiff (insertD pd)).hasFDerivAt.pow 2).mul haD.hasFDerivAt).add
        (((haDiff (insertD pd)).hasFDerivAt.mul
          (htDiff (insertD pd)).hasFDerivAt).mul hbD.hasFDerivAt)).add
            (((htDiff (insertD pd)).hasFDerivAt.pow 2).mul hcD.hasFDerivAt)
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertD pd) = _ at hrhsFDeriv
    have haCdir : fderiv ℝ a (insertD pd) eC = -1 := by
      rw [(haFD (insertD pd)).fderiv]
      change eC.2 - eC.1.1.2 - eC.1.2 = -1
      simp [eC, X]
    have htCdir : fderiv ℝ t (insertD pd) eC = pd.2 := by
      rw [(htFD (insertD pd)).fderiv]
      change (insertD pd).1.1.2 * eC.1.2 +
        (insertD pd).1.2 * eC.1.1.2 = pd.2
      simp [insertD, eC, X]
    have hcalc : fderiv ℝ rhs (insertD pd) eC =
        pd.2 ^ 2 * crossD pd := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [haCdir, htCdir]
      simp [rhs, a, t, insertD, crossD, hAval] <;> ring
    have hzeroC := congrArg (fun L : X →L[ℝ] ℝ ↦ L eC) hzero
    rw [hdeq, hcalc] at hzeroC
    simpa using hzeroC
  have hcrossCProduct : ∀ᶠ pc : P × ℝ in nhds 0,
      pc.2 ^ 2 * crossC pc = 0 := by
    have hdeq := hinsertCT.eventually hderivEq
    have haCdiff := hinsertCT.eventually hADiff
    have hbC := hinsertCT.eventually hBDiff
    have hcC := hinsertCT.eventually hCDiff
    filter_upwards [hdeq, haCdiff, hbC, hcC, hAvalueC', hlinearC]
      with pc hdeq haCdiff hbC hcC hAval hzero
    have hrhsFD :=
      ((((haDiff (insertC pc)).hasFDerivAt.pow 2).mul haCdiff.hasFDerivAt).add
        (((haDiff (insertC pc)).hasFDerivAt.mul
          (htDiff (insertC pc)).hasFDerivAt).mul hbC.hasFDerivAt)).add
            (((htDiff (insertC pc)).hasFDerivAt.pow 2).mul hcC.hasFDerivAt)
    have hrhsFDeriv := hrhsFD.fderiv
    change fderiv ℝ rhs (insertC pc) = _ at hrhsFDeriv
    have haDdir : fderiv ℝ a (insertC pc) eD = -1 := by
      rw [(haFD (insertC pc)).fderiv]
      change eD.2 - eD.1.1.2 - eD.1.2 = -1
      simp [eD, X]
    have htDdir : fderiv ℝ t (insertC pc) eD = pc.2 := by
      rw [(htFD (insertC pc)).fderiv]
      change (insertC pc).1.1.2 * eD.1.2 +
        (insertC pc).1.2 * eD.1.1.2 = pc.2
      simp [insertC, eD, X]
    have hcalc : fderiv ℝ rhs (insertC pc) eD =
        pc.2 ^ 2 * crossC pc := by
      rw [hrhsFDeriv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [haDdir, htDdir]
      simp [rhs, a, t, insertC, crossC, hAval] <;> ring
    have hzeroD := congrArg (fun L : X →L[ℝ] ℝ ↦ L eD) hzero
    rw [hdeq, hcalc] at hzeroD
    simpa using hzeroD
  have hcrossDZero : ∀ᶠ pd : P × ℝ in nhds 0, crossD pd = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      (P := P) (p₀ := (0 : P)) (n := ⊤)
      hcrossDA.contDiffAt hcrossDProduct
  have hcrossCZero : ∀ᶠ pc : P × ℝ in nhds 0, crossC pc = 0 :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero
      (P := P) (p₀ := (0 : P)) (n := ⊤)
      hcrossCA.contDiffAt hcrossCProduct
  apply exists_analyticAt_fourLine_pair_sq_decomposition_of_coefficient_axis_data
    (P := P) hA hB hC hf
  · simpa only [insertD] using hAvalueD'
  · simpa only [insertC] using hAvalueC'
  · simpa only [insertD, eB] using hlastD'
  · simpa only [insertC, eB] using hlastC'
  · filter_upwards [hcrossDZero] with pd hpd
    dsimp only [crossD] at hpd
    linarith
  · filter_upwards [hcrossCZero] with pc hpc
    dsimp only [crossC] at hpc
    linarith

/-- Analytic square membership in the ideal generated by
`((b-c-d)*b,c*d)` from zero full first jets on all four allocation lines. -/
theorem exists_analyticAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
    {f : ((P × ℝ) × ℝ) × ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0)
    (hvalueAD : ∀ᶠ pd : P × ℝ in nhds 0,
      f (((pd.1, 0), pd.2), pd.2) = 0)
    (hlinearAD : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ f (((pd.1, 0), pd.2), pd.2) = 0)
    (hvalueAC : ∀ᶠ pc : P × ℝ in nhds 0,
      f (((pc.1, pc.2), 0), pc.2) = 0)
    (hlinearAC : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ f (((pc.1, pc.2), 0), pc.2) = 0)
    (hvalueBD : ∀ᶠ pd : P × ℝ in nhds 0,
      f (((pd.1, 0), pd.2), 0) = 0)
    (hlinearBD : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ f (((pd.1, 0), pd.2), 0) = 0)
    (hvalueBC : ∀ᶠ pc : P × ℝ in nhds 0,
      f (((pc.1, pc.2), 0), 0) = 0)
    (hlinearBC : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ f (((pc.1, pc.2), 0), 0) = 0) :
    ∃ quad cross opposite : ((P × ℝ) × ℝ) × ℝ → ℝ,
      AnalyticAt ℝ quad 0 ∧
      AnalyticAt ℝ cross 0 ∧
      AnalyticAt ℝ opposite 0 ∧
      ∀ᶠ x in nhds (0 : ((P × ℝ) × ℝ) × ℝ),
        f x =
          ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad x +
          ((x.2 - x.1.1.2 - x.1.2) * x.2) *
              (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let X := ((P × ℝ) × ℝ) × ℝ
  let base : X := 0
  let toB : X → X := analyticFourLineAToBLinear
  let toA : X → X := analyticFourLineBToALinear
  let g : X → ℝ := f ∘ toB
  have htoB : AnalyticAt ℝ toB base := by
    simpa only [toB, base] using
      (analyticFourLineAToBLinear (P := P)).analyticAt 0
  have htoA : AnalyticAt ℝ toA base := by
    simpa only [toA, base] using
      (analyticFourLineBToALinear (P := P)).analyticAt 0
  have htoBbase : toB base = base := by
    change analyticFourLineAToBLinear (0 : X) = 0
    exact map_zero (analyticFourLineAToBLinear (P := P))
  have htoAbase : toA base = base := by
    change analyticFourLineBToALinear (0 : X) = 0
    exact map_zero (analyticFourLineBToALinear (P := P))
  have hg : AnalyticAt ℝ g base := by
    have hout : AnalyticAt ℝ f (toB base) := by
      rw [htoBbase]
      simpa only [base] using hf
    exact AnalyticAt.comp (f := toB) (g := f) hout htoB
  have hfdiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ f x := by
    simpa only [base] using
      (hf.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt)
  let insertAD : P × ℝ → X := fun pd ↦
    (((pd.1, 0), pd.2), pd.2)
  let insertAC : P × ℝ → X := fun pc ↦
    (((pc.1, pc.2), 0), pc.2)
  let insertADa : P × ℝ → X := fun pd ↦
    (((pd.1, 0), pd.2), 0)
  let insertACa : P × ℝ → X := fun pc ↦
    (((pc.1, pc.2), 0), 0)
  have hADt : Tendsto insertAD (nhds (0 : P × ℝ)) (nhds base) := by
    have h : ContinuousAt insertAD (0 : P × ℝ) := by
      dsimp only [insertAD]
      fun_prop
    have hz : insertAD (0 : P × ℝ) = base := by
      rfl
    simpa only [hz] using h.tendsto
  have hACt : Tendsto insertAC (nhds (0 : P × ℝ)) (nhds base) := by
    have h : ContinuousAt insertAC (0 : P × ℝ) := by
      dsimp only [insertAC]
      fun_prop
    have hz : insertAC (0 : P × ℝ) = base := by
      rfl
    simpa only [hz] using h.tendsto
  have hdiffAD := hADt.eventually hfdiff
  have hdiffAC := hACt.eventually hfdiff
  have hgFullAD : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ g (insertADa pd) = 0 := by
    filter_upwards [hdiffAD, hlinearAD] with pd hdiff hzero
    have hmap : toB (insertADa pd) = insertAD pd := by
      dsimp only [toB, insertADa, insertAD]
      simp only [analyticFourLineAToBLinear_apply]
      dsimp only [fourLineAToB]
      congr 1
      ring
    change fderiv ℝ (f ∘ toB) (insertADa pd) = 0
    have hinner : DifferentiableAt ℝ toB (insertADa pd) := by
      dsimp only [toB]
      exact (analyticFourLineAToBLinear (P := P)).differentiableAt
    rw [fderiv_comp (insertADa pd) (by simpa only [hmap] using hdiff) hinner]
    rw [show fderiv ℝ f (toB (insertADa pd)) = 0 by
      simpa only [hmap] using hzero]
    simp
  have hgFullAC : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ g (insertACa pc) = 0 := by
    filter_upwards [hdiffAC, hlinearAC] with pc hdiff hzero
    have hmap : toB (insertACa pc) = insertAC pc := by
      dsimp only [toB, insertACa, insertAC]
      simp only [analyticFourLineAToBLinear_apply]
      dsimp only [fourLineAToB]
      congr 1
      ring
    change fderiv ℝ (f ∘ toB) (insertACa pc) = 0
    have hinner : DifferentiableAt ℝ toB (insertACa pc) := by
      dsimp only [toB]
      exact (analyticFourLineAToBLinear (P := P)).differentiableAt
    rw [fderiv_comp (insertACa pc) (by simpa only [hmap] using hdiff) hinner]
    rw [show fderiv ℝ f (toB (insertACa pc)) = 0 by
      simpa only [hmap] using hzero]
    simp
  have hgDiffAD : ∀ᶠ pd : P × ℝ in nhds 0,
      DifferentiableAt ℝ g (insertADa pd) := by
    filter_upwards [hdiffAD] with pd hdiff
    have hmap : toB (insertADa pd) = insertAD pd := by
      dsimp only [toB, insertADa, insertAD]
      simp only [analyticFourLineAToBLinear_apply]
      dsimp only [fourLineAToB]
      congr 1
      ring
    have hout : DifferentiableAt ℝ f (toB (insertADa pd)) := by
      simpa only [hmap] using hdiff
    exact hout.comp (insertADa pd)
      (by
        dsimp only [toB]
        exact (analyticFourLineAToBLinear (P := P)).differentiableAt)
  have hgDiffAC : ∀ᶠ pc : P × ℝ in nhds 0,
      DifferentiableAt ℝ g (insertACa pc) := by
    filter_upwards [hdiffAC] with pc hdiff
    have hmap : toB (insertACa pc) = insertAC pc := by
      dsimp only [toB, insertACa, insertAC]
      simp only [analyticFourLineAToBLinear_apply]
      dsimp only [fourLineAToB]
      congr 1
      ring
    have hout : DifferentiableAt ℝ f (toB (insertACa pc)) := by
      simpa only [hmap] using hdiff
    exact hout.comp (insertACa pc)
      (by
        dsimp only [toB]
        exact (analyticFourLineAToBLinear (P := P)).differentiableAt)
  have hgvalueAD : ∀ᶠ pd : P × ℝ in nhds 0,
      g (insertADa pd) = 0 := by
    filter_upwards [hvalueAD] with pd hzero
    have hmap : toB (insertADa pd) = insertAD pd := by
      dsimp only [toB, insertADa, insertAD]
      simp only [analyticFourLineAToBLinear_apply]
      dsimp only [fourLineAToB]
      congr 1
      ring
    change f (toB (insertADa pd)) = 0
    rw [hmap]
    exact hzero
  have hgvalueAC : ∀ᶠ pc : P × ℝ in nhds 0,
      g (insertACa pc) = 0 := by
    filter_upwards [hvalueAC] with pc hzero
    have hmap : toB (insertACa pc) = insertAC pc := by
      dsimp only [toB, insertACa, insertAC]
      simp only [analyticFourLineAToBLinear_apply]
      dsimp only [fourLineAToB]
      congr 1
      ring
    change f (toB (insertACa pc)) = 0
    rw [hmap]
    exact hzero
  let face : (P × ℝ) × ℝ → ℝ := fun q ↦ g (q, 0)
  have hfaceLinearAD : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ face ((pd.1, 0), pd.2) ((0, 1), 0) = 0 := by
    filter_upwards [hgFullAD, hgDiffAD] with pd hzero hgdiff
    change (fderiv ℝ (g ∘ fun q : (P × ℝ) × ℝ ↦
      (q, (0 : ℝ))) ((pd.1, 0), pd.2)) ((0, 1), 0) = 0
    rw [fderiv_comp ((pd.1, 0), pd.2) hgdiff (by fun_prop)]
    rw [hzero]
    simp
  have hfaceLinearAC : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ face ((pc.1, pc.2), 0) (0, 1) = 0 := by
    filter_upwards [hgFullAC, hgDiffAC] with pc hzero hgdiff
    change (fderiv ℝ (g ∘ fun q : (P × ℝ) × ℝ ↦
      (q, (0 : ℝ))) ((pc.1, pc.2), 0)) (0, 1) = 0
    rw [fderiv_comp ((pc.1, pc.2), 0) hgdiff (by fun_prop)]
    rw [hzero]
    simp
  have hgprimaryAD : ∀ᶠ pd : P × ℝ in nhds 0,
      fderiv ℝ g (insertADa pd) (0, 1) = 0 := by
    filter_upwards [hgFullAD] with pd hzero
    rw [hzero]
    simp
  have hgprimaryAC : ∀ᶠ pc : P × ℝ in nhds 0,
      fderiv ℝ g (insertACa pc) (0, 1) = 0 := by
    filter_upwards [hgFullAC] with pc hzero
    rw [hzero]
    simp
  obtain ⟨Aa, Ba, Ca, hAa, hBa, hCa, hdecA⟩ :=
    exists_analyticAt_normalCrossing_pair_sq_decomposition_of_face_axis_jets
      (P := P) hg
        (by simpa only [face, insertACa] using hgvalueAC)
        (by simpa only [face, insertACa] using hfaceLinearAC)
        (by simpa only [face, insertADa] using hgvalueAD)
        (by simpa only [face, insertADa] using hfaceLinearAD)
        (by simpa only [insertACa] using hgprimaryAC)
        (by simpa only [insertADa] using hgprimaryAD)
  let A : X → ℝ := Aa ∘ toA
  let B : X → ℝ := Ba ∘ toA
  let C : X → ℝ := Ca ∘ toA
  have hA : AnalyticAt ℝ A base := by
    have hout : AnalyticAt ℝ Aa (toA base) := by
      rw [htoAbase]
      simpa only [base] using hAa
    exact AnalyticAt.comp (f := toA) (g := Aa) hout htoA
  have hB : AnalyticAt ℝ B base := by
    have hout : AnalyticAt ℝ Ba (toA base) := by
      rw [htoAbase]
      simpa only [base] using hBa
    exact AnalyticAt.comp (f := toA) (g := Ba) hout htoA
  have hC : AnalyticAt ℝ C base := by
    have hout : AnalyticAt ℝ Ca (toA base) := by
      rw [htoAbase]
      simpa only [base] using hCa
    exact AnalyticAt.comp (f := toA) (g := Ca) hout htoA
  have htoAT : Tendsto toA (nhds base) (nhds base) := by
    have ht : Tendsto toA (nhds base) (nhds (toA base)) :=
      htoA.continuousAt.tendsto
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
        simpa only [toB, toA,
          analyticFourLineAToBLinear_apply,
          analyticFourLineBToALinear_apply] using
            (fourLineAToB_fourLineBToA (P := P) x)]
    rw [hginv] at hx
    change f x = _
    simpa only [A, B, C, Function.comp_apply, toA,
      analyticFourLineBToALinear_apply, fourLineBToA] using hx
  exact exists_analyticAt_fourLine_pair_sq_decomposition_of_zero_jets
    (P := P) (by simpa only [base] using hA)
      (by simpa only [base] using hB)
      (by simpa only [base] using hC)
      (by simpa only [base] using hdec)
      hvalueBD hlinearBD hvalueBC hlinearBC

end

end ProofProject

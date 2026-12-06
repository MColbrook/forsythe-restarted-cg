module

public import ProofProject.RankOnePairSquareDivision

@[expose] public section


/-!
# Direct square division for four diagonal lines

The fully tied positive six-node collision has, in three signed Morse-root
coordinates, the reduced fixed set

`x^2 = y^2 = z^2`.

After the linear change `a = x-y`, `b = x+y`, `c = y-z`, `d = y+z`, with
`b = a+c+d`, its two natural normal generators are `a*b` and `c*d`, while
the four fixed branches are the two axes of `c*d` in each of the faces
`a = 0` and `b = 0`.  This file proves the required ordinary-square
division by elementary finite-order Hadamard arguments.  No analytic local
ring or symbolic-power theorem is used.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 2400000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- If the value and last-coordinate derivative of a smooth germ vanish on
both axes of a crossing in the last-coordinate zero face, then the germ is
the sum of a last-coordinate square and one copy of the crossing equation.

Coordinates are `(((p,c),d),b)`.  This is the precise intermediate
division used in the four-line intersection argument. -/
theorem exists_contDiffAt_last_sq_add_crossing_decomposition_of_axis_jets
    {A : ((P × ℝ) × ℝ) × ℝ → ℝ} {p₀ : P}
    (hA : ContDiffAt ℝ 5 A (((p₀, 0), 0), 0))
    (hvalueD : ∀ᶠ pd in nhds (p₀, 0),
      A (((pd.1, 0), pd.2), 0) = 0)
    (hvalueC : ∀ᶠ pc in nhds (p₀, 0),
      A (((pc.1, pc.2), 0), 0) = 0)
    (hlastD : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ A (((pd.1, 0), pd.2), 0) (0, 1) = 0)
    (hlastC : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ A (((pc.1, pc.2), 0), 0) (0, 1) = 0) :
    ∃ Q E : ((P × ℝ) × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ 3 Q (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ 2 E (((p₀, 0), 0), 0) ∧
      ∀ᶠ x in nhds (((p₀, 0), 0), 0),
        A x = x.2 ^ 2 * Q x + (x.1.1.2 * x.1.2) * E x := by
  let Face := (P × ℝ) × ℝ
  let baseFace : Face := ((p₀, 0), 0)
  let base : Face × ℝ := (baseFace, 0)
  let A₀ : Face → ℝ := fun q ↦ A (q, 0)
  let D₀ : Face → ℝ := fun q ↦ fderiv ℝ A (q, 0) (0, 1)
  have hA₀ : ContDiffAt ℝ 5 A₀ baseFace := by
    have hinsert : ContDiffAt ℝ 5 (fun q : Face ↦ (q, (0 : ℝ))) baseFace := by
      fun_prop
    exact hA.comp baseFace hinsert
  obtain ⟨E₀, hE₀, hA₀factor⟩ :=
    exists_contDiffAt_crossing_factor_of_axis_values
      (P := P) (n := 3) hA₀
        (by simpa only [A₀] using hvalueC)
        (by simpa only [A₀] using hvalueD)
  have hD₀ : ContDiffAt ℝ 4 D₀ baseFace := by
    have hdf : ContDiffAt ℝ 4 (fderiv ℝ A) base := by
      exact hA.fderiv_right (m := 4) (by norm_num)
    let insert : Face → Face × ℝ := fun q ↦ (q, 0)
    have hinsert : ContDiff ℝ 4 insert := by
      dsimp only [insert]
      fun_prop
    have hdfInsert : ContDiffAt ℝ 4
        (fun q ↦ fderiv ℝ A (insert q)) baseFace := by
      have hout : ContDiffAt ℝ 4 (fderiv ℝ A) (insert baseFace) := by
        simpa only [insert, base, baseFace] using hdf
      exact hout.comp baseFace hinsert.contDiffAt
    have heval : ContDiff ℝ 4
        (fun T : (Face × ℝ →L[ℝ] ℝ) ↦ T (0, 1)) := by
      fun_prop
    exact heval.contDiffAt.comp baseFace hdfInsert
  obtain ⟨E₁, hE₁, hD₀factor⟩ :=
    exists_contDiffAt_crossing_factor_of_axis_values
      (P := P) (n := 2) hD₀
        (by simpa only [D₀] using hlastC)
        (by simpa only [D₀] using hlastD)
  let Q : Face × ℝ → ℝ :=
    parameterizedSecondOrderHadamardCoefficient A
  let E : Face × ℝ → ℝ := fun x ↦ E₀ x.1 + x.2 * E₁ x.1
  have hQ : ContDiffAt ℝ 3 Q base :=
    contDiffAt_parameterizedSecondOrderHadamardCoefficient hA
  have hE : ContDiffAt ℝ 2 E base := by
    dsimp only [E]
    have hfst : ContDiffAt ℝ 2 (fun x : Face × ℝ ↦ x.1) base := by
      fun_prop
    have hsnd : ContDiffAt ℝ 2 (fun x : Face × ℝ ↦ x.2) base := by
      fun_prop
    exact (hE₀.of_le (by norm_num)).comp base hfst |>.add
      (hsnd.mul (hE₁.comp base hfst))
  have hA2 : ContDiffAt ℝ 2 A base := hA.of_le (by norm_num)
  have hsmooth : ∀ᶠ z in nhds base, ContDiffAt ℝ 2 A z :=
    hA2.eventually (by simp)
  let line : ((Face × ℝ) × ℝ) → Face × ℝ := fun z ↦
    (z.1.1, z.2 * z.1.2)
  have hsegments : ∀ᶠ x in nhds base,
      ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 A (line (x, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont : ContinuousAt line (base, t) := by
      dsimp only [line]
      fun_prop
    have hlineBase : line (base, t) = base := by
      simp [line, base, baseFace]
    change Tendsto line (nhds (base, t)) (nhds (line (base, t))) at hcont
    rw [hlineBase] at hcont
    exact hcont hsmooth
  have hfstT : Tendsto (fun x : Face × ℝ ↦ x.1)
      (nhds base) (nhds baseFace) := by
    have h : ContinuousAt (fun x : Face × ℝ ↦ x.1) base := by
      fun_prop
    exact h.tendsto
  have hA₀factor' : ∀ᶠ x in nhds base,
      A₀ x.1 = (x.1.1.2 * x.1.2) * E₀ x.1 :=
    hfstT.eventually hA₀factor
  have hD₀factor' : ∀ᶠ x in nhds base,
      D₀ x.1 = (x.1.1.2 * x.1.2) * E₁ x.1 :=
    hfstT.eventually hD₀factor
  refine ⟨Q, E, hQ, hE, ?_⟩
  filter_upwards [hsegments, hA₀factor', hD₀factor'] with x hx hzero hlinear
  have hTaylor := map_add_smul_eq_secondOrderHadamard
    (f := A) (x := (x.1, (0 : ℝ))) (e := (0, 1)) (a := x.2)
    (by
      intro t ht
      simpa [line, smul_eq_mul] using hx t ht)
  have hxcoord : (x.1, (0 : ℝ)) + x.2 • (0, 1) = x := by
    ext <;> simp
  rw [hxcoord] at hTaylor
  change A x = x.2 ^ 2 * Q x + (x.1.1.2 * x.1.2) * E x
  rw [hTaylor]
  change A₀ x.1 + x.2 * D₀ x.1 +
      x.2 ^ 2 * Q x = _
  rw [hzero, hlinear]
  dsimp only [E]
  ring

/-- A smooth germ whose zero-last-coordinate face vanishes on both axes of
the crossing is a last-coordinate multiple plus a crossing multiple. -/
theorem exists_contDiffAt_last_add_crossing_decomposition_of_axis_values
    {g : ((P × ℝ) × ℝ) × ℝ → ℝ} {p₀ : P}
    (hg : ContDiffAt ℝ 2 g (((p₀, 0), 0), 0))
    (hvalueD : ∀ᶠ pd in nhds (p₀, 0),
      g (((pd.1, 0), pd.2), 0) = 0)
    (hvalueC : ∀ᶠ pc in nhds (p₀, 0),
      g (((pc.1, pc.2), 0), 0) = 0) :
    ∃ R S : ((P × ℝ) × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ 0 R (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ 0 S (((p₀, 0), 0), 0) ∧
      ∀ᶠ x in nhds (((p₀, 0), 0), 0),
        g x = x.2 * R x + (x.1.1.2 * x.1.2) * S x := by
  let Face := (P × ℝ) × ℝ
  let baseFace : Face := ((p₀, 0), 0)
  let base : Face × ℝ := (baseFace, 0)
  let g₀ : Face → ℝ := fun q ↦ g (q, 0)
  have hg₀ : ContDiffAt ℝ 2 g₀ baseFace := by
    have hinsert : ContDiffAt ℝ 2 (fun q : Face ↦ (q, (0 : ℝ))) baseFace := by
      fun_prop
    exact hg.comp baseFace hinsert
  obtain ⟨S₀, hS₀, hg₀factor⟩ :=
    exists_contDiffAt_crossing_factor_of_axis_values
      (P := P) (n := 0) hg₀
        (by simpa only [g₀] using hvalueC)
        (by simpa only [g₀] using hvalueD)
  let R : Face × ℝ → ℝ := parameterizedFirstOrderHadamardCoefficient g
  let S : Face × ℝ → ℝ := fun x ↦ S₀ x.1
  have hR : ContDiffAt ℝ 0 R base := by
    exact (contDiffAt_parameterizedFirstOrderHadamardCoefficient hg).of_le
      (by norm_num)
  have hS : ContDiffAt ℝ 0 S base := by
    exact hS₀.comp base (by fun_prop)
  have hTaylor : ∀ᶠ x in nhds base,
      g x = g (x.1, 0) + x.2 * R x := by
    simpa only [R, smul_eq_mul] using
      (eventually_parameterized_eq_face_add_smul_firstOrderHadamard
        (n := 1) hg)
  have hfstT : Tendsto (fun x : Face × ℝ ↦ x.1)
      (nhds base) (nhds baseFace) := by
    have h : ContinuousAt (fun x : Face × ℝ ↦ x.1) base := by
      fun_prop
    exact h.tendsto
  have hface : ∀ᶠ x in nhds base,
      g (x.1, 0) = (x.1.1.2 * x.1.2) * S x := by
    have h := hfstT.eventually hg₀factor
    simpa only [g₀, S] using h
  refine ⟨R, S, hR, hS, ?_⟩
  filter_upwards [hTaylor, hface] with x hx hface
  rw [hx, hface]
  ring

/-- Algebraic completion of the four-line intersection once the two
elementary Hadamard divisions have been obtained.

Here `a = b-c-d` and `t = c*d`.  The identities
`f = a²A + atB + t²C`, `A = b²Q + tE`, and
`aE+B = bR+tS` immediately put `f` in `(a*b,t)^2`. -/
theorem exists_contDiffAt_fourLine_pair_sq_decomposition_of_intermediate_data
    {f A B C E Q : ((P × ℝ) × ℝ) × ℝ → ℝ} {p₀ : P}
    (hB : ContDiffAt ℝ 2 B (((p₀, 0), 0), 0))
    (hC : ContDiffAt ℝ 0 C (((p₀, 0), 0), 0))
    (hE : ContDiffAt ℝ 2 E (((p₀, 0), 0), 0))
    (hQ : ContDiffAt ℝ 0 Q (((p₀, 0), 0), 0))
    (hf : ∀ᶠ x in nhds (((p₀, 0), 0), 0),
      f x = (x.2 - x.1.1.2 - x.1.2) ^ 2 * A x +
        (x.2 - x.1.1.2 - x.1.2) * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x)
    (hA : ∀ᶠ x in nhds (((p₀, 0), 0), 0),
      A x = x.2 ^ 2 * Q x + (x.1.1.2 * x.1.2) * E x)
    (hgD : ∀ᶠ pd in nhds (p₀, 0),
      ((0 : ℝ) - 0 - pd.2) * E (((pd.1, 0), pd.2), 0) +
        B (((pd.1, 0), pd.2), 0) = 0)
    (hgC : ∀ᶠ pc in nhds (p₀, 0),
      ((0 : ℝ) - pc.2 - 0) * E (((pc.1, pc.2), 0), 0) +
        B (((pc.1, pc.2), 0), 0) = 0) :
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
  let a : ((P × ℝ) × ℝ) × ℝ → ℝ := fun x ↦
    x.2 - x.1.1.2 - x.1.2
  let g : ((P × ℝ) × ℝ) × ℝ → ℝ := fun x ↦
    a x * E x + B x
  have hg : ContDiffAt ℝ 2 g (((p₀, 0), 0), 0) := by
    dsimp only [g, a]
    fun_prop
  obtain ⟨R, S, hR, hS, hgFactor⟩ :=
    exists_contDiffAt_last_add_crossing_decomposition_of_axis_values
      (P := P) hg
        (by simpa only [g, a] using hgD)
        (by simpa only [g, a] using hgC)
  let opposite : ((P × ℝ) × ℝ) × ℝ → ℝ := fun x ↦
    C x + a x * S x
  have hopposite : ContDiffAt ℝ 0 opposite (((p₀, 0), 0), 0) := by
    dsimp only [opposite, a]
    fun_prop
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
  change g x = x.2 * R x +
    (x.1.1.2 * x.1.2) * S x at hgx
  dsimp only [g] at hgx
  dsimp only [opposite]
  rw [hfx, hAx]
  have hB : B x = x.2 * R x +
      (x.1.1.2 * x.1.2) * S x - a x * E x := by
    linarith [hgx]
  rw [hB]
  ring

/-- Direct ordinary-square division from the coefficient data forced by
zero first jets on the second pair of branches.

The first four axis hypotheses say that `A` and its `b` derivative vanish
on `b=0, c*d=0`.  The last two identify the crossing-normal derivative of
`A` with `B`; after the first Hadamard division these identities say exactly
that `a*E+B` vanishes on those axes. -/
theorem exists_contDiffAt_fourLine_pair_sq_decomposition_of_coefficient_axis_data
    {f A B C : ((P × ℝ) × ℝ) × ℝ → ℝ} {p₀ : P}
    (hA : ContDiffAt ℝ 5 A (((p₀, 0), 0), 0))
    (hB : ContDiffAt ℝ 2 B (((p₀, 0), 0), 0))
    (hC : ContDiffAt ℝ 0 C (((p₀, 0), 0), 0))
    (hf : ∀ᶠ x in nhds (((p₀, 0), 0), 0),
      f x = (x.2 - x.1.1.2 - x.1.2) ^ 2 * A x +
        (x.2 - x.1.1.2 - x.1.2) * (x.1.1.2 * x.1.2) * B x +
        (x.1.1.2 * x.1.2) ^ 2 * C x)
    (hvalueD : ∀ᶠ pd in nhds (p₀, 0),
      A (((pd.1, 0), pd.2), 0) = 0)
    (hvalueC : ∀ᶠ pc in nhds (p₀, 0),
      A (((pc.1, pc.2), 0), 0) = 0)
    (hlastD : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ A (((pd.1, 0), pd.2), 0) (0, 1) = 0)
    (hlastC : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ A (((pc.1, pc.2), 0), 0) (0, 1) = 0)
    (hcrossD : ∀ᶠ pd in nhds (p₀, 0),
      fderiv ℝ A (((pd.1, 0), pd.2), 0) ((((0 : P), 1), 0), 0) =
        B (((pd.1, 0), pd.2), 0))
    (hcrossC : ∀ᶠ pc in nhds (p₀, 0),
      fderiv ℝ A (((pc.1, pc.2), 0), 0) ((((0 : P), 0), 1), 0) =
        B (((pc.1, pc.2), 0), 0)) :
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
  let base : ((P × ℝ) × ℝ) × ℝ := (((p₀, 0), 0), 0)
  obtain ⟨Q, E, hQ, hE, hAdec⟩ :=
    exists_contDiffAt_last_sq_add_crossing_decomposition_of_axis_jets
      (P := P) hA hvalueD hvalueC hlastD hlastC
  let rhsA : ((P × ℝ) × ℝ) × ℝ → ℝ := fun x ↦
    x.2 ^ 2 * Q x + (x.1.1.2 * x.1.2) * E x
  have hAeq : A =ᶠ[nhds base] rhsA := by
    filter_upwards [hAdec] with x hx
    simpa only [rhsA] using hx
  have hderivEq : fderiv ℝ A =ᶠ[nhds base] fderiv ℝ rhsA :=
    hAeq.fderiv
  have hQDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ Q x :=
    (hQ.eventually (by simp)).mono fun _ hx ↦
      hx.differentiableAt (by norm_num)
  have hEDiff : ∀ᶠ x in nhds base, DifferentiableAt ℝ E x :=
    (hE.eventually (by simp)).mono fun _ hx ↦
      hx.differentiableAt (by norm_num)
  let insertD : P × ℝ → ((P × ℝ) × ℝ) × ℝ := fun pd ↦
    (((pd.1, 0), pd.2), 0)
  let insertC : P × ℝ → ((P × ℝ) × ℝ) × ℝ := fun pc ↦
    (((pc.1, pc.2), 0), 0)
  have hinsertDT : Tendsto insertD (nhds (p₀, 0)) (nhds base) := by
    have h : ContinuousAt insertD (p₀, 0) := by
      dsimp only [insertD]
      fun_prop
    simpa only [insertD, base] using h.tendsto
  have hinsertCT : Tendsto insertC (nhds (p₀, 0)) (nhds base) := by
    have h : ContinuousAt insertC (p₀, 0) := by
      dsimp only [insertC]
      fun_prop
    simpa only [insertC, base] using h.tendsto
  have hgD : ∀ᶠ pd in nhds (p₀, 0),
      ((0 : ℝ) - 0 - pd.2) * E (insertD pd) + B (insertD pd) = 0 := by
    have hdeq := hinsertDT.eventually hderivEq
    have hqd := hinsertDT.eventually hQDiff
    have hed := hinsertDT.eventually hEDiff
    filter_upwards [hdeq, hqd, hed, hcrossD] with pd hdeq hqd hed hcross
    let eC : ((P × ℝ) × ℝ) × ℝ := (((0, 1), 0), 0)
    have hcoordB : DifferentiableAt ℝ
        (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.2 ^ 2) (insertD pd) := by
      fun_prop
    have hcoordT : DifferentiableAt ℝ
        (fun x : ((P × ℝ) × ℝ) × ℝ ↦
          x.1.1.2 * x.1.2) (insertD pd) := by
      fun_prop
    have hcoordBdir :
        fderiv ℝ
            (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.2 ^ 2)
            (insertD pd) eC = 0 := by
      have hb : HasFDerivAt
          (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.2)
          (ContinuousLinearMap.snd ℝ ((P × ℝ) × ℝ) ℝ)
          (insertD pd) := hasFDerivAt_snd
      rw [(hb.pow 2).fderiv]
      simp [insertD, eC]
    have hcoordTdir :
        fderiv ℝ
            (fun x : ((P × ℝ) × ℝ) × ℝ ↦
              x.1.1.2 * x.1.2)
            (insertD pd) eC = pd.2 := by
      have hc : HasFDerivAt
          (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.1.2)
          ((ContinuousLinearMap.snd ℝ P ℝ).comp
            ((ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).comp
              (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ)))
          (insertD pd) := by
        fun_prop
      have hd : HasFDerivAt
          (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.2)
          ((ContinuousLinearMap.snd ℝ (P × ℝ) ℝ).comp
            (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ))
          (insertD pd) := by
        fun_prop
      change (fderiv ℝ
        ((fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.1.2) *
          (fun x ↦ x.1.2)) (insertD pd)) eC = pd.2
      rw [(hc.mul hd).fderiv]
      simp [insertD, eC]
    have hcalc : fderiv ℝ rhsA (insertD pd) eC = pd.2 * E (insertD pd) := by
      change fderiv ℝ
        ((fun x ↦ x.2 ^ 2) * Q + (fun x ↦ x.1.1.2 * x.1.2) * E)
          (insertD pd) eC = _
      rw [fderiv_add (hcoordB.mul hqd) (hcoordT.mul hed),
        fderiv_mul hcoordB hqd, fderiv_mul hcoordT hed]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hcoordBdir, hcoordTdir]
      ring
    have heq := congrArg
      (fun L : ((((P × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) ↦ L eC) hdeq
    rw [hcalc] at heq
    change fderiv ℝ A (insertD pd) eC = B (insertD pd) at hcross
    change ((0 : ℝ) - 0 - pd.2) * E (insertD pd) + B (insertD pd) = 0
    rw [← hcross, heq]
    ring
  have hgC : ∀ᶠ pc in nhds (p₀, 0),
      ((0 : ℝ) - pc.2 - 0) * E (insertC pc) + B (insertC pc) = 0 := by
    have hdeq := hinsertCT.eventually hderivEq
    have hqd := hinsertCT.eventually hQDiff
    have hed := hinsertCT.eventually hEDiff
    filter_upwards [hdeq, hqd, hed, hcrossC] with pc hdeq hqd hed hcross
    let eD : ((P × ℝ) × ℝ) × ℝ := (((0, 0), 1), 0)
    have hcoordB : DifferentiableAt ℝ
        (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.2 ^ 2) (insertC pc) := by
      fun_prop
    have hcoordT : DifferentiableAt ℝ
        (fun x : ((P × ℝ) × ℝ) × ℝ ↦
          x.1.1.2 * x.1.2) (insertC pc) := by
      fun_prop
    have hcoordBdir :
        fderiv ℝ
            (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.2 ^ 2)
            (insertC pc) eD = 0 := by
      have hb : HasFDerivAt
          (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.2)
          (ContinuousLinearMap.snd ℝ ((P × ℝ) × ℝ) ℝ)
          (insertC pc) := hasFDerivAt_snd
      rw [(hb.pow 2).fderiv]
      simp [insertC, eD]
    have hcoordTdir :
        fderiv ℝ
            (fun x : ((P × ℝ) × ℝ) × ℝ ↦
              x.1.1.2 * x.1.2)
            (insertC pc) eD = pc.2 := by
      have hc : HasFDerivAt
          (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.1.2)
          ((ContinuousLinearMap.snd ℝ P ℝ).comp
            ((ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).comp
              (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ)))
          (insertC pc) := by
        fun_prop
      have hd : HasFDerivAt
          (fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.2)
          ((ContinuousLinearMap.snd ℝ (P × ℝ) ℝ).comp
            (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ))
          (insertC pc) := by
        fun_prop
      change (fderiv ℝ
        ((fun x : ((P × ℝ) × ℝ) × ℝ ↦ x.1.1.2) *
          (fun x ↦ x.1.2)) (insertC pc)) eD = pc.2
      rw [(hc.mul hd).fderiv]
      simp [insertC, eD]
    have hcalc : fderiv ℝ rhsA (insertC pc) eD = pc.2 * E (insertC pc) := by
      change fderiv ℝ
        ((fun x ↦ x.2 ^ 2) * Q + (fun x ↦ x.1.1.2 * x.1.2) * E)
          (insertC pc) eD = _
      rw [fderiv_add (hcoordB.mul hqd) (hcoordT.mul hed),
        fderiv_mul hcoordB hqd, fderiv_mul hcoordT hed]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hcoordBdir, hcoordTdir]
      ring
    have heq := congrArg
      (fun L : ((((P × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) ↦ L eD) hdeq
    rw [hcalc] at heq
    change fderiv ℝ A (insertC pc) eD = B (insertC pc) at hcross
    change ((0 : ℝ) - pc.2 - 0) * E (insertC pc) + B (insertC pc) = 0
    rw [← hcross, heq]
    ring
  exact exists_contDiffAt_fourLine_pair_sq_decomposition_of_intermediate_data
    (P := P) hB hC hE (hQ.of_le (by norm_num)) hf hAdec
      (by simpa only [insertD] using hgD)
      (by simpa only [insertC] using hgC)

end

end ProofProject

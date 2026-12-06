module

public import ProofProject.OneStepDegreeElevationRootPersistence

@[expose] public section


/-!
# Joint parameter/root persistence for one-step elevation

The fixed-polynomial continuation in
`OneStepDegreeElevationRootPersistence` is enough to construct a successor at
one parameter value. degree elevation needs more: the old sheet roots must continue
analytically in both the scalar family parameter `q` and the inverse distant
scale `epsilon = 1 / R`. This file supplies exactly that bounded-root bridge.

Rather than ask that a map into the infinite-dimensional polynomial type be
analytic, the hypotheses are stated on the two evaluation maps `(q,t) ↦
P_q(t)` and `(q,t) ↦ Q_q(t)`. These are the quantities used by the sheet
equation and are directly available for the explicit scalar families.
-/

namespace ProofProject

noncomputable section

open Filter

/-- The normalized elevated sheet residual with a scalar family
parameter. The implicit variable is the last coordinate; `(q, epsilon)` is
the parameter passed to the analytic implicit-function theorem. -/
def oneStepParametricElevationSheetResidual
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet : ℝ)
    (qet : (ℝ × ℝ) × ℝ) : ℝ :=
  let q := qet.1.1
  let epsilon := qet.1.2
  let t := qet.2
  (1 - epsilon * t) *
      (1 - epsilon / (1 + epsilon) * t) *
      evalP (q, t) * evalQ (q, t) - sheet * C0

theorem oneStepParametricElevationSheetResidual_zero
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q t : ℝ) :
    oneStepParametricElevationSheetResidual evalP evalQ C0 sheet
        ((q, 0), t) =
      evalP (q, t) * evalQ (q, t) - sheet * C0 := by
  simp [oneStepParametricElevationSheetResidual]

theorem oneStepParametricElevationSheetResidual_analyticAt
    {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q x : ℝ}
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x)) :
    AnalyticAt ℝ
      (oneStepParametricElevationSheetResidual evalP evalQ C0 sheet)
      ((q, 0), x) := by
  have hparameter : AnalyticAt ℝ
      (fun qet : (ℝ × ℝ) × ℝ ↦ qet.1) ((q, 0), x) :=
    analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun qet : (ℝ × ℝ) × ℝ ↦ qet.1.1) ((q, 0), x) :=
    analyticAt_fst.comp hparameter
  have hepsilon : AnalyticAt ℝ
      (fun qet : (ℝ × ℝ) × ℝ ↦ qet.1.2) ((q, 0), x) :=
    analyticAt_snd.comp hparameter
  have ht : AnalyticAt ℝ
      (fun qet : (ℝ × ℝ) × ℝ ↦ qet.2) ((q, 0), x) :=
    analyticAt_snd
  have hqt : AnalyticAt ℝ
      (fun qet : (ℝ × ℝ) × ℝ ↦ (qet.1.1, qet.2)) ((q, 0), x) :=
    hq.prod ht
  have honePlus : (1 : ℝ) + (0 : ℝ) ≠ 0 := by norm_num
  have hratio : AnalyticAt ℝ
      (fun qet : (ℝ × ℝ) × ℝ ↦ qet.1.2 / (1 + qet.1.2))
      ((q, 0), x) :=
    hepsilon.div (analyticAt_const.add hepsilon) honePlus
  have hP' : AnalyticAt ℝ
      (fun qet : (ℝ × ℝ) × ℝ ↦ evalP (qet.1.1, qet.2))
      ((q, 0), x) := by
    change AnalyticAt ℝ
      (evalP ∘ fun qet : (ℝ × ℝ) × ℝ ↦ (qet.1.1, qet.2))
      ((q, 0), x)
    exact hP.comp_of_eq hqt rfl
  have hQ' : AnalyticAt ℝ
      (fun qet : (ℝ × ℝ) × ℝ ↦ evalQ (qet.1.1, qet.2))
      ((q, 0), x) := by
    change AnalyticAt ℝ
      (evalQ ∘ fun qet : (ℝ × ℝ) × ℝ ↦ (qet.1.1, qet.2))
      ((q, 0), x)
    exact hQ.comp_of_eq hqt rfl
  unfold oneStepParametricElevationSheetResidual
  exact (((analyticAt_const.sub (hepsilon.mul ht)).mul
    (analyticAt_const.sub (hratio.mul ht))).mul hP').mul hQ'
      |>.sub analyticAt_const

theorem oneStepParametricElevationSheetResidual_partial_isInvertible
    {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q x : ℝ}
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    (fderiv ℝ
        (oneStepParametricElevationSheetResidual evalP evalQ C0 sheet)
        ((q, 0), x) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  let hf := oneStepParametricElevationSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  apply realContinuousLinearMap_isInvertible_of_apply_one_ne_zero
  rw [AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice hf]
  simpa [oneStepParametricElevationSheetResidual] using hsimple

/-- The canonical bounded old-root continuation, jointly parameterized by
`(q, epsilon)`. -/
def oneStepParametricElevationRootBranch
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q x : ℝ)
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    ℝ × ℝ → ℝ :=
  let hf := oneStepParametricElevationSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  hf.hasStrictFDerivAt.implicitFunctionOfProdDomain
    (oneStepParametricElevationSheetResidual_partial_isInvertible
      (C0 := C0) (sheet := sheet) hP hQ hsimple)

theorem oneStepParametricElevationRootBranch_analyticAt
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q x : ℝ)
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    AnalyticAt ℝ
      (oneStepParametricElevationRootBranch
        evalP evalQ C0 sheet q x hP hQ hsimple) (q, 0) := by
  let hf := oneStepParametricElevationSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  simpa [oneStepParametricElevationRootBranch, hf] using
    AnalyticAt.implicitFunctionOfProdDomain hf
      (oneStepParametricElevationSheetResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hP hQ hsimple)

theorem oneStepParametricElevationRootBranch_tendsto
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q x : ℝ)
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    Tendsto
      (oneStepParametricElevationRootBranch
        evalP evalQ C0 sheet q x hP hQ hsimple)
      (nhds (q, 0)) (nhds x) := by
  let hf := oneStepParametricElevationSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  simpa [oneStepParametricElevationRootBranch, hf] using
    hf.hasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
      (oneStepParametricElevationSheetResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hP hQ hsimple)

@[simp]
theorem oneStepParametricElevationRootBranch_base
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q x : ℝ)
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    oneStepParametricElevationRootBranch
      evalP evalQ C0 sheet q x hP hQ hsimple (q, 0) = x := by
  exact eq_of_tendsto_nhds
    (oneStepParametricElevationRootBranch_tendsto
      evalP evalQ C0 sheet q x hP hQ hsimple)

/-- The selected joint branch solves the elevated sheet equation on
a neighbourhood of the old parameter and infinite-distance limit. -/
theorem oneStepParametricElevationRootBranch_eventually_eq_zero
    {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q x : ℝ}
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hroot : evalP (q, x) * evalQ (q, x) = sheet * C0)
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    ∀ᶠ qe in nhds (q, 0),
      oneStepParametricElevationSheetResidual evalP evalQ C0 sheet
        (qe, oneStepParametricElevationRootBranch
          evalP evalQ C0 sheet q x hP hQ hsimple qe) = 0 := by
  let hf := oneStepParametricElevationSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  have heq :=
    hf.hasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain
      (oneStepParametricElevationSheetResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hP hQ hsimple)
  have hbase :
      oneStepParametricElevationSheetResidual evalP evalQ C0 sheet
        ((q, 0), x) = 0 := by
    rw [oneStepParametricElevationSheetResidual_zero, hroot, sub_self]
  simpa [oneStepParametricElevationRootBranch, hf, hbase] using heq

/-- Local uniqueness on the zero-elevation slice.  Any continuous old-root
curve through `x` which solves the unelevated sheet equation agrees, as a
germ in `q`, with the canonical joint `(q, epsilon)` implicit branch at
`epsilon = 0`. -/
theorem oneStepParametricElevationRootBranch_zeroSlice_eventuallyEq
    {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q x : ℝ}
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hroot : evalP (q, x) * evalQ (q, x) = sheet * C0)
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0)
    (oldRoot : ℝ → ℝ)
    (holdRoot : Tendsto oldRoot (nhds q) (nhds x))
    (holdEquation : ∀ᶠ q' in nhds q,
      evalP (q', oldRoot q') * evalQ (q', oldRoot q') = sheet * C0) :
    (fun q' ↦ oneStepParametricElevationRootBranch
        evalP evalQ C0 sheet q x hP hQ hsimple (q', 0)) =ᶠ[nhds q]
      oldRoot := by
  let hf := oneStepParametricElevationSheetResidual_analyticAt
    (C0 := C0) (sheet := sheet) hP hQ
  let branch := oneStepParametricElevationRootBranch
    evalP evalQ C0 sheet q x hP hQ hsimple
  have hparameter : Tendsto (fun q' : ℝ ↦ (q', (0 : ℝ)))
      (nhds q) (nhds (q, 0)) :=
    continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  have hgraph : Tendsto (fun q' : ℝ ↦ ((q', (0 : ℝ)), oldRoot q'))
      (nhds q) (nhds ((q, 0), x)) :=
    hparameter.prodMk_nhds holdRoot
  have hiff := hgraph.eventually
    (hf.hasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain
      (oneStepParametricElevationSheetResidual_partial_isInvertible
        (C0 := C0) (sheet := sheet) hP hQ hsimple))
  have hbase : oneStepParametricElevationSheetResidual
      evalP evalQ C0 sheet ((q, 0), x) = 0 := by
    rw [oneStepParametricElevationSheetResidual_zero, hroot, sub_self]
  filter_upwards [hiff, holdEquation] with q' hlocal hsolve
  have hpoint : oneStepParametricElevationSheetResidual
      evalP evalQ C0 sheet ((q', 0), oldRoot q') = 0 := by
    rw [oneStepParametricElevationSheetResidual_zero, hsolve, sub_self]
  have hselected := hlocal.mp (hpoint.trans hbase.symm)
  simpa [branch, oneStepParametricElevationRootBranch, hf] using hselected

/-- For every sufficiently small fixed elevation scale, the continued root
is still analytic in `q` at the old parameter.  This is the regularity
needed to differentiate the elevated weights and kernels along the Hopf
family. -/
theorem oneStepParametricElevationRootBranch_eventually_analyticAt_q
    (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q x : ℝ)
    (hP : AnalyticAt ℝ evalP (q, x))
    (hQ : AnalyticAt ℝ evalQ (q, x))
    (hsimple : deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) x ≠ 0) :
    ∀ᶠ epsilon in nhds 0,
      AnalyticAt ℝ
        (fun q' ↦ oneStepParametricElevationRootBranch
          evalP evalQ C0 sheet q x hP hQ hsimple (q', epsilon)) q := by
  let branch := oneStepParametricElevationRootBranch
    evalP evalQ C0 sheet q x hP hQ hsimple
  have hbranch : AnalyticAt ℝ branch (q, 0) :=
    oneStepParametricElevationRootBranch_analyticAt
      evalP evalQ C0 sheet q x hP hQ hsimple
  have hcurve : Tendsto (fun epsilon : ℝ ↦ (q, epsilon))
      (nhds 0) (nhds (q, 0)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  filter_upwards [hbranch.eventually_analyticAt.filter_mono hcurve] with
      epsilon hepsilon
  have hslice : AnalyticAt ℝ (fun q' : ℝ ↦ (q', epsilon)) q :=
    analyticAt_id.prod analyticAt_const
  exact hepsilon.comp_of_eq hslice rfl

/-! ## Finite labelled bounded sheets -/

/-- Simultaneous joint continuation of a finite labelled collection of old
sheet roots. -/
def oneStepParametricElevationOldRootFamily
    {n : ℕ} (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q : ℝ)
    (root : Fin n → ℝ)
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0)
    (qe : ℝ × ℝ) (i : Fin n) : ℝ :=
  oneStepParametricElevationRootBranch evalP evalQ C0 sheet q
    (root i) (hP i) (hQ i) (hsimple i) qe

theorem oneStepParametricElevationOldRootFamily_analyticAt
    {n : ℕ} (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q : ℝ)
    (root : Fin n → ℝ)
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0) :
    AnalyticAt ℝ
      (oneStepParametricElevationOldRootFamily
        evalP evalQ C0 sheet q root hP hQ hsimple) (q, 0) := by
  apply AnalyticAt.pi
  intro i
  exact oneStepParametricElevationRootBranch_analyticAt
    evalP evalQ C0 sheet q (root i) (hP i) (hQ i) (hsimple i)

theorem oneStepParametricElevationOldRootFamily_tendsto
    {n : ℕ} (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q : ℝ)
    (root : Fin n → ℝ)
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0) :
    Tendsto
      (oneStepParametricElevationOldRootFamily
        evalP evalQ C0 sheet q root hP hQ hsimple)
      (nhds (q, 0)) (nhds root) := by
  have hc := (oneStepParametricElevationOldRootFamily_analyticAt
    evalP evalQ C0 sheet q root hP hQ hsimple).continuousAt
  have hbase : oneStepParametricElevationOldRootFamily
      evalP evalQ C0 sheet q root hP hQ hsimple (q, 0) = root := by
    funext i
    exact oneStepParametricElevationRootBranch_base
      evalP evalQ C0 sheet q (root i) (hP i) (hQ i) (hsimple i)
  change Tendsto
    (oneStepParametricElevationOldRootFamily
      evalP evalQ C0 sheet q root hP hQ hsimple)
    (nhds (q, 0))
    (nhds (oneStepParametricElevationOldRootFamily
      evalP evalQ C0 sheet q root hP hQ hsimple (q, 0))) at hc
  rw [hbase] at hc
  exact hc

@[simp]
theorem oneStepParametricElevationOldRootFamily_base
    {n : ℕ} (evalP evalQ : ℝ × ℝ → ℝ) (C0 sheet q : ℝ)
    (root : Fin n → ℝ)
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0) :
    oneStepParametricElevationOldRootFamily
      evalP evalQ C0 sheet q root hP hQ hsimple (q, 0) = root := by
  funext i
  exact oneStepParametricElevationRootBranch_base
    evalP evalQ C0 sheet q (root i) (hP i) (hQ i) (hsimple i)

/-- All labelled branches solve their elevated sheet equations on one common
neighbourhood.  Finiteness of the label type is what makes this uniform. -/
theorem oneStepParametricElevationOldRootFamily_eventually_eq_zero
    {n : ℕ} {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q : ℝ}
    {root : Fin n → ℝ}
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hroot : ∀ i,
      evalP (q, root i) * evalQ (q, root i) = sheet * C0)
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0) :
    ∀ᶠ qe in nhds (q, 0), ∀ i,
      oneStepParametricElevationSheetResidual evalP evalQ C0 sheet
        (qe, oneStepParametricElevationOldRootFamily
          evalP evalQ C0 sheet q root hP hQ hsimple qe i) = 0 := by
  rw [Filter.eventually_all]
  intro i
  exact oneStepParametricElevationRootBranch_eventually_eq_zero
    (hP i) (hQ i) (hroot i) (hsimple i)

/-- Distinct old labels stay distinct jointly in `(q, epsilon)`. -/
theorem oneStepParametricElevationOldRootFamily_eventually_injective
    {n : ℕ} {evalP evalQ : ℝ × ℝ → ℝ} {C0 sheet q : ℝ}
    {root : Fin n → ℝ}
    (hP : ∀ i, AnalyticAt ℝ evalP (q, root i))
    (hQ : ∀ i, AnalyticAt ℝ evalQ (q, root i))
    (hsimple : ∀ i,
      deriv (fun t ↦ evalP (q, t) * evalQ (q, t)) (root i) ≠ 0)
    (hrootInjective : Function.Injective root) :
    ∀ᶠ qe in nhds (q, 0),
      Function.Injective (oneStepParametricElevationOldRootFamily
        evalP evalQ C0 sheet q root hP hQ hsimple qe) := by
  suffices ∀ᶠ qe in nhds (q, 0), ∀ i j,
      oneStepParametricElevationOldRootFamily
          evalP evalQ C0 sheet q root hP hQ hsimple qe i =
        oneStepParametricElevationOldRootFamily
          evalP evalQ C0 sheet q root hP hQ hsimple qe j → i = j by
    simpa only [Function.Injective] using this
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : i = j
  · filter_upwards [] with qe
    intro _
    exact hij
  · have hrootNe : root i ≠ root j := hrootInjective.ne hij
    rcases lt_or_gt_of_ne hrootNe with hlt | hlt
    · have heventual :=
        (oneStepParametricElevationRootBranch_tendsto evalP evalQ C0 sheet q
          (root i) (hP i) (hQ i) (hsimple i)).eventually_lt
        (oneStepParametricElevationRootBranch_tendsto evalP evalQ C0 sheet q
          (root j) (hP j) (hQ j) (hsimple j)) hlt
      filter_upwards [heventual] with qe hepsilon
      intro heq
      exact (ne_of_lt hepsilon heq).elim
    · have heventual :=
        (oneStepParametricElevationRootBranch_tendsto evalP evalQ C0 sheet q
          (root j) (hP j) (hQ j) (hsimple j)).eventually_lt
        (oneStepParametricElevationRootBranch_tendsto evalP evalQ C0 sheet q
          (root i) (hP i) (hQ i) (hsimple i)) hlt
      filter_upwards [heventual] with qe hepsilon
      intro heq
      exact (ne_of_lt hepsilon heq.symm).elim

end

end ProofProject

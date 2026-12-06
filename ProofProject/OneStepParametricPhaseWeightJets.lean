module

public import ProofProject.OneStepParametricRootPersistence
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section


/-!
# Analytic bounded phase weights and their jets

degree elevation needs more than continuity of the elevated roots. After cancelling
the common distant factor, each bounded phase weight is an algebraic function
of the continued core roots and the partner phase evaluation. This file
proves that this function is jointly analytic in `(q,a,epsilon)` and records
the resulting convergence of every finite Fréchet jet as `epsilon → 0`.

The theorem is about the bounded weights only. The new far
atom has a different scale and is handled by the separate far-root
asymptotics.
-/

namespace ProofProject

noncomputable section

open Filter

/-- A bounded continued phase weight after cancelling the common distant
linear factor.  `evalPartner` is `Q_q` in the `P` phase and `P_q` in the
`Q` phase. -/
def oneStepParametricContinuedPhaseWeight
    {n : ℕ} (evalPartner : ℝ × ℝ → ℝ)
    (rootFamily : ℝ × ℝ → Fin n → ℝ) (i : Fin n)
    (qae : (ℝ × ℝ) × ℝ) : ℝ :=
  let q := qae.1.1
  let a := qae.1.2
  let epsilon := qae.2
  let root := rootFamily (q, epsilon)
  (root i - a) * evalPartner (q, root i) *
    Lagrange.nodalWeight Finset.univ root i

theorem oneStepParametricContinuedPhaseWeight_base
    {n : ℕ} (evalPartner : ℝ × ℝ → ℝ)
    (rootFamily : ℝ × ℝ → Fin n → ℝ) (root : Fin n → ℝ)
    (q a : ℝ) (hrootBase : rootFamily (q, 0) = root) (i : Fin n) :
    oneStepParametricContinuedPhaseWeight evalPartner rootFamily i
        ((q, a), 0) =
      (root i - a) * evalPartner (q, root i) *
        Lagrange.nodalWeight Finset.univ root i := by
  simp [oneStepParametricContinuedPhaseWeight, hrootBase]

/-- Joint analyticity of one bounded phase weight.  Injectivity is needed
only at the base core nodes, to keep the nodal denominators nonzero. -/
theorem oneStepParametricContinuedPhaseWeight_analyticAt
    {n : ℕ} {evalPartner : ℝ × ℝ → ℝ}
    {rootFamily : ℝ × ℝ → Fin n → ℝ} {root : Fin n → ℝ}
    {q a : ℝ} (i : Fin n)
    (hrootFamily : AnalyticAt ℝ rootFamily (q, 0))
    (hrootBase : rootFamily (q, 0) = root)
    (hrootInjective : Function.Injective root)
    (hpartner : AnalyticAt ℝ evalPartner (q, root i)) :
    AnalyticAt ℝ
      (oneStepParametricContinuedPhaseWeight evalPartner rootFamily i)
      ((q, a), 0) := by
  let base : (ℝ × ℝ) × ℝ := ((q, a), 0)
  have hqa : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1) base := analyticAt_fst
  have hq : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.1) base :=
    analyticAt_fst.comp hqa
  have ha : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.1.2) base :=
    analyticAt_snd.comp hqa
  have hepsilon : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ qae.2) base := analyticAt_snd
  have hqe : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base :=
    hq.prod hepsilon
  have hrootVector : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        rootFamily (qae.1.1, qae.2)) base := by
    change AnalyticAt ℝ
      (rootFamily ∘ fun qae : (ℝ × ℝ) × ℝ ↦ (qae.1.1, qae.2)) base
    exact hrootFamily.comp_of_eq hqe rfl
  have hroot (j : Fin n) : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        rootFamily (qae.1.1, qae.2) j) base := by
    have hproj : AnalyticAt ℝ (fun v : Fin n → ℝ ↦ v j)
        (rootFamily (q, 0)) :=
      ((ContinuousLinearMap.proj (R := ℝ) j) :
        (Fin n → ℝ) →L[ℝ] ℝ).analyticAt _
    change AnalyticAt ℝ
      ((fun v : Fin n → ℝ ↦ v j) ∘
        fun qae : (ℝ × ℝ) × ℝ ↦
          rootFamily (qae.1.1, qae.2)) base
    exact hproj.comp_of_eq hrootVector rfl
  have hpartnerPair : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        (qae.1.1, rootFamily (qae.1.1, qae.2) i)) base :=
    hq.prod (hroot i)
  have hpartner' : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        evalPartner
          (qae.1.1, rootFamily (qae.1.1, qae.2) i)) base := by
    change AnalyticAt ℝ
      (evalPartner ∘ fun qae : (ℝ × ℝ) × ℝ ↦
        (qae.1.1, rootFamily (qae.1.1, qae.2) i)) base
    apply hpartner.comp_of_eq hpartnerPair
    simp only [base]
    rw [hrootBase]
  have hnodal : AnalyticAt ℝ
      (fun qae : (ℝ × ℝ) × ℝ ↦
        Lagrange.nodalWeight Finset.univ
          (rootFamily (qae.1.1, qae.2)) i) base := by
    unfold Lagrange.nodalWeight
    apply Finset.analyticAt_fun_prod
    intro j hj
    have hij : i ≠ j := by
      exact (Finset.mem_erase.mp hj).1.symm
    have hgap : root i - root j ≠ 0 :=
      sub_ne_zero.mpr (hrootInjective.ne hij)
    apply ((hroot i).sub (hroot j)).inv
    change rootFamily (q, 0) i - rootFamily (q, 0) j ≠ 0
    rw [hrootBase]
    exact hgap
  unfold oneStepParametricContinuedPhaseWeight
  exact (((hroot i).sub ha).mul hpartner').mul hnodal

/-- Joint analyticity makes every finite Fréchet jet of a bounded weight
continuous in the elevation scale.  The cases `k = 0,1,2` are precisely the
pointwise `C²(q,a)` convergence required before the compact-uniform upgrade
used in the kernel lemma. -/
theorem oneStepParametricContinuedPhaseWeight_iteratedFDeriv_tendsto
    {n : ℕ} {evalPartner : ℝ × ℝ → ℝ}
    {rootFamily : ℝ × ℝ → Fin n → ℝ} {root : Fin n → ℝ}
    {q a : ℝ} (i : Fin n)
    (hrootFamily : AnalyticAt ℝ rootFamily (q, 0))
    (hrootBase : rootFamily (q, 0) = root)
    (hrootInjective : Function.Injective root)
    (hpartner : AnalyticAt ℝ evalPartner (q, root i)) (k : ℕ) :
    Tendsto
      (fun epsilon ↦ iteratedFDeriv ℝ k
        (oneStepParametricContinuedPhaseWeight evalPartner rootFamily i)
        ((q, a), epsilon))
      (nhds 0)
      (nhds (iteratedFDeriv ℝ k
        (oneStepParametricContinuedPhaseWeight evalPartner rootFamily i)
        ((q, a), 0))) := by
  have hanalytic := oneStepParametricContinuedPhaseWeight_analyticAt
    (a := a) i hrootFamily hrootBase hrootInjective hpartner
  have hjet : ContinuousAt
      (iteratedFDeriv ℝ k
        (oneStepParametricContinuedPhaseWeight evalPartner rootFamily i))
      ((q, a), 0) :=
    hanalytic.contDiffAt.continuousAt_iteratedFDeriv le_top
  exact hjet.tendsto.comp
    (continuousAt_const.prodMk continuousAt_id).tendsto

end

end ProofProject

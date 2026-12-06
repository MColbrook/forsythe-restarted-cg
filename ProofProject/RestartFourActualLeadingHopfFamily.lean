module

public import ProofProject.RestartFourAnalyticHopfFamilySeed
public import ProofProject.RestartFourLeadingRegularity

@[expose] public section


/-!
# The restart-four leading Hopf family with its quadratic coefficients

The exact leading field contains analytic coefficients `beta` and
`qTwo` multiplying `u ^ 2`. The source allows these coefficients to vary
with the external parameter as well as the scalar state coordinate. This
module retains that dependence and packages the resulting family as an
`AnalyticVisibleHopfFamilySeed`.

The specified certificate does not choose particular functions `beta` and
`qTwo`. Consequently the declarations below quantify over jointly analytic
coefficient functions. Parameter-independent coefficients are included as
a special case.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- The leading family, with both quadratic coefficient fields
allowed to depend analytically on `(q,a)`. -/
def restartFourLeadingFamilyWithQuadratic
    (d : RestartFourAlgebraicData)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (qz : ℝ × (Fin 7 → ℝ)) : Fin 7 → ℝ :=
  restartFourLeadingField d
    (fun a ↦ beta (qz.1, a))
    (fun a j ↦ qTwo (qz.1, a) j)
    qz.1 qz.2

/-- Joint analyticity of the specified nonquadratic family and of the two quadratic coefficient fields gives joint analyticity of the complete leading
family at the selected Hopf equilibrium. -/
theorem restartFourLeadingFamilyWithQuadratic_analyticAt
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {beta : ℝ × ℝ → ℝ}
    {qTwo : ℝ × ℝ → Fin 3 → ℝ}
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    AnalyticAt ℝ (restartFourLeadingFamilyWithQuadratic d beta qTwo)
      (d.qStar, restartFourLeadingEquilibrium d d.qStar) := by
  let p : ℝ × (Fin 7 → ℝ) :=
    (d.qStar, restartFourLeadingEquilibrium d d.qStar)
  have hzero := restartFourLeadingFamily_analyticAt hd
  have hzeroCoord (i : Fin 7) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ restartFourLeadingFamily d qz i) p := by
    let proj : (Fin 7 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ restartFourLeadingFamily d) p
    exact (proj.analyticAt (restartFourLeadingFamily d p)).comp
      (f := restartFourLeadingFamily d) (by simpa only [p] using hzero)
  have hq : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.1) p := analyticAt_fst
  have hcoord (i : Fin 7) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ qz.2 i) p := by
    let proj : (Fin 7 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) i
    change AnalyticAt ℝ (proj ∘ Prod.snd) p
    exact (proj.analyticAt p.2).comp analyticAt_snd
  have hqa : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.1, qz.2 0)) p :=
    hq.prod (hcoord 0)
  have hb : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ beta (qz.1, qz.2 0)) p := by
    change AnalyticAt ℝ
      (beta ∘ fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.1, qz.2 0)) p
    exact hbeta.comp_of_eq hqa (by
      simp [p, restartFourLeadingEquilibrium])
  have hqt (j : Fin 3) : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ qTwo (qz.1, qz.2 0) j) p := by
    change AnalyticAt ℝ
      ((fun qa ↦ qTwo qa j) ∘
        fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.1, qz.2 0)) p
    exact (hqTwo j).comp_of_eq hqa (by
      simp [p, restartFourLeadingEquilibrium])
  have huSq : AnalyticAt ℝ
      (fun qz : ℝ × (Fin 7 → ℝ) ↦ (qz.2 1) ^ 2) p :=
    (hcoord 1).pow 2
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · simpa [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField] using hzeroCoord 0
  · apply ((hzeroCoord 1).add (hb.mul huSq)).congr
    filter_upwards [] with qz
    simp [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    ring
  · apply ((hzeroCoord 2).add ((hqt 0).mul huSq)).congr
    filter_upwards [] with qz
    simp [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    ring
  · apply ((hzeroCoord 3).add ((hqt 1).mul huSq)).congr
    filter_upwards [] with qz
    simp [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    ring
  · apply ((hzeroCoord 4).add ((hqt 2).mul huSq)).congr
    filter_upwards [] with qz
    simp [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField,
      Fin.sum_univ_two]
    ring
  · simpa [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField] using hzeroCoord 5
  · simpa [restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField] using hzeroCoord 6

/-- The complete leading family has the same critical equilibrium curve
as the zero-quadratic auxiliary family. -/
theorem restartFourLeadingFamilyWithQuadratic_eventually_equilibrium_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ) :
    ∀ᶠ q in nhds d.qStar,
      restartFourLeadingFamilyWithQuadratic d beta qTwo
        (q, restartFourLeadingEquilibrium d q) = 0 := by
  have hd' := hd
  rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
    _hamplitudeAnalytic, _htangentAnalytic, hall, _hqStar,
    _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
    _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
  filter_upwards [restartFour_eventually_parameter_mem hd'] with q hq
  obtain ⟨_hminus, _hplus, _hfactor, _halphaMem, hcritical,
    _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
    _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
    _hderivLower, _hderivUpper⟩ := hall q hq
  simpa only [restartFourLeadingFamilyWithQuadratic] using
    (restartFourLeadingField_equilibrium
      (beta := fun a ↦ beta (q, a))
      (qTwo := fun a j ↦ qTwo (q, a) j) hcritical)

/-- The family with arbitrary jointly analytic quadratic coefficients,
packaged for the centered/global Hopf construction. -/
def restartFourAnalyticVisibleHopfFamilySeedWithQuadratic
    (d : RestartFourAlgebraicData)
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin 3 → ℝ)
    (hbeta : AnalyticAt ℝ beta (d.qStar, d.alpha d.qStar))
    (hqTwo : ∀ j : Fin 3,
      AnalyticAt ℝ (fun qa ↦ qTwo qa j)
        (d.qStar, d.alpha d.qStar)) :
    AnalyticVisibleHopfFamilySeed 7 where
  field := restartFourLeadingFamilyWithQuadratic d beta qTwo
  equilibrium := restartFourLeadingEquilibrium d
  parameter := d.qStar
  linearData := restartFourVisibleTransverseHopfLinearData d hd
  field_analyticAt :=
    restartFourLeadingFamilyWithQuadratic_analyticAt hd hbeta hqTwo
  equilibrium_analyticAt := restartFourLeadingEquilibrium_analyticAt hd
  equilibrium_zero :=
    restartFourLeadingFamilyWithQuadratic_eventually_equilibrium_zero
      hd beta qTwo
  hasFDerivAt_state := by
    have hd' := hd
    rcases hd with ⟨_hminusAnalytic, _hplusAnalytic, _halphaAnalytic,
      _hamplitudeAnalytic, _htangentAnalytic, hall, hqStar,
      _hleftMargin, _hrightMargin, _hunique, _htrace, _hconstant,
      _homegaLower, _homegaUpper, _hcrossing, _hvisible⟩
    obtain ⟨_hminus, _hplus, _hfactor, _halphaMem, hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩ := hall d.qStar hqStar
    have hline : AnalyticAt ℝ
        (fun a : ℝ ↦ (d.qStar, a)) (d.alpha d.qStar) := by
      fun_prop
    have hb : DifferentiableAt ℝ
        (fun a : ℝ ↦ beta (d.qStar, a)) (d.alpha d.qStar) := by
      exact (hbeta.comp hline).differentiableAt
    have hqt (j : Fin 3) : DifferentiableAt ℝ
        (fun a : ℝ ↦ qTwo (d.qStar, a) j) (d.alpha d.qStar) := by
      exact ((hqTwo j).comp hline).differentiableAt
    have hreg := restartFourLeadingCoefficientRegularity_of_certificate
      hd' hb hqt
    simpa only [restartFourLeadingFamilyWithQuadratic,
      restartFourVisibleTransverseHopfLinearData] using
      restartFourLeadingField_hasFDerivAt_equilibrium hcritical hreg

end

end ProofProject

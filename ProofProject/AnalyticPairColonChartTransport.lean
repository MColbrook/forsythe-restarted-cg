module

public import ProofProject.AnalyticLocalRingColon

@[expose] public section


/-!
# Transport of analytic pair-colon cancellation through a local chart

The cubic-gcd four-line charts are analytic local equivalences. This file
records the exact functorial statement needed to prove colon-ideal identity in the
four-line source and transport it back to the signed endpoint chart.
-/

namespace ProofProject

noncomputable section

open Filter

/-- Analytic pair-colon cancellation descends through an analytic local
right inverse.  Only the right-inverse identity is needed: a raw analytic
function is pulled back by `chart`, cancellation is performed in source
coordinates, and its coefficient representatives are pushed forward by
`inv`. -/
theorem analyticPairColonCancellationAt_of_comp_chart
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {chart : E → F} {inv : F → E} {x : E} {y : F}
    {s g h : F → ℝ}
    (hchartA : AnalyticAt ℝ chart x)
    (hinvA : AnalyticAt ℝ inv y)
    (hchartx : chart x = y)
    (hinvy : inv y = x)
    (hright : chart ∘ inv =ᶠ[nhds y] id)
    (hcolon : AnalyticPairColonCancellationAt
      (s ∘ chart) (g ∘ chart) (h ∘ chart) x) :
    AnalyticPairColonCancellationAt s g h y := by
  intro f hf hface
  have hchartT : Tendsto chart (nhds x) (nhds y) := by
    simpa only [hchartx] using hchartA.continuousAt.tendsto
  have hinvT : Tendsto inv (nhds y) (nhds x) := by
    simpa only [hinvy] using hinvA.continuousAt.tendsto
  have hfPull : AnalyticAt ℝ (f ∘ chart) x := by
    have hfAt : AnalyticAt ℝ f (chart x) := by
      rw [hchartx]
      exact hf
    exact hfAt.comp hchartA
  rcases hface with ⟨faceG, faceH, hfaceGA, hfaceHA, hfaceEq⟩
  have hfaceGPull : AnalyticAt ℝ (faceG ∘ chart) x := by
    have hAt : AnalyticAt ℝ faceG (chart x) := by
      rw [hchartx]
      exact hfaceGA
    exact hAt.comp hchartA
  have hfaceHPull : AnalyticAt ℝ (faceH ∘ chart) x := by
    have hAt : AnalyticAt ℝ faceH (chart x) := by
      rw [hchartx]
      exact hfaceHA
    exact hAt.comp hchartA
  have hfaceEqPull :
      (s ∘ chart) ^ 2 * (f ∘ chart) =ᶠ[nhds x]
        (g ∘ chart) * (faceG ∘ chart) +
          (h ∘ chart) * (faceH ∘ chart) := by
    filter_upwards [hchartT.eventually hfaceEq] with p hp
    simpa only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply,
      Pi.add_apply] using hp
  obtain ⟨coeffG, coeffH, hcoeffGA, hcoeffHA, hcoeffEq⟩ :=
    hcolon (f ∘ chart) hfPull
      ⟨faceG ∘ chart, faceH ∘ chart,
        hfaceGPull, hfaceHPull, hfaceEqPull⟩
  let coeffGRaw : F → ℝ := coeffG ∘ inv
  let coeffHRaw : F → ℝ := coeffH ∘ inv
  have hcoeffGRawA : AnalyticAt ℝ coeffGRaw y := by
    have hAt : AnalyticAt ℝ coeffG (inv y) := by
      rw [hinvy]
      exact hcoeffGA
    exact hAt.comp hinvA
  have hcoeffHRawA : AnalyticAt ℝ coeffHRaw y := by
    have hAt : AnalyticAt ℝ coeffH (inv y) := by
      rw [hinvy]
      exact hcoeffHA
    exact hAt.comp hinvA
  refine ⟨coeffGRaw, coeffHRaw, hcoeffGRawA, hcoeffHRawA, ?_⟩
  filter_upwards [hinvT.eventually hcoeffEq, hright] with p hp hrightp
  change f p = g p * coeffG (inv p) + h p * coeffH (inv p)
  have hp' := hp
  change f (chart (inv p)) =
    g (chart (inv p)) * coeffG (inv p) +
      h (chart (inv p)) * coeffH (inv p) at hp'
  have hci : chart (inv p) = p := by
    simpa only [Function.comp_apply, id_eq] using hrightp
  rwa [hci] at hp'

end

end ProofProject

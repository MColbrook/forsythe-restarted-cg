module

public import ProofProject.AnalyticFourLineColonGeneratorChange
public import ProofProject.AnalyticFourLineRegularSequence

@[expose] public section


/-!
# Colon cancellation for the analytic four-line complete intersection

This is the function-level form of the regular-sequence calculation. It
packages the coordinates `y`, `g = (b-c-d)b`, and `h = cd` so that a
concrete analytic, invertible two-generator change can be used without
repeating any analytic-germ coercion arguments.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Analytic two-generator membership depends only on the germs of the
function and its two generators. -/
theorem AnalyticPairIdealMembershipAt.congr_eventuallyEq
    {f f' g g' h h' : E → ℝ} {x : E}
    (hmem : AnalyticPairIdealMembershipAt f g h x)
    (hf : f' =ᶠ[nhds x] f) (hg : g' =ᶠ[nhds x] g)
    (hh : h' =ᶠ[nhds x] h) :
    AnalyticPairIdealMembershipAt f' g' h' x := by
  rcases hmem with ⟨a, b, ha, hb, heq⟩
  refine ⟨a, b, ha, hb, ?_⟩
  filter_upwards [hf, hg, hh, heq] with p hfp hgp hhp heqp
  change f' p = g' p * a p + h' p * b p
  rw [hfp, hgp, hhp]
  simpa only [Pi.mul_apply, Pi.add_apply] using heqp

/-- Analytic colon cancellation likewise depends only on the three germs. -/
theorem AnalyticPairColonCancellationAt.congr_eventuallyEq
    {s s' g g' h h' : E → ℝ} {x : E}
    (hcolon : AnalyticPairColonCancellationAt s g h x)
    (hs : s' =ᶠ[nhds x] s) (hg : g' =ᶠ[nhds x] g)
    (hh : h' =ᶠ[nhds x] h) :
    AnalyticPairColonCancellationAt s' g' h' x := by
  intro f hf hface
  have hsSquare : s ^ 2 * f =ᶠ[nhds x] s' ^ 2 * f := by
    filter_upwards [hs] with p hp
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [hp]
  have hface' : AnalyticPairIdealMembershipAt (s ^ 2 * f) g h x :=
    hface.congr_eventuallyEq hsSquare hg.symm hh.symm
  exact (hcolon f hf hface').congr_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) hg hh

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The distinguished horizontal coordinate in
`((((p,y),c),d),b)`. -/
def analyticFourLineHorizontalCoordinate
    (x : AnalyticFourLineHorizontalSource (P := P)) : ℝ :=
  x.1.1.1.2

/-- The first four-line complete-intersection generator `(b-c-d)b`. -/
def analyticFourLinePrimaryGenerator
    (x : AnalyticFourLineHorizontalSource (P := P)) : ℝ :=
  (x.2 - x.1.1.2 - x.1.2) * x.2

/-- The second four-line complete-intersection generator `cd`. -/
def analyticFourLineOppositeGenerator
    (x : AnalyticFourLineHorizontalSource (P := P)) : ℝ :=
  x.1.1.2 * x.1.2

theorem analyticAt_analyticFourLineHorizontalCoordinate :
    AnalyticAt ℝ (analyticFourLineHorizontalCoordinate (P := P)) 0 := by
  unfold analyticFourLineHorizontalCoordinate
  exact analyticAt_snd.comp
    (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))

theorem analyticAt_analyticFourLinePrimaryGenerator :
    AnalyticAt ℝ (analyticFourLinePrimaryGenerator (P := P)) 0 := by
  unfold analyticFourLinePrimaryGenerator
  have hb : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalSource (P := P) ↦ x.2) 0 :=
    analyticAt_snd
  have hc : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalSource (P := P) ↦ x.1.1.2) 0 :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have hd : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalSource (P := P) ↦ x.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  exact ((hb.sub hc).sub hd).mul hb

theorem analyticAt_analyticFourLineOppositeGenerator :
    AnalyticAt ℝ (analyticFourLineOppositeGenerator (P := P)) 0 := by
  unfold analyticFourLineOppositeGenerator
  have hc : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalSource (P := P) ↦ x.1.1.2) 0 :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have hd : AnalyticAt ℝ
      (fun x : AnalyticFourLineHorizontalSource (P := P) ↦ x.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  exact hc.mul hd

theorem analyticGermOfFun_analyticFourLineHorizontalCoordinate :
    analyticGermOfFun 0
        (analyticFourLineHorizontalCoordinate (P := P))
        analyticAt_analyticFourLineHorizontalCoordinate =
      analyticFourLineYGerm (P := P) := by
  apply Subtype.ext
  rfl

theorem analyticGermOfFun_analyticFourLinePrimaryGenerator :
    analyticGermOfFun 0
        (analyticFourLinePrimaryGenerator (P := P))
        analyticAt_analyticFourLinePrimaryGenerator =
      analyticFourLineGGerm (P := P) := by
  apply Subtype.ext
  rfl

theorem analyticGermOfFun_analyticFourLineOppositeGenerator :
    analyticGermOfFun 0
        (analyticFourLineOppositeGenerator (P := P))
        analyticAt_analyticFourLineOppositeGenerator =
      analyticFourLineHGerm (P := P) := by
  apply Subtype.ext
  rfl

/-- Any analytic two-by-two generator change with nonzero determinant gives
the colon cancellation on the four-line source. -/
theorem analyticPairColonCancellationAt_of_fourLine_generatorChange
    {z s a b c d : AnalyticFourLineHorizontalSource (P := P) → ℝ}
    (hzA : AnalyticAt ℝ z 0) (hsA : AnalyticAt ℝ s 0)
    (haA : AnalyticAt ℝ a 0) (hbA : AnalyticAt ℝ b 0)
    (hcA : AnalyticAt ℝ c 0) (hdA : AnalyticAt ℝ d 0)
    (hz : z =ᶠ[nhds 0]
      a * analyticFourLinePrimaryGenerator +
        b * analyticFourLineOppositeGenerator)
    (hs : s =ᶠ[nhds 0]
      c * analyticFourLinePrimaryGenerator +
        d * analyticFourLineOppositeGenerator)
    (hdet : a 0 * d 0 - b 0 * c 0 ≠ 0) :
    AnalyticPairColonCancellationAt s
      (analyticFourLineHorizontalCoordinate (P := P)) z 0 := by
  let y := analyticFourLineHorizontalCoordinate (P := P)
  let g := analyticFourLinePrimaryGenerator (P := P)
  let h := analyticFourLineOppositeGenerator (P := P)
  have hyA : AnalyticAt ℝ y 0 :=
    analyticAt_analyticFourLineHorizontalCoordinate
  have hgA : AnalyticAt ℝ g 0 :=
    analyticAt_analyticFourLinePrimaryGenerator
  have hhA : AnalyticAt ℝ h 0 :=
    analyticAt_analyticFourLineOppositeGenerator
  have hgRegular : IsSMulRegular
      (AnalyticFourLineGermRing (P := P) ⧸
        Ideal.span ({analyticGermOfFun 0 y hyA} :
          Set (RealAnalyticGermAt
            (0 : AnalyticFourLineHorizontalSource (P := P)))))
      (analyticGermOfFun 0 g hgA) := by
    rw [show analyticGermOfFun 0 y hyA =
        analyticFourLineYGerm (P := P) by
      exact analyticGermOfFun_analyticFourLineHorizontalCoordinate]
    rw [show analyticGermOfFun 0 g hgA =
        analyticFourLineGGerm (P := P) by
      exact analyticGermOfFun_analyticFourLinePrimaryGenerator]
    exact analyticFourLine_g_isSMulRegular_mod_y
  have hhRegular : IsSMulRegular
      (AnalyticFourLineGermRing (P := P) ⧸
        Ideal.span ({analyticGermOfFun 0 y hyA,
          analyticGermOfFun 0 g hgA} :
            Set (RealAnalyticGermAt
              (0 : AnalyticFourLineHorizontalSource (P := P)))))
      (analyticGermOfFun 0 h hhA) := by
    rw [show analyticGermOfFun 0 y hyA =
        analyticFourLineYGerm (P := P) by
      exact analyticGermOfFun_analyticFourLineHorizontalCoordinate]
    rw [show analyticGermOfFun 0 g hgA =
        analyticFourLineGGerm (P := P) by
      exact analyticGermOfFun_analyticFourLinePrimaryGenerator]
    rw [show analyticGermOfFun 0 h hhA =
        analyticFourLineHGerm (P := P) by
      exact analyticGermOfFun_analyticFourLineOppositeGenerator]
    exact analyticFourLine_h_isSMulRegular_mod_y_g
  exact analyticPairColonCancellationAt_of_regularPair_generatorChange
    hyA hgA hhA hzA hsA haA hbA hcA hdA
      (by simpa only [y, g, h] using hz)
      (by simpa only [y, g, h] using hs) hdet hgRegular hhRegular

end

end ProofProject

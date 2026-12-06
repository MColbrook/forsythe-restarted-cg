module

public import ProofProject.SixNodeActualReturnShear
public import ProofProject.SixNodeCompletionClusterFixedPairRegularity
public import ProofProject.SixNodeFiveNodeFixedEndpointConormal
public import ProofProject.SixNodeSignedEndpointReconstructedReturn
public import ProofProject.SmoothHadamardRegularDivision
public import ProofProject.QuadraticRemainder

@[expose] public section


/-!
# The quadratic return shear at regular common-factor collisions

The clean factor chart loses rank when the two canonical cubics have a
common root.  The polynomial first-variation identity does not: it only uses
the four moment/energy denominators.  This file repeats the two-phase
coefficient calculation with precisely those regular hypotheses, without a
local inverse and without a coprimality assumption.

The final theorem is the collision-safe residual identity needed before any
choice of normal coordinates.  In particular it applies to the two-face
completion clusters, including tied common-root collisions.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 8000000

/-- A boundary-regular fixed factorization reverses at the next phase. -/
theorem sixNode_reversed_fixedSheet_of_regular_fixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeCanonicalCubic lam (threeStepWeightMap lam w) *
          sixNodeCanonicalCubic lam
            (threeStepWeightMap lam (threeStepWeightMap lam w)) =
      sixNodeNodalPolynomial lam +
        Polynomial.C
          (threeStepWeightEnergy lam (threeStepWeightMap lam w)) := by
  have hreturn :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  obtain ⟨hHnext, -, -⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed
  unfold threeStepWeightReturn at hreturn
  rw [hreturn, hHnext]
  simpa [mul_comm] using hfixed

/-- Cubic coefficient chain rule under the exact regular denominators. -/
theorem sixNode_cubicVariation_regular_tangentStep
    {lam w z : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0) :
    sixNodeCubicDirectionalVariation
          (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) w z =
      sixNodeCubicDirectionalVariation (sixNodeCanonicalCubic lam)
        (threeStepWeightMap lam w)
        ((fderiv ℝ (threeStepWeightMap lam) w) z) := by
  simpa only [Function.comp_def] using sixNodeCubicDirectionalVariation_comp
    (G := threeStepWeightMap lam) (P := sixNodeCanonicalCubic lam)
    (w := w) (z := z)
    ((contDiffAt_threeStepWeightMap lam hdet henergy).differentiableAt
      (by simp))
    (fun j ↦ (contDiffAt_sixNodeCanonicalCubic_coeff hdetNext j).differentiableAt
      (by simp))

/-- Recovered-quadratic coefficient chain rule under regular denominators. -/
theorem sixNode_quadraticVariation_regular_tangentStep
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightMap lam v)) w z =
      sixNodeMonicQuadraticDirectionalVariation
        (sixNodeExplicitRecoveredQuadratic lam)
        (threeStepWeightMap lam w)
        ((fderiv ℝ (threeStepWeightMap lam) w) z) := by
  simpa only [Function.comp_def] using
    sixNodeMonicQuadraticDirectionalVariation_comp
    (G := threeStepWeightMap lam) (K := sixNodeExplicitRecoveredQuadratic lam)
    (w := w) (z := z)
    ((contDiffAt_threeStepWeightMap lam hdet henergy).differentiableAt
      (by simp))
    (fun j ↦
      (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
        hlam hdetNext henergyNext j).differentiableAt (by simp))

/-- Energy chain rule under regular denominators. -/
theorem sixNode_energyVariation_regular_tangentStep
    {lam w z : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0) :
    (fderiv ℝ
        (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)) w) z =
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v)
        (threeStepWeightMap lam w))
        ((fderiv ℝ (threeStepWeightMap lam) w) z) := by
  simpa only [Function.comp_def] using fderiv_comp_apply_sixNode
    (G := threeStepWeightMap lam)
    (H := fun v ↦ threeStepWeightEnergy lam v) (w := w) (z := z)
    ((contDiffAt_threeStepWeightMap lam hdet henergy).differentiableAt
      (by simp))
    ((contDiffAt_threeStepWeightEnergy lam hdetNext).differentiableAt
      (by simp))

/-- Double orthogonality extends the returning cubic first jet through every
regular boundary and common-factor collision.  Positivity in the original
clean proof was used only to keep the three moment systems and two energies
regular on a small line; continuity of the explicit denominators supplies
that neighbourhood directly here. -/
theorem sixNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeCubicDirectionalVariation
        (fun v ↦ sixNodeCanonicalCubic lam
          (threeStepWeightReturn lam v)) w z =
      sixNodeCubicDirectionalVariation
        (sixNodeCanonicalCubic lam) w z := by
  let line := sixNodeAffineWeightLine w z
  let W₁ : ℝ → Fin 6 → ℝ := fun s ↦
    threeStepWeightMap lam (line s)
  let W₂ : ℝ → Fin 6 → ℝ := fun s ↦
    threeStepWeightReturn lam (line s)
  let A₀ : Fin 6 → ℝ → ℝ := fun i s ↦
    (sixNodeCanonicalCubic lam (line s)).eval (lam i)
  let A₁ : Fin 6 → ℝ → ℝ := fun i s ↦
    (sixNodeCanonicalCubic lam (W₁ s)).eval (lam i)
  let A₂ : Fin 6 → ℝ → ℝ := fun i s ↦
    (sixNodeCanonicalCubic lam (W₂ s)).eval (lam i)
  let H₀ : ℝ → ℝ := fun s ↦ threeStepWeightEnergy lam (line s)
  let H₁ : ℝ → ℝ := fun s ↦ threeStepWeightEnergy lam (W₁ s)
  let p₀ := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) w z
  let p₂ := sixNodeCubicDirectionalVariation
    (fun v ↦ sixNodeCanonicalCubic lam
      (threeStepWeightReturn lam v)) w z
  have hreturn := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hHnext :=
    (sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed).1
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) w :=
    contDiffAt_threeStepWeightMap lam hdet henergy
  have hreturnDiff : ContDiffAt ℝ ⊤ (threeStepWeightReturn lam) w :=
    contDiffAt_threeStepWeightReturn lam hdet henergy
      hdetNext henergyNext
  have hlineTendsto : Tendsto line (nhds 0) (nhds w) := by
    have hc := (hasDerivAt_sixNodeAffineWeightLine w z).continuousAt
    change Tendsto line (nhds 0) (nhds (line 0)) at hc
    have hline₀ : line 0 = w := by simp [line]
    rw [hline₀] at hc
    exact hc
  have hW₁Tendsto : Tendsto W₁ (nhds 0)
      (nhds (threeStepWeightMap lam w)) := by
    change Tendsto ((threeStepWeightMap lam) ∘ line) (nhds 0)
      (nhds (threeStepWeightMap lam w))
    exact hmap.continuousAt.tendsto.comp hlineTendsto
  have hW₂Tendsto : Tendsto W₂ (nhds 0) (nhds w) := by
    have ht := hreturnDiff.continuousAt.tendsto.comp hlineTendsto
    simpa [W₂, Function.comp_def, hreturn] using ht
  have hdet₀ : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (line s)).det ≠ 0 := by
    have ht :=
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hlineTendsto
    exact ht.eventually (eventually_ne_nhds hdet)
  have henergy₀ : ∀ᶠ s in nhds (0 : ℝ), H₀ s ≠ 0 := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp
        hlineTendsto
    simpa [H₀] using ht.eventually (eventually_ne_nhds henergy)
  have hdet₁ : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (W₁ s)).det ≠ 0 := by
    have ht :=
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hW₁Tendsto
    exact ht.eventually (eventually_ne_nhds hdetNext)
  have henergy₁ : ∀ᶠ s in nhds (0 : ℝ), H₁ s ≠ 0 := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy lam hdetNext).continuousAt.tendsto.comp
        hW₁Tendsto
    simpa [H₁] using ht.eventually (eventually_ne_nhds henergyNext)
  have hdet₂ : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (W₂ s)).det ≠ 0 := by
    have ht :=
      (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
        hW₂Tendsto
    exact ht.eventually (eventually_ne_nhds hdet)
  let lhs : Fin 3 → ℝ → ℝ := fun j ↦
    ∑ i : Fin 6, fun s ↦
      W₂ s i * (A₂ i s - A₀ i s) * lam i ^ (j : ℕ)
  let inner : Fin 3 → ℝ → ℝ := fun j ↦
    ∑ i : Fin 6, fun s ↦
      line s i * A₀ i s * lam i ^ (j : ℕ) *
        (A₀ i s * A₁ i s - H₁ s) ^ 2
  let rhs : Fin 3 → ℝ → ℝ := fun j ↦
    (fun s ↦ -(H₀ s * H₁ s)⁻¹) * inner j
  have heq (j : Fin 3) : lhs j =ᶠ[nhds 0] rhs j := by
    filter_upwards [hdet₀, henergy₀, hdet₁, henergy₁, hdet₂] with
      s hd₀ hE₀ hd₁ hE₁ hd₂
    have horth₀ (q : Fin 3) :=
      generalMonicCoefficients_orthogonal 3 lam (line s) hd₀ q
    have horth₁ (q : Fin 3) :=
      generalMonicCoefficients_orthogonal 3 lam (W₁ s) hd₁ q
    have horth₂ (q : Fin 3) :=
      generalMonicCoefficients_orthogonal 3 lam (W₂ s) hd₂ q
    have hupdate₀ (i : Fin 6) :
        W₁ s i = line s i * A₀ i s ^ 2 / H₀ s := by
      simp [W₁, A₀, H₀, threeStepWeightMap,
        sixNodeCanonicalCubic_eval]
    have hupdate₁ (i : Fin 6) :
        W₂ s i = W₁ s i * A₁ i s ^ 2 / H₁ s := by
      simp [W₁, W₂, A₁, H₁, threeStepWeightReturn,
        threeStepWeightMap, sixNodeCanonicalCubic_eval]
    have horth₀' : ∑ i, line s i * A₀ i s *
        lam i ^ (j : ℕ) = 0 := by
      simpa [A₀, sixNodeCanonicalCubic_eval, threeStepWeightEval] using
        horth₀ j
    have horth₁' : ∑ i, W₁ s i * A₁ i s *
        lam i ^ (j : ℕ) = 0 := by
      simpa [A₁, sixNodeCanonicalCubic_eval, threeStepWeightEval] using
        horth₁ j
    have horth₂' : ∑ i, W₂ s i * A₂ i s *
        lam i ^ (j : ℕ) = 0 := by
      simpa [A₂, sixNodeCanonicalCubic_eval, threeStepWeightEval] using
        horth₂ j
    have hdouble := general_double_orthogonality
      (w₀ := line s) (w₁ := W₁ s) (w₂ := W₂ s)
      (p₀ := fun i ↦ A₀ i s) (p₁ := fun i ↦ A₁ i s)
      (p₂ := fun i ↦ A₂ i s) (phi := fun i ↦ lam i ^ (j : ℕ))
      (H₀ := H₀ s) (H₁ := H₁ s)
      hupdate₀ hupdate₁ hE₀ hE₁ horth₀' horth₁' horth₂'
    simpa [lhs, rhs, inner, A₀, A₁, A₂, H₀, H₁,
      W₁, W₂, threeStepWeightEval] using hdouble
  have hP₀diff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt
      (by simp)
  have hP₁diff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam v)).coeff (j : ℕ)) w := by
    have hc := (contDiffAt_sixNodeCanonicalCubic_coeff hdetNext j).comp w hmap
    exact hc.differentiableAt (by simp)
  have hP₂diff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam
        (threeStepWeightReturn lam v)).coeff (j : ℕ)) w := by
    have houter := contDiffAt_sixNodeCanonicalCubic_coeff hdet j
    have houter' : ContDiffAt ℝ ⊤
        (fun x ↦ (sixNodeCanonicalCubic lam x).coeff (j : ℕ))
        (threeStepWeightReturn lam w) := by
      rw [hreturn]
      exact houter
    exact (houter'.comp w hreturnDiff).differentiableAt (by simp)
  have hA₀ (i : Fin 6) : HasDerivAt (A₀ i) (p₀.eval (lam i)) 0 := by
    have hmono : ∀ᶠ s in nhds 0,
        Polynomial.IsMonicOfDegree
          (sixNodeCanonicalCubic lam (line s)) 3 :=
      Filter.Eventually.of_forall fun _ ↦
        sixNodeCanonicalCubic_isMonicOfDegree lam _
    simpa [A₀, line, p₀] using
      hasDerivAt_monicCubicFamily_eval_alongLine hmono hP₀diff (lam i)
  have hA₁diff (i : Fin 6) : DifferentiableAt ℝ (A₁ i) 0 := by
    have hmono : ∀ᶠ s in nhds 0,
        Polynomial.IsMonicOfDegree
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam (line s))) 3 :=
      Filter.Eventually.of_forall fun _ ↦
        sixNodeCanonicalCubic_isMonicOfDegree lam _
    have hlineDeriv := hasDerivAt_monicCubicFamily_eval_alongLine
      hmono hP₁diff (lam i)
    simpa [A₁, W₁, line] using hlineDeriv.differentiableAt
  have hA₂ (i : Fin 6) : HasDerivAt (A₂ i) (p₂.eval (lam i)) 0 := by
    have hmono : ∀ᶠ s in nhds 0,
        Polynomial.IsMonicOfDegree
          (sixNodeCanonicalCubic lam
            (threeStepWeightReturn lam (line s))) 3 :=
      Filter.Eventually.of_forall fun _ ↦
        sixNodeCanonicalCubic_isMonicOfDegree lam _
    simpa [A₂, W₂, line, p₂] using
      hasDerivAt_monicCubicFamily_eval_alongLine hmono hP₂diff (lam i)
  have hW₂diff (i : Fin 6) : DifferentiableAt ℝ (fun s ↦ W₂ s i) 0 := by
    have hcomp := hreturnDiff.differentiableAt (by simp)
    have hscalar : DifferentiableAt ℝ
        (fun v ↦ threeStepWeightReturn lam v i) w := by
      change DifferentiableAt ℝ
        ((fun x : Fin 6 → ℝ ↦ x i) ∘ threeStepWeightReturn lam) w
      exact (differentiableAt_apply i _).comp w hcomp
    simpa [W₂, line] using
      (DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        (z := z) hscalar).differentiableAt
  have hH₀diff : DifferentiableAt ℝ H₀ 0 := by
    have hh := (contDiffAt_threeStepWeightEnergy lam hdet).differentiableAt
      (by simp)
    simpa [H₀, line] using
      (DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        (z := z) hh).differentiableAt
  have hH₁diff : DifferentiableAt ℝ H₁ 0 := by
    have hh : DifferentiableAt ℝ
        (fun v ↦ threeStepWeightEnergy lam
          (threeStepWeightMap lam v)) w := by
      have hc := (contDiffAt_threeStepWeightEnergy lam hdetNext).comp w hmap
      exact hc.differentiableAt (by simp)
    simpa [H₁, W₁, line] using
      (DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        (z := z) hh).differentiableAt
  have hdefect₀ (i : Fin 6) : A₀ i 0 * A₁ i 0 - H₁ 0 = 0 := by
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed i
    simpa [A₀, A₁, H₁, W₁, line, hHnext,
      sixNodeCanonicalCubic_eval] using sub_eq_zero.mpr hp
  have hAreturn₀ (i : Fin 6) : A₂ i 0 - A₀ i 0 = 0 := by
    simp [A₂, A₀, W₂, line, hreturn]
  have hlhs (j : Fin 3) : HasDerivAt (lhs j)
      (∑ i : Fin 6, w i * (p₂.eval (lam i) - p₀.eval (lam i)) *
        lam i ^ (j : ℕ)) 0 := by
    have hterm (i : Fin 6) : HasDerivAt
        (fun s ↦ W₂ s i * (A₂ i s - A₀ i s) *
          lam i ^ (j : ℕ))
        ((deriv (fun s ↦ W₂ s i) 0) *
            (A₂ i 0 - A₀ i 0) * lam i ^ (j : ℕ) +
          W₂ 0 i * (p₂.eval (lam i) - p₀.eval (lam i)) *
            lam i ^ (j : ℕ)) 0 := by
      have hm := (hW₂diff i).hasDerivAt.mul
        ((hA₂ i).sub (hA₀ i))
      convert hm.mul_const (lam i ^ (j : ℕ)) using 1 <;>
        first | rfl | (simp only [Pi.sub_apply]; ring)
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 6)))
      (fun i _ ↦ hterm i)
    have hsum' : HasDerivAt (lhs j)
        (∑ i : Fin 6,
          ((deriv (fun s ↦ W₂ s i) 0) *
              (A₂ i 0 - A₀ i 0) * lam i ^ (j : ℕ) +
            W₂ 0 i * (p₂.eval (lam i) - p₀.eval (lam i)) *
              lam i ^ (j : ℕ))) 0 := by
      simpa only [lhs] using hsum
    convert hsum' using 1
    apply Finset.sum_congr rfl
    intro i _
    simp [W₂, line, hreturn, hAreturn₀ i]
  have hinner (j : Fin 3) : HasDerivAt (inner j) 0 0 := by
    have hterm (i : Fin 6) : HasDerivAt
        (fun s ↦ line s i * A₀ i s * lam i ^ (j : ℕ) *
          (A₀ i s * A₁ i s - H₁ s) ^ 2) 0 0 := by
      have hlinei := hasDerivAt_sixNodeAffineWeightLine_apply w z i
      have hleft := ((hlinei.mul (hA₀ i)).mul_const
        (lam i ^ (j : ℕ)))
      have hm := (hA₀ i).mul (hA₁diff i).hasDerivAt
      have hdef := hm.sub hH₁diff.hasDerivAt
      have hprod := hleft.mul (hdef.pow 2)
      convert hprod using 1 <;>
        first | rfl | simp [hdefect₀ i]
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 6)))
      (fun i _ ↦ hterm i)
    simpa only [inner, Finset.sum_const_zero] using hsum
  have hrhs (j : Fin 3) : HasDerivAt (rhs j) 0 0 := by
    have hpref : DifferentiableAt ℝ
        (fun s ↦ -(H₀ s * H₁ s)⁻¹) 0 := by
      exact ((hH₀diff.mul hH₁diff).inv (by
        simp [H₀, H₁, W₁, line, hHnext, henergy])).neg
    have hprod := hpref.hasDerivAt.mul (hinner j)
    have hinner₀ : inner j 0 = 0 := by
      simp [inner, hdefect₀]
    have hprod' : HasDerivAt (rhs j)
        ((deriv (fun s ↦ -(H₀ s * H₁ s)⁻¹) 0) * inner j 0 +
          (-(H₀ 0 * H₁ 0)⁻¹) * 0) 0 := by
      simpa only [rhs] using hprod
    convert hprod' using 1
    simp [hinner₀]
  have hmoment (j : Fin 3) :
      ∑ i : Fin 6, w i *
          (p₂.eval (lam i) - p₀.eval (lam i)) * lam i ^ (j : ℕ) = 0 := by
    exact (hlhs j).unique ((hrhs j).congr_of_eventuallyEq (heq j))
  let c : Fin 3 → ℝ := fun j ↦ (p₂ - p₀).coeff (j : ℕ)
  have hcEval (t : ℝ) : lowerPolynomialEval c t = (p₂ - p₀).eval t := by
    simp [lowerPolynomialEval, c, p₂, p₀,
      sixNodeCubicDirectionalVariation, Fin.sum_univ_three,
      Polynomial.coeff_X]
    ring
  have hmul : (finiteMomentGram 3 lam w).mulVec c = 0 := by
    funext j
    rw [finiteMomentGram_mulVec]
    simp only [hcEval]
    simpa [Polynomial.eval_sub] using hmoment j
  have hc : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hpoly : p₂ - p₀ = 0 := by
    apply Polynomial.ext
    intro n
    by_cases hn : n < 3
    · let j : Fin 3 := ⟨n, hn⟩
      have hj := congrFun hc j
      simpa [c, j] using hj
    · have hp₂deg := sixNodeCubicDirectionalVariation_natDegree_le_two
        (fun v ↦ sixNodeCanonicalCubic lam
          (threeStepWeightReturn lam v)) w z
      have hp₀deg := sixNodeCubicDirectionalVariation_natDegree_le_two
        (sixNodeCanonicalCubic lam) w z
      have hp₂zero : p₂.coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          dsimp [p₂]
          omega)
      have hp₀zero : p₀.coeff n = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          dsimp [p₀]
          omega)
      simp [Polynomial.coeff_sub, hp₂zero, hp₀zero]
  exact sub_eq_zero.mp hpoly

/-- Chain-rule form of the regular returning cubic jet. -/
theorem sixNode_cubicVariation_tangentTwoStep_eq_of_regular_fixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeCubicDirectionalVariation (sixNodeCanonicalCubic lam)
        (threeStepWeightMap lam (threeStepWeightMap lam w))
        ((fderiv ℝ (threeStepWeightMap lam)
            (threeStepWeightMap lam w))
          ((fderiv ℝ (threeStepWeightMap lam) w) z)) =
      sixNodeCubicDirectionalVariation (sixNodeCanonicalCubic lam) w z := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let P : (Fin 6 → ℝ) → Polynomial ℝ := sixNodeCanonicalCubic lam
  let w₁ := T w
  let w₂ := T w₁
  let z₁ := (fderiv ℝ T w) z
  have hreturnRaw := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hreturn : w₂ = w := by
    simpa [w₂, w₁, T, threeStepWeightReturn] using hreturnRaw
  have hT₀ : DifferentiableAt ℝ T w :=
    (contDiffAt_threeStepWeightMap lam hdet henergy).differentiableAt
      (by simp)
  have hT₁ : DifferentiableAt ℝ T w₁ :=
    (contDiffAt_threeStepWeightMap lam hdetNext henergyNext).differentiableAt
      (by simp)
  have hP₂ (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (P v).coeff (j : ℕ)) w₂ := by
    rw [hreturn]
    exact (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt
      (by simp)
  have hPT₁ (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (P (T v)).coeff (j : ℕ)) w₁ := by
    change DifferentiableAt ℝ
      ((fun v ↦ (P v).coeff (j : ℕ)) ∘ T) w₁
    exact (hP₂ j).comp w₁ hT₁
  have hchain₀ := sixNodeCubicDirectionalVariation_comp
    (G := T) (P := P ∘ T) (w := w) (z := z) hT₀ hPT₁
  have hchain₁ := sixNodeCubicDirectionalVariation_comp
    (G := T) (P := P) (w := w₁) (z := z₁) hT₁ hP₂
  have hcomposite :=
    sixNode_cubicVariation_twoStep_eq_of_regular_fixedSheet
      (z := z) hlam hdet henergy hdetNext henergyNext hfixed
  have htransport :
      sixNodeCubicDirectionalVariation ((P ∘ T) ∘ T) w z =
        sixNodeCubicDirectionalVariation P w₂
          ((fderiv ℝ T w₁) z₁) := hchain₀.trans hchain₁
  calc
    _ = sixNodeCubicDirectionalVariation P w₂
        ((fderiv ℝ T w₁) z₁) := by rfl
    _ = sixNodeCubicDirectionalVariation ((P ∘ T) ∘ T) w z :=
      htransport.symm
    _ = sixNodeCubicDirectionalVariation
        (fun v ↦ sixNodeCanonicalCubic lam
          (threeStepWeightReturn lam v)) w z := by rfl
    _ = _ := hcomposite

/-- Even cubic tangent-orbit phase jet at a regular collision. -/
theorem sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitCubicVariation lam w z 2 =
      sixNodeTangentOrbitCubicVariation lam w z 0 := by
  simpa [sixNodeTangentOrbitCubicVariation,
    sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using
    sixNode_cubicVariation_tangentTwoStep_eq_of_regular_fixedSheet
      (z := z) hlam hdet henergy hdetNext henergyNext hfixed

/-- The differentiated factor identity at phase zero, with no clean-chart
or positivity hypothesis. -/
theorem sixNode_tangentOrbit_factorPhase_zero_identity_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeTangentOrbitQuadraticVariation lam w z 0 +
        sixNodeExplicitRecoveredQuadratic lam w *
          (sixNodeTangentOrbitCubicVariation lam w z 0 *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam w) +
            sixNodeCanonicalCubic lam w *
              sixNodeTangentOrbitCubicVariation lam w z 1) =
      sixNodeNodalPolynomial lam *
          sixNodeTangentOrbitNormalVariation lam w z 0 +
        Polynomial.C (sixNodeTangentOrbitEnergyVariation lam w z 1) *
          sixNodeExplicitRecoveredQuadratic lam w +
        Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeTangentOrbitQuadraticVariation lam w z 1 := by
  have hraw := sixNode_fixedSheet_factor_directional_identity_of_regular
    (z := z) hlam hdet henergy hdetNext henergyNext hfixed
  rw [sixNode_cubicVariation_regular_tangentStep
        (z := z) hdet henergy hdetNext,
      sixNode_quadraticVariation_regular_tangentStep
        (z := z) hlam hdet henergy hdetNext henergyNext,
      sixNode_energyVariation_regular_tangentStep
        (z := z) hdet henergy hdetNext] at hraw
  simpa [sixNodeTangentOrbitCubicVariation,
    sixNodeTangentOrbitQuadraticVariation,
    sixNodeTangentOrbitNormalVariation, sixNodeTangentOrbitEnergyVariation,
    sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using hraw

/-- The differentiated factor identity at phase one, reduced to the same
boundary-regular two-cycle. -/
theorem sixNode_tangentOrbit_factorPhase_one_identity_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeTangentOrbitQuadraticVariation lam w z 1 +
        sixNodeExplicitRecoveredQuadratic lam w *
          (sixNodeTangentOrbitCubicVariation lam w z 1 *
              sixNodeCanonicalCubic lam w +
            sixNodeCanonicalCubic lam (threeStepWeightMap lam w) *
              sixNodeTangentOrbitCubicVariation lam w z 2) =
      sixNodeNodalPolynomial lam *
          sixNodeTangentOrbitNormalVariation lam w z 1 +
        Polynomial.C (sixNodeTangentOrbitEnergyVariation lam w z 2) *
          sixNodeExplicitRecoveredQuadratic lam w +
        Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeTangentOrbitQuadraticVariation lam w z 2 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let w₁ := T w
  let z₁ := (fderiv ℝ T w) z
  have hreturnRaw :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hreturn : T w₁ = w := by
    simpa [T, w₁, threeStepWeightReturn] using hreturnRaw
  have hreturn' : threeStepWeightMap lam w₁ = w := by
    simpa [T] using hreturn
  have hdetTwo : (finiteMomentGram 3 lam (T w₁)).det ≠ 0 := by
    rw [hreturn]
    exact hdet
  have henergyTwo : threeStepWeightEnergy lam (T w₁) ≠ 0 := by
    rw [hreturn]
    exact henergy
  have hfixed₁ := sixNode_reversed_fixedSheet_of_regular_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  obtain ⟨hHnext, hKnext, _hUbase⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed
  have hraw := sixNode_fixedSheet_factor_directional_identity_of_regular
    (lam := lam) (w := w₁) (z := z₁) hlam
      hdetNext henergyNext hdetTwo henergyTwo hfixed₁
  rw [hHnext, hKnext, hreturn',
      sixNode_cubicVariation_regular_tangentStep
        (lam := lam) (w := w₁) (z := z₁)
          hdetNext henergyNext hdetTwo,
      sixNode_quadraticVariation_regular_tangentStep
        (lam := lam) (w := w₁) (z := z₁) hlam
          hdetNext henergyNext hdetTwo henergyTwo,
      sixNode_energyVariation_regular_tangentStep
        (lam := lam) (w := w₁) (z := z₁)
          hdetNext henergyNext hdetTwo] at hraw
  simpa [w₁, z₁, T, sixNodeTangentOrbitCubicVariation,
    sixNodeTangentOrbitQuadraticVariation,
    sixNodeTangentOrbitNormalVariation, sixNodeTangentOrbitEnergyVariation,
    sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using hraw

/-- The two polynomial relations behind the collision-safe triangular
shear.  Common factors of the two cubics never enter the proof. -/
theorem sixNode_quadraticVariation_tangentPhase_relations_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeFactorRemainder (sixNodeExplicitRecoveredQuadratic lam w)
          (sixNodeNodalPolynomial lam *
            sixNodeTangentOrbitNormalVariation lam w z 0) =
        Polynomial.C (threeStepWeightEnergy lam w) *
          (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
            sixNodeTangentOrbitQuadraticVariation lam w z 1) ∧
      sixNodeTangentOrbitQuadraticVariation lam w z 2 -
          sixNodeTangentOrbitQuadraticVariation lam w z 1 =
        sixNodeTangentOrbitQuadraticVariation lam w z 1 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0 := by
  let A := sixNodeTangentOrbitCubicVariation lam w z 0 *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w) +
    sixNodeCanonicalCubic lam w *
      sixNodeTangentOrbitCubicVariation lam w z 1
  have hphase₀ := sixNode_tangentOrbit_factorPhase_zero_identity_of_regular
    (z := z) hlam hdet henergy hdetNext henergyNext hfixed
  have hphase₁raw :=
    sixNode_tangentOrbit_factorPhase_one_identity_of_regular
      (z := z) hlam hdet henergy hdetNext henergyNext hfixed
  rw [sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase_of_regular
        (z := z) hlam hdet henergy hdetNext henergyNext hfixed] at hphase₁raw
  have hphase₁ :
      Polynomial.C (threeStepWeightEnergy lam w) *
            sixNodeTangentOrbitQuadraticVariation lam w z 1 +
          sixNodeExplicitRecoveredQuadratic lam w * A =
        sixNodeNodalPolynomial lam *
            sixNodeTangentOrbitNormalVariation lam w z 1 +
          Polynomial.C (sixNodeTangentOrbitEnergyVariation lam w z 2) *
            sixNodeExplicitRecoveredQuadratic lam w +
          Polynomial.C (threeStepWeightEnergy lam w) *
            sixNodeTangentOrbitQuadraticVariation lam w z 2 := by
    simpa only [A, mul_comm, add_comm] using hphase₁raw
  exact sixNode_quadraticVariation_phaseAlgebra
    henergy
    (sixNodeNodalPolynomial_isMonicOfDegree lam)
    (sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    (by simpa only [A] using hphase₀) hphase₁

/-- Exact `-2/H` quadratic shear on every regular fixed factorization,
including common-root collisions and two-weight boundary incidences. -/
theorem sixNode_quadraticVariation_tangentOrbitTwoStep_shear_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitQuadraticVariation lam w z 2 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0 =
      Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        sixNodeFactorRemainder (sixNodeExplicitRecoveredQuadratic lam w)
          (sixNodeNodalPolynomial lam *
            sixNodeTangentOrbitNormalVariation lam w z 0) := by
  have hrelations :=
    sixNode_quadraticVariation_tangentPhase_relations_of_regular
      (z := z) hlam hdet henergy hdetNext henergyNext hfixed
  have hrem := hrelations.1
  have hrec := hrelations.2
  have hscale :
      Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
          Polynomial.C (threeStepWeightEnergy lam w) =
        Polynomial.C (-(2 : ℝ)) := by
    rw [← Polynomial.C_mul]
    congr 1
    field_simp [henergy]
  calc
    _ = (sixNodeTangentOrbitQuadraticVariation lam w z 2 -
          sixNodeTangentOrbitQuadraticVariation lam w z 1) +
        (sixNodeTangentOrbitQuadraticVariation lam w z 1 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0) := by abel
    _ = (sixNodeTangentOrbitQuadraticVariation lam w z 1 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0) +
        (sixNodeTangentOrbitQuadraticVariation lam w z 1 -
          sixNodeTangentOrbitQuadraticVariation lam w z 0) := by rw [hrec]
    _ = Polynomial.C (-(2 : ℝ)) *
        (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
          sixNodeTangentOrbitQuadraticVariation lam w z 1) := by
      rw [show Polynomial.C (-(2 : ℝ)) = -(2 : Polynomial ℝ) by
        simp only [map_neg, Polynomial.C_ofNat]]
      ring
    _ = (Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
          Polynomial.C (threeStepWeightEnergy lam w)) *
        (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
          sixNodeTangentOrbitQuadraticVariation lam w z 1) := by rw [hscale]
    _ = Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        (Polynomial.C (threeStepWeightEnergy lam w) *
          (sixNodeTangentOrbitQuadraticVariation lam w z 0 -
            sixNodeTangentOrbitQuadraticVariation lam w z 1)) := by
      rw [mul_assoc]
    _ = _ := by rw [← hrem]

/-- The derivative of the two-block recovered quadratic is the
phase-two tangent-orbit jet under the same collision-regular hypotheses. -/
theorem sixNode_quadraticVariation_return_eq_tangentOrbit_two_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightReturn lam v)) w z =
      sixNodeTangentOrbitQuadraticVariation lam w z 2 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let KF : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitRecoveredQuadratic lam
  let w₁ := T w
  let z₁ := (fderiv ℝ T w) z
  have hreturnRaw := threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
    hlam hdet henergy hdetNext henergyNext hfixed
  have hreturn : T w₁ = w := by
    simpa [w₁, T, threeStepWeightReturn] using hreturnRaw
  have hdetTwo : (finiteMomentGram 3 lam (T w₁)).det ≠ 0 := by
    rw [hreturn]
    exact hdet
  have henergyTwo : threeStepWeightEnergy lam (T w₁) ≠ 0 := by
    rw [hreturn]
    exact henergy
  have hT₀ : DifferentiableAt ℝ T w :=
    (contDiffAt_threeStepWeightMap lam hdet henergy).differentiableAt
      (by simp)
  have hT₁ : DifferentiableAt ℝ T w₁ :=
    (contDiffAt_threeStepWeightMap lam hdetNext henergyNext).differentiableAt
      (by simp)
  have hKT₁ (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ ((KF ∘ T) v).coeff (j : ℕ)) w₁ := by
    change DifferentiableAt ℝ
      ((fun v ↦ (KF v).coeff (j : ℕ)) ∘ T) w₁
    have houter : DifferentiableAt ℝ
        (fun v ↦ (KF v).coeff (j : ℕ)) (T w₁) := by
      rw [hreturn]
      exact (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
        hlam hdet henergy j).differentiableAt (by simp)
    exact houter.comp w₁ hT₁
  have hchain := sixNodeMonicQuadraticDirectionalVariation_comp
    (G := T) (K := KF ∘ T) (w := w) (z := z) hT₀ hKT₁
  have hnext := sixNode_quadraticVariation_regular_tangentStep
    (lam := lam) (w := w₁) (z := z₁) hlam
      hdetNext henergyNext hdetTwo henergyTwo
  calc
    _ = sixNodeMonicQuadraticDirectionalVariation ((KF ∘ T) ∘ T) w z := by
      rfl
    _ = sixNodeMonicQuadraticDirectionalVariation
        (fun v ↦ KF (T v)) w₁ z₁ := by
      simpa only [Function.comp_def] using hchain
    _ = sixNodeMonicQuadraticDirectionalVariation KF (T w₁)
        ((fderiv ℝ T w₁) z₁) := by simpa [KF, T] using hnext
    _ = _ := by rfl

/-- Collision-safe coefficient-level residual identity for the actual
two-block return.  Unlike the clean version, the statement has no
`IsCoprime` premise and therefore remains meaningful when the factor chart
itself is singular. -/
theorem sixNode_quadraticVariation_tangentTwoStep_shear_of_regular
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let K := sixNodeExplicitRecoveredQuadratic lam w
    let u := sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w z
    sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightReturn lam v)) w z -
        sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam) w z =
      Polynomial.C (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        sixNodeFactorRemainder K (sixNodeNodalPolynomial lam * u) := by
  dsimp only
  rw [sixNode_quadraticVariation_return_eq_tangentOrbit_two_of_regular
    (z := z) hlam hdet henergy hdetNext henergyNext hfixed]
  simpa [sixNodeTangentOrbitQuadraticVariation,
    sixNodeTangentOrbitNormalVariation, sixNodeCanonicalWeightOrbit,
    sixNodeCanonicalWeightTangentOrbit] using
      sixNode_quadraticVariation_tangentOrbitTwoStep_shear_of_regular
        (z := z) hlam hdet henergy hdetNext henergyNext hfixed

/-- Root-evaluation form of the collision-safe residual.  This is the
primary first-jet identity in intrinsic normal coordinates, before choosing
any (possibly singular) inverse chart. -/
theorem sixNode_quadraticVariation_tangentTwoStep_shear_eval_of_regular
    {lam w z : Fin 6 → ℝ} {t : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (ht : (sixNodeExplicitRecoveredQuadratic lam w).eval t = 0) :
    (sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightReturn lam v)) w z -
        sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam) w z).eval t =
      (-(2 : ℝ) / threeStepWeightEnergy lam w) *
        (sixNodeNodalPolynomial lam).eval t *
          (sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z).eval t := by
  have hshear := sixNode_quadraticVariation_tangentTwoStep_shear_of_regular
    (z := z) hlam hdet henergy hdetNext henergyNext hfixed
  have heval := congrArg (fun P : Polynomial ℝ ↦ P.eval t) hshear
  rw [Polynomial.eval_sub, Polynomial.eval_mul,
    sixNodeFactorRemainder_eval_of_root ht,
    Polynomial.eval_mul] at heval
  simpa [mul_assoc] using heval

/-- At a common root of the recovered quadratic and the fixed nodal
polynomial, the scalar first jet of the actual return residual vanishes in
every ambient weight direction.  This is the collision extension of the
principal first-jet cancellation and does not use a factor-chart inverse. -/
theorem sixNode_quadraticVariation_tangentTwoStep_eval_eq_zero_of_commonRoot
    {lam w z : Fin 6 → ℝ} {t : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (htK : (sixNodeExplicitRecoveredQuadratic lam w).eval t = 0)
    (htD : (sixNodeNodalPolynomial lam).eval t = 0) :
    (sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightReturn lam v)) w z -
        sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam) w z).eval t = 0 := by
  rw [sixNode_quadraticVariation_tangentTwoStep_shear_eval_of_regular
    (z := z) hlam hdet henergy hdetNext henergyNext hfixed htK, htD]
  ring

/-- Polynomial form of the common-root cancellation: the affine first
variation of the return residual retains the collision factor `X - t`.
This is useful before choosing any coordinates transverse to the singular
factor-product map. -/
theorem sixNode_X_sub_C_dvd_quadraticVariation_tangentTwoStep_of_commonRoot
    {lam w z : Fin 6 → ℝ} {t : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (htK : (sixNodeExplicitRecoveredQuadratic lam w).eval t = 0)
    (htD : (sixNodeNodalPolynomial lam).eval t = 0) :
    Polynomial.X - Polynomial.C t ∣
      sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
            (threeStepWeightReturn lam v)) w z -
        sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic lam) w z := by
  exact Polynomial.dvd_iff_isRoot.mpr
    (sixNode_quadraticVariation_tangentTwoStep_eval_eq_zero_of_commonRoot
      (z := z) hlam hdet henergy hdetNext henergyNext hfixed htK htD)

/-- The collision cancellation specialized to the completion-cluster
fixed-pair package.  It applies at every zero support coordinate; in the
six-node completion geometry these are precisely selected from the four
canonical interior indices. -/
theorem SixNodeCompletionClusterFixedPairData.quadraticVariation_tangentTwoStep_eval_eq_zero
    {mu w : Fin 6 → ℝ} {P Q : Polynomial ℝ} {H : ℝ}
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hmu : Function.Injective mu) (hH : H ≠ 0)
    {i : Fin 6} (hwi : w i = 0) (z : Fin 6 → ℝ) :
    (sixNodeMonicQuadraticDirectionalVariation
          (fun v ↦ sixNodeExplicitRecoveredQuadratic mu
            (threeStepWeightReturn mu v)) w z -
        sixNodeMonicQuadraticDirectionalVariation
          (sixNodeExplicitRecoveredQuadratic mu) w z).eval (mu i) = 0 := by
  have henergy : threeStepWeightEnergy mu w ≠ 0 := by
    rw [d.energy_eq]
    exact hH
  have htK : (sixNodeExplicitRecoveredQuadratic mu w).eval (mu i) = 0 := by
    rw [d.recovered_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rcases (d.zero_iff i).mp hwi with hi | hi
    · rw [hi, sub_self, zero_mul]
    · rw [hi, sub_self, mul_zero]
  exact
    sixNode_quadraticVariation_tangentTwoStep_eval_eq_zero_of_commonRoot
      hmu d.det_ne henergy d.next_det_ne d.next_energy_pos.ne'
        d.fixedSheet htK (sixNodeNodalPolynomial_eval_node mu i)

/-! ## The fully tied factor is first-order singular

When the two cubic factors agree, the clean-coordinate failure is larger
than a one-dimensional factorization kernel.  The following lemmas make
that obstruction intrinsic: on the retained two-face tangent, one step is
`-id` and the affine-normal differential vanishes identically.  Thus no
choice of a passive third functional can turn the two moving normal values
into a rank-two coordinate pair at a fully self-dual base. -/

/-- Coefficientwise derivative of one squared-weight update under exactly
the two regular denominators used by its explicit formula. -/
theorem sixNode_threeStepWeightMap_fderiv_apply_of_regular
    {lam w z : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (i : Fin 6) :
    (fderiv ℝ (threeStepWeightMap lam) w z) i =
      (z i * (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2 +
          2 * w i * (sixNodeCanonicalCubic lam w).eval (lam i) *
            (sixNodeCubicDirectionalVariation
              (sixNodeCanonicalCubic lam) w z).eval (lam i)) /
          threeStepWeightEnergy lam w -
        w i * (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2 *
          (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z /
          threeStepWeightEnergy lam w ^ 2 := by
  have hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree
        (sixNodeCanonicalCubic lam (sixNodeAffineWeightLine w z s)) 3 :=
    Filter.Eventually.of_forall fun _ ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hPdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt (by simp)
  have hp := hasDerivAt_monicCubicFamily_eval_alongLine
    hmono hPdiff (lam i)
  have hnum :=
    (hasDerivAt_sixNodeAffineWeightLine_apply w z i).mul (hp.pow 2)
  have hHdiff : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v) w :=
    (contDiffAt_threeStepWeightEnergy lam hdet).differentiableAt (by simp)
  have hHline :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hHdiff
  have henergyLine :
      threeStepWeightEnergy lam (sixNodeAffineWeightLine w z 0) ≠ 0 := by
    simpa using henergy
  have hquot := hnum.div hHline henergyLine
  have hmapdiff : DifferentiableAt ℝ (threeStepWeightMap lam) w :=
    (contDiffAt_threeStepWeightMap lam hdet henergy).differentiableAt (by simp)
  have hscalarDiff : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightMap lam v i) w := by
    change DifferentiableAt ℝ
      ((fun v : Fin 6 → ℝ ↦ v i) ∘ threeStepWeightMap lam) w
    exact (differentiableAt_apply i _).comp w hmapdiff
  have hactual :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hscalarDiff
  have hfunEq :
      (fun s ↦ threeStepWeightMap lam
        (sixNodeAffineWeightLine w z s) i) =ᶠ[nhds 0]
      ((fun s ↦ sixNodeAffineWeightLine w z s i) *
        (fun s ↦ (sixNodeCanonicalCubic lam
          (sixNodeAffineWeightLine w z s)).eval (lam i)) ^ 2 /
        fun s ↦ threeStepWeightEnergy lam
          (sixNodeAffineWeightLine w z s)) := by
    filter_upwards [] with s
    simp [threeStepWeightMap, sixNodeCanonicalCubic_eval]
  have hderiv := hactual.unique (hquot.congr_of_eventuallyEq hfunEq)
  have happly :
      (fderiv ℝ (fun v ↦ threeStepWeightMap lam v i) w) z =
        (fderiv ℝ (threeStepWeightMap lam) w z) i := by
    have happ := congrArg (fun L ↦ L z) (fderiv_apply hmapdiff i)
    simpa using happ
  rw [happly] at hderiv
  simp only [sixNodeAffineWeightLine_zero, Pi.pow_apply, Pi.mul_apply] at hderiv
  convert hderiv using 1 <;> (field_simp [henergy] <;> ring)

/-- The derivative of a regular normalized update has total mass zero.
This version does not assume positivity of the boundary weight. -/
theorem sixNode_threeStepWeightMap_fderiv_sum_zero_of_regular
    {lam w z : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0) :
    ∑ i : Fin 6, (fderiv ℝ (threeStepWeightMap lam) w z) i = 0 := by
  let line := sixNodeAffineWeightLine w z
  have hline : Tendsto line (nhds 0) (nhds w) := by
    simpa [line] using
      (hasDerivAt_sixNodeAffineWeightLine w z).continuousAt.tendsto
  have hregular : ∀ᶠ s in nhds (0 : ℝ),
      threeStepWeightEnergy lam (line s) ≠ 0 := by
    have ht :=
      (contDiffAt_threeStepWeightEnergy lam hdet).continuousAt.tendsto.comp
        hline
    exact ht.eventually (eventually_ne_nhds henergy)
  have hmapdiff : DifferentiableAt ℝ (threeStepWeightMap lam) w :=
    (contDiffAt_threeStepWeightMap lam hdet henergy).differentiableAt (by simp)
  have hterm (i : Fin 6) : HasDerivAt
      (fun s ↦ threeStepWeightMap lam (line s) i)
      ((fderiv ℝ (threeStepWeightMap lam) w z) i) 0 := by
    have hscalar : DifferentiableAt ℝ
        (fun v ↦ threeStepWeightMap lam v i) w := by
      change DifferentiableAt ℝ
        ((fun v : Fin 6 → ℝ ↦ v i) ∘ threeStepWeightMap lam) w
      exact (differentiableAt_apply i _).comp w hmapdiff
    have hraw :=
      DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        (z := z) hscalar
    have happly :
        (fderiv ℝ (fun v ↦ threeStepWeightMap lam v i) w) z =
          (fderiv ℝ (threeStepWeightMap lam) w z) i := by
      have happ := congrArg (fun L ↦ L z) (fderiv_apply hmapdiff i)
      simpa using happ
    simpa [line, happly] using hraw
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 6)))
    (fun i _ ↦ hterm i)
  have heq :
      (∑ i : Fin 6, fun s ↦ threeStepWeightMap lam (line s) i) =ᶠ[nhds 0]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [hregular] with s hs
    simpa only [Finset.sum_apply] using threeStepWeightMap_sum hs
  have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) 1
  exact hsum.unique (hconst.congr_of_eventuallyEq heq)

/-- Keeping both zero weights fixed makes the recovered monic quadratic
first variation vanish, without any condition on the cubic factors. -/
theorem sixNode_recoveredQuadraticVariation_eq_zero_of_retained
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (z : sixNodeSignedEndpointRetainedTangent gamma beta) :
    sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) base z.1 = 0 := by
  let dK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) base z.1
  have hKbase :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hKgamma :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam gamma) = 0 := by
    rw [hKbase]
    simp
  have hKbeta :
      (sixNodeExplicitRecoveredQuadratic lam base).eval (lam beta) = 0 := by
    rw [hKbase]
    simp
  have hdKgamma : dK.eval (lam gamma) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy gamma
    rw [z.property.2.1, hbaseGamma, hKgamma] at hi
    simp only [zero_mul, zero_add] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam gamma ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam gamma)
    exact (mul_eq_zero.mp (by simpa [dK, mul_assoc] using hi.symm)).resolve_left
      hcoeff
  have hdKbeta : dK.eval (lam beta) = 0 := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy beta
    rw [z.property.2.2, hbaseBeta, hKbeta] at hi
    simp only [zero_mul, zero_add] at hi
    have hcoeff : threeStepWeightEnergy lam base *
        sixNodeNodalWeight lam beta ≠ 0 :=
      mul_ne_zero henergy (sixNode_nodalWeight_ne_zero hlam beta)
    exact (mul_eq_zero.mp (by simpa [dK, mul_assoc] using hi.symm)).resolve_left
      hcoeff
  have hform := affinePolynomial_eq_of_two_evals
    (R := dK)
    (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
    (hlam.ne hgb)
  rw [hdKgamma, hdKbeta] at hform
  simpa [dK] using hform

/-- On the regular two-face locus, the exact two-block return preserves the
entire recovered quadratic, independently of any relation between the two
cubic factors.  Thus all motion tangent to the fully tied fixed stratum is
invisible to the two labelled roots; only transverse endpoint motion can
drive root drift. -/
theorem sixNode_return_recoveredQuadratic_eq_current_of_two_zero_nodes
    {lam w : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hwGamma : w gamma = 0) (hwBeta : w beta = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetReturn :
      (finiteMomentGram 3 lam (threeStepWeightReturn lam w)).det ≠ 0)
    (henergyReturn :
      threeStepWeightEnergy lam (threeStepWeightReturn lam w) ≠ 0) :
    sixNodeExplicitRecoveredQuadratic lam (threeStepWeightReturn lam w) =
      sixNodeExplicitRecoveredQuadratic lam w := by
  have hwReturnGamma : threeStepWeightReturn lam w gamma = 0 :=
    threeStepWeightReturn_zero_of_zero hwGamma
  have hwReturnBeta : threeStepWeightReturn lam w beta = 0 :=
    threeStepWeightReturn_zero_of_zero hwBeta
  calc
    sixNodeExplicitRecoveredQuadratic lam (threeStepWeightReturn lam w) =
        (Polynomial.X - Polynomial.C (lam gamma)) *
          (Polynomial.X - Polynomial.C (lam beta)) :=
      sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
        hlam hdetReturn henergyReturn hgb hwReturnGamma hwReturnBeta
    _ = sixNodeExplicitRecoveredQuadratic lam w :=
      (sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
        hlam hdet henergy hgb hwGamma hwBeta).symm

/-- Coefficient/root-function form of exact two-face invariance. -/
theorem sixNode_return_recoveredQuadratic_rootFunctions_eq_current_of_two_zero_nodes
    {lam w : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hwGamma : w gamma = 0) (hwBeta : w beta = 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetReturn :
      (finiteMomentGram 3 lam (threeStepWeightReturn lam w)).det ≠ 0)
    (henergyReturn :
      threeStepWeightEnergy lam (threeStepWeightReturn lam w) ≠ 0) :
    sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)) =
        sixNodeLowerRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w) ∧
      sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam
            (threeStepWeightReturn lam w)) =
        sixNodeUpperRootOfCoefficients
          (sixNodeExplicitRecoveredQuadraticCoefficients lam w) := by
  have hK := sixNode_return_recoveredQuadratic_eq_current_of_two_zero_nodes
    hlam hgb hwGamma hwBeta hdet henergy hdetReturn henergyReturn
  have hcoeff :
      sixNodeExplicitRecoveredQuadraticCoefficients lam
          (threeStepWeightReturn lam w) =
        sixNodeExplicitRecoveredQuadraticCoefficients lam w := by
    funext i
    exact congrArg (fun K : Polynomial ℝ ↦ K.coeff (i : ℕ)) hK
  exact ⟨by rw [hcoeff], by rw [hcoeff]⟩

/-- If the two factors of a regular fixed sheet coincide, the normalized
one-step weight map fixes the base point. -/
theorem threeStepWeightMap_eq_self_of_regular_selfDual_fixedSheet
    {lam w : Fin 6 → ℝ}
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeCanonicalCubic lam w) :
    threeStepWeightMap lam w = w := by
  funext i
  have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
  rw [hself] at hprod
  unfold threeStepWeightMap
  rw [← sixNodeCanonicalCubic_eval]
  apply (div_eq_iff henergy).2
  rw [← hprod]
  ring

/-- At a fully self-dual two-face fixed sheet, one normalized block acts as
`-id` on every retained tangent and the current energy is stationary. -/
theorem sixNode_selfDual_tangentStep_eq_neg_of_retained
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (z : sixNodeSignedEndpointRetainedTangent gamma beta) :
    (fderiv ℝ (threeStepWeightMap lam) base) z.1 = -z.1 ∧
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) base) z.1 = 0 := by
  let P := sixNodeCanonicalCubic lam base
  let K := sixNodeExplicitRecoveredQuadratic lam base
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) base z.1
  let H := threeStepWeightEnergy lam base
  let dH := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) base) z.1
  let z₁ := (fderiv ℝ (threeStepWeightMap lam) base) z.1
  have hdK := sixNode_recoveredQuadraticVariation_eq_zero_of_retained
    hlam hgb hbaseGamma hbaseBeta hdet henergy z
  have hP2 (i : Fin 6) : P.eval (lam i) ^ 2 = H := by
    have hi := sixNode_product_at_nodes_of_fixedSheet hfixed i
    rw [hself] at hi
    simpa [P, H, pow_two] using hi
  have hrec₀ (i : Fin 6) :
      base i * P.eval (lam i) =
        H * sixNodeNodalWeight lam i * K.eval (lam i) := by
    simpa [P, K, H] using
      sixNode_explicit_recovery_identity_of_regular
        hlam hdet henergy i
  have hrec₁ (i : Fin 6) :
      z.1 i * P.eval (lam i) + base i * p.eval (lam i) =
        dH * sixNodeNodalWeight lam i * K.eval (lam i) := by
    have hi := sixNode_explicit_recovery_directional_identity_of_regular
      (z := z.1) hlam hdet henergy i
    rw [hdK] at hi
    simpa [P, K, p, H, dH] using hi
  have hunit (i : Fin 6) :
      sixNodeNodalWeight lam i * K.eval (lam i) * P.eval (lam i) =
        base i := by
    have hi := congrArg (fun r : ℝ ↦ r * P.eval (lam i)) (hrec₀ i)
    have hi' : H * base i = H *
        (sixNodeNodalWeight lam i * K.eval (lam i) * P.eval (lam i)) := by
      calc
        H * base i = base i * P.eval (lam i) ^ 2 := by rw [hP2 i]; ring
        _ = H * sixNodeNodalWeight lam i * K.eval (lam i) *
              P.eval (lam i) := by simpa [mul_assoc, pow_two] using hi
        _ = H * (sixNodeNodalWeight lam i * K.eval (lam i) *
              P.eval (lam i)) := by ring
    exact (mul_left_cancel₀ henergy hi').symm
  have haux (i : Fin 6) :
      z.1 i * H + base i * P.eval (lam i) * p.eval (lam i) =
        dH * base i := by
    have hi := congrArg (fun r : ℝ ↦ r * P.eval (lam i)) (hrec₁ i)
    calc
      z.1 i * H + base i * P.eval (lam i) * p.eval (lam i) =
          z.1 i * P.eval (lam i) ^ 2 +
            base i * p.eval (lam i) * P.eval (lam i) := by
              rw [hP2 i]
              ring
      _ = (z.1 i * P.eval (lam i) + base i * p.eval (lam i)) *
            P.eval (lam i) := by ring
      _ = dH * (sixNodeNodalWeight lam i * K.eval (lam i) *
            P.eval (lam i)) := by simpa [mul_assoc] using hi
      _ = dH * base i := by rw [hunit i]
  have hpoint (i : Fin 6) :
      H * z₁ i = -H * z.1 i + dH * base i := by
    have hupdate := sixNode_threeStepWeightMap_fderiv_apply_of_regular
      (z := z.1) hdet henergy i
    change z₁ i = _ at hupdate
    rw [show threeStepWeightEnergy lam base = H by rfl,
      show sixNodeCanonicalCubic lam base = P by rfl,
      show sixNodeCubicDirectionalVariation
        (sixNodeCanonicalCubic lam) base z.1 = p by rfl,
      show (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) base) z.1 =
        dH by rfl,
      hP2 i] at hupdate
    rw [hupdate]
    field_simp [H, henergy]
    nlinarith [haux i]
  have hz₁sum : ∑ i : Fin 6, z₁ i = 0 := by
    simpa [z₁] using
      sixNode_threeStepWeightMap_fderiv_sum_zero_of_regular
        (z := z.1) hdet henergy
  have hsumpoint : H * (∑ i : Fin 6, z₁ i) =
      -H * (∑ i : Fin 6, z.1 i) + dH * (∑ i : Fin 6, base i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact hpoint i
  have hdH : dH = 0 := by
    rw [hz₁sum, z.property.1, hsum] at hsumpoint
    simpa using hsumpoint.symm
  have hz₁ : z₁ = -z.1 := by
    have hH : H ≠ 0 := by simpa [H] using henergy
    funext i
    apply (mul_left_cancel₀ hH)
    rw [hpoint i, hdH]
    simp
  exact ⟨by simpa [z₁] using hz₁, by simpa [dH] using hdH⟩

/-- The fully self-dual stratum has rank-zero affine-normal differential on
the retained tangent.  This is the precise obstruction to using the two
moving normal values as local coordinates there. -/
theorem sixNode_selfDual_normalVariation_eq_zero_of_retained
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (z : sixNodeSignedEndpointRetainedTangent gamma beta) :
    sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) base z.1 = 0 := by
  let p := sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam) base z.1
  let q := sixNodeCubicDirectionalVariation
    (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v))
      base z.1
  let dK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) base z.1
  let dK₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam v)) base z.1
  let dU := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) base z.1
  let eta := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
    (threeStepWeightMap lam v)) base) z.1
  have hw₁ := threeStepWeightMap_eq_self_of_regular_selfDual_fixedSheet
    henergy hfixed hself
  obtain ⟨hz₁, hdH⟩ := sixNode_selfDual_tangentStep_eq_neg_of_retained
    hlam hgb hbaseGamma hbaseBeta hdet henergy hsum hfixed hself z
  have hdKzero : dK = 0 := by
    simpa [dK] using
      sixNode_recoveredQuadraticVariation_eq_zero_of_retained
        hlam hgb hbaseGamma hbaseBeta hdet henergy z
  have hq : q = -p := by
    have hstep := sixNode_cubicVariation_regular_tangentStep
      (z := z.1) hdet henergy hdetNext
    rw [hw₁, hz₁] at hstep
    change sixNodeCubicDirectionalVariation
        (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v))
          base z.1 =
      -sixNodeCubicDirectionalVariation
        (sixNodeCanonicalCubic lam) base z.1
    rw [hstep]
    simp [sixNodeCubicDirectionalVariation]
    ring
  have hdK₁zero : dK₁ = 0 := by
    have hstep := sixNode_quadraticVariation_regular_tangentStep
      (z := z.1) hlam hdet henergy hdetNext henergyNext
    rw [hw₁, hz₁] at hstep
    change sixNodeMonicQuadraticDirectionalVariation
        (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
          (threeStepWeightMap lam v)) base z.1 = 0
    rw [hstep]
    have hneg := sixNode_recoveredQuadraticVariation_eq_zero_of_retained
      hlam hgb hbaseGamma hbaseBeta hdet henergy (-z)
    simpa [sixNodeMonicQuadraticDirectionalVariation] using hneg
  have heta : eta = 0 := by
    have hstep := sixNode_energyVariation_regular_tangentStep
      (z := z.1) hdet henergy hdetNext
    rw [hw₁, hz₁] at hstep
    change eta = _ at hstep
    rw [hstep, map_neg, hdH, neg_zero]
  have hfactor := sixNode_fixedSheet_factor_directional_identity_of_regular
    (z := z.1) hlam hdet henergy hdetNext henergyNext hfixed
  change Polynomial.C (threeStepWeightEnergy lam base) * dK +
      sixNodeExplicitRecoveredQuadratic lam base *
        (p * sixNodeCanonicalCubic lam (threeStepWeightMap lam base) +
          sixNodeCanonicalCubic lam base * q) =
    sixNodeNodalPolynomial lam * dU +
      Polynomial.C eta * sixNodeExplicitRecoveredQuadratic lam base +
      Polynomial.C (threeStepWeightEnergy lam base) * dK₁ at hfactor
  rw [hdKzero, hself, hq, heta, hdK₁zero] at hfactor
  ring_nf at hfactor
  have hproduct : sixNodeNodalPolynomial lam * dU = 0 := by
    simpa using hfactor.symm
  have hDne : sixNodeNodalPolynomial lam ≠ 0 :=
    (sixNodeNodalPolynomial_isMonicOfDegree lam).monic.ne_zero
  exact (mul_eq_zero.mp hproduct).resolve_left hDne

/-- At a fully self-dual two-face fixed sheet the two-block return
is tangent to the identity on the retained tangent. Together with the
preceding rank-zero normal theorem, this records the center direction that
must be handled dynamically rather than by a normal-coordinate inverse. -/
theorem sixNode_selfDual_return_fderiv_apply_eq_self_of_retained
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (z : sixNodeSignedEndpointRetainedTangent gamma beta) :
    (fderiv ℝ (threeStepWeightReturn lam) base) z.1 = z.1 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  have hw₁ : T base = base := by
    exact threeStepWeightMap_eq_self_of_regular_selfDual_fixedSheet
      henergy hfixed hself
  have hz₁ : (fderiv ℝ T base) z.1 = -z.1 := by
    exact (sixNode_selfDual_tangentStep_eq_neg_of_retained
      hlam hgb hbaseGamma hbaseBeta hdet henergy hsum hfixed hself z).1
  have hz₁neg : (fderiv ℝ T base) (-z).1 = -(-z).1 := by
    exact (sixNode_selfDual_tangentStep_eq_neg_of_retained
      hlam hgb hbaseGamma hbaseBeta hdet henergy hsum hfixed hself (-z)).1
  have hT₀ : DifferentiableAt ℝ T base :=
    (contDiffAt_threeStepWeightMap lam hdet henergy).differentiableAt
      (by simp)
  have hT₁ : DifferentiableAt ℝ T (T base) := by
    exact (contDiffAt_threeStepWeightMap lam hdetNext henergyNext).differentiableAt
      (by simp)
  have hchain := congrArg (fun L ↦ L z.1) (fderiv_comp base hT₁ hT₀)
  change (fderiv ℝ (T ∘ T) base) z.1 =
      (fderiv ℝ T (T base)) ((fderiv ℝ T base) z.1) at hchain
  change (fderiv ℝ (T ∘ T) base) z.1 = z.1
  rw [hchain, hw₁, hz₁]
  simpa using hz₁neg

/-- At a fully self-dual two-face fixed sheet, the exact return chord is
quadratic in every retained displacement.  This is the collision-safe
second-order replacement for the unavailable affine-normal chart: it uses
only regularity of the two block denominators and the identity first jet on
the retained tangent. -/
theorem exists_sixNode_selfDual_return_chord_quadratic_bound
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
      ∀ z : sixNodeSignedEndpointRetainedTangent gamma beta,
        ‖z.1‖ < r →
          ‖threeStepWeightReturn lam (base + z.1) - (base + z.1)‖ ≤
            C * ‖z.1‖ ^ 2 := by
  have hreturn : threeStepWeightReturn lam base = base :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixed
  have hsmooth : ContDiffAt ℝ 2 (threeStepWeightReturn lam) base :=
    (contDiffAt_threeStepWeightReturn lam hdet henergy hdetNext henergyNext).of_le
      (by norm_num)
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    ProofProject.ContDiffAt.exists_quadratic_remainder_bound hsmooth
  refine ⟨C, r, hC, hr, ?_⟩
  intro z hz
  have hderiv :
      (fderiv ℝ (threeStepWeightReturn lam) base) z.1 = z.1 :=
    sixNode_selfDual_return_fderiv_apply_eq_self_of_retained
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
        hsum hfixed hself z
  have h := hbound (base + z.1) (by simpa using hz)
  rw [hreturn, show base + z.1 - base = z.1 by abel, hderiv] at h
  calc
    ‖threeStepWeightReturn lam (base + z.1) - (base + z.1)‖ =
        ‖threeStepWeightReturn lam (base + z.1) - base - z.1‖ := by
          congr 1
          abel
    _ ≤ C * ‖z.1‖ ^ 2 := h

namespace SixNodeCompletionClusterFixedPairData

/-- A self-dual completion fixed-pair package fixes its boundary weight
already after one normalized block. -/
theorem selfDual_weightMap_eq_self
    {mu w : Fin 6 → ℝ} {P Q : Polynomial ℝ} {H : ℝ}
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hH : H ≠ 0) (hPQ : P = Q) :
    threeStepWeightMap mu w = w := by
  have henergy : threeStepWeightEnergy mu w ≠ 0 := by
    rw [d.energy_eq]
    exact hH
  have hself : sixNodeCanonicalCubic mu (threeStepWeightMap mu w) =
      sixNodeCanonicalCubic mu w := by
    calc
      sixNodeCanonicalCubic mu (threeStepWeightMap mu w) = Q :=
        d.next_cubic_eq
      _ = P := hPQ.symm
      _ = sixNodeCanonicalCubic mu w := d.cubic_eq.symm
  exact threeStepWeightMap_eq_self_of_regular_selfDual_fixedSheet
    henergy d.fixedSheet hself

/-- Completion form of the fully tied rank obstruction. -/
theorem selfDual_normalVariation_eq_zero_of_retained
    {mu w : Fin 6 → ℝ} {P Q : Polynomial ℝ} {H : ℝ}
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hmu : Function.Injective mu) (hH : H ≠ 0) (hPQ : P = Q)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (hwGamma : w gamma = 0) (hwBeta : w beta = 0)
    (z : sixNodeSignedEndpointRetainedTangent gamma beta) :
    sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal mu) w z.1 = 0 := by
  have henergy : threeStepWeightEnergy mu w ≠ 0 := by
    rw [d.energy_eq]
    exact hH
  have hself : sixNodeCanonicalCubic mu (threeStepWeightMap mu w) =
      sixNodeCanonicalCubic mu w := by
    calc
      sixNodeCanonicalCubic mu (threeStepWeightMap mu w) = Q :=
        d.next_cubic_eq
      _ = P := hPQ.symm
      _ = sixNodeCanonicalCubic mu w := d.cubic_eq.symm
  exact sixNode_selfDual_normalVariation_eq_zero_of_retained
    hmu hgb hwGamma hwBeta d.det_ne henergy d.next_det_ne
      d.next_energy_pos.ne' d.weight_sum d.fixedSheet hself z

/-- Completion center derivative: on the fully tied stratum the
two-block return has identity first jet along every retained direction. -/
theorem selfDual_return_fderiv_apply_eq_self_of_retained
    {mu w : Fin 6 → ℝ} {P Q : Polynomial ℝ} {H : ℝ}
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hmu : Function.Injective mu) (hH : H ≠ 0) (hPQ : P = Q)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (hwGamma : w gamma = 0) (hwBeta : w beta = 0)
    (z : sixNodeSignedEndpointRetainedTangent gamma beta) :
    (fderiv ℝ (threeStepWeightReturn mu) w) z.1 = z.1 := by
  have henergy : threeStepWeightEnergy mu w ≠ 0 := by
    rw [d.energy_eq]
    exact hH
  have hself : sixNodeCanonicalCubic mu (threeStepWeightMap mu w) =
      sixNodeCanonicalCubic mu w := by
    calc
      sixNodeCanonicalCubic mu (threeStepWeightMap mu w) = Q :=
        d.next_cubic_eq
      _ = P := hPQ.symm
      _ = sixNodeCanonicalCubic mu w := d.cubic_eq.symm
  exact sixNode_selfDual_return_fderiv_apply_eq_self_of_retained
    hmu hgb hwGamma hwBeta d.det_ne henergy d.next_det_ne
      d.next_energy_pos.ne' d.weight_sum d.fixedSheet hself z

/-- Completion quadratic center estimate at a fully tied fixed pair. -/
theorem exists_selfDual_return_chord_quadratic_bound
    {mu w : Fin 6 → ℝ} {P Q : Polynomial ℝ} {H : ℝ}
    (d : SixNodeCompletionClusterFixedPairData mu w P Q H)
    (hmu : Function.Injective mu) (hH : H ≠ 0) (hPQ : P = Q)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (hwGamma : w gamma = 0) (hwBeta : w beta = 0) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
      ∀ z : sixNodeSignedEndpointRetainedTangent gamma beta,
        ‖z.1‖ < r →
          ‖threeStepWeightReturn mu (w + z.1) - (w + z.1)‖ ≤
            C * ‖z.1‖ ^ 2 := by
  have henergy : threeStepWeightEnergy mu w ≠ 0 := by
    rw [d.energy_eq]
    exact hH
  have hself : sixNodeCanonicalCubic mu (threeStepWeightMap mu w) =
      sixNodeCanonicalCubic mu w := by
    calc
      sixNodeCanonicalCubic mu (threeStepWeightMap mu w) = Q :=
        d.next_cubic_eq
      _ = P := hPQ.symm
      _ = sixNodeCanonicalCubic mu w := d.cubic_eq.symm
  exact exists_sixNode_selfDual_return_chord_quadratic_bound
    hmu hgb hwGamma hwBeta d.det_ne henergy d.next_det_ne
      d.next_energy_pos.ne' d.weight_sum d.fixedSheet hself

end SixNodeCompletionClusterFixedPairData

/-! ## Collision-safe regularity of the raw outer quotients -/

/-- The lower signed-weight root increment admits a `C⁴` outer quotient
at every boundary-regular fixed sheet, including common-factor collisions.
The raw-chart theorem retained only continuity; the regular Hadamard
coefficient preserves the four derivatives needed by the nested collision
division. -/
theorem exists_sixNodeSignedEndpointLowerRootIncrement_sq_factor_contDiffAt_four
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∃ q : SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ,
      ContDiffAt ℝ 4 q 0 ∧
      ∀ᶠ p in nhds
          (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
        sixNodeSignedEndpointLowerRootIncrementParameterized
            lam base gamma beta pivot p = p.2 ^ 2 * q p := by
  let f := sixNodeSignedEndpointLowerRootIncrementParameterized
    lam base gamma beta pivot
  have hf : ContDiffAt ℝ (4 + 2) f 0 :=
    (contDiffAt_sixNodeSignedEndpointLowerRootIncrementParameterized
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
      hfixed).of_le (by norm_num)
  have hfaceRaw :=
    eventually_sixNodeSignedEndpointLowerRootIncrement_lowerFace_eq_zero
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hgp hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hfixed horder
  have hface : ∀ᶠ p : SixNodeSignedEndpointLowerPassive gamma beta
      in nhds 0, f (p, 0) = 0 := by
    simpa only [f,
      sixNodeSignedEndpointLowerRootIncrementParameterized] using hfaceRaw
  have heven :
      (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦
        f (p.1, -p.2)) =ᶠ[nhds 0] f := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRootIncrement_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2
  obtain ⟨q, hqDiff, hq⟩ :=
    exists_contDiffAt_sq_factor_last_of_even_face
      (n := 4) hf hface heven
  refine ⟨q, hqDiff, ?_⟩
  filter_upwards [hq] with p hp
  simpa only [f, smul_eq_mul] using hp

/-- Reflected `C⁴` outer quotient for the upper signed amplitude, again
without a clean-factor or coprimality assumption. -/
theorem exists_sixNodeSignedEndpointUpperRootIncrement_sq_factor_contDiffAt_four
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) :
    ∃ q : SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ,
      ContDiffAt ℝ 4 q 0 ∧
      ∀ᶠ p in nhds
          (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
        sixNodeSignedEndpointUpperRootIncrementParameterized
            lam base gamma beta pivot p = p.2 ^ 2 * q p := by
  let f := sixNodeSignedEndpointUpperRootIncrementParameterized
    lam base gamma beta pivot
  have hf : ContDiffAt ℝ (4 + 2) f 0 :=
    (contDiffAt_sixNodeSignedEndpointUpperRootIncrementParameterized
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext henergyNext
      hfixed).of_le (by norm_num)
  have hfaceRaw :=
    eventually_sixNodeSignedEndpointUpperRootIncrement_upperFace_eq_zero
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbp hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hfixed horder
  have hface : ∀ᶠ p : SixNodeSignedEndpointUpperPassive gamma beta
      in nhds 0, f (p, 0) = 0 := by
    simpa only [f,
      sixNodeSignedEndpointUpperRootIncrementParameterized] using hfaceRaw
  have heven :
      (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦
        f (p.1, -p.2)) =ᶠ[nhds 0] f := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRootIncrement_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2
  obtain ⟨q, hqDiff, hq⟩ :=
    exists_contDiffAt_sq_factor_last_of_even_face
      (n := 4) hf hface heven
  refine ⟨q, hqDiff, ?_⟩
  filter_upwards [hq] with p hp
  simpa only [f, smul_eq_mul] using hp

end

end ProofProject

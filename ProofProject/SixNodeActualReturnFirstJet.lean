module

public import ProofProject.SixNodeActualLinearizedReturn
public import ProofProject.SixNodeActualRootCurvatureBridge

@[expose] public section


/-!
# The actual clean six-node two-block first jet

This file connects the formal coefficient calculation of
`SixNodeLinearizedReturn` to the derivative of the canonical finite-moment
map. The full `(H,K,U)` derivative is a triangular shear, not the identity:
the energy and affine normal return to first order, while the recovered
quadratic has the shear from the linearized factor identity.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

/-- The tangent recursion obtained by differentiating the canonical weight
orbit one block at a time. -/
def sixNodeCanonicalWeightTangentOrbit
    (lam w z : Fin 6 → ℝ) : ℕ → Fin 6 → ℝ
  | 0 => z
  | n + 1 =>
      (fderiv ℝ (threeStepWeightMap lam)
        (sixNodeCanonicalWeightOrbit lam w n))
        (sixNodeCanonicalWeightTangentOrbit lam w z n)

@[simp]
theorem sixNodeCanonicalWeightTangentOrbit_zero
    (lam w z : Fin 6 → ℝ) :
    sixNodeCanonicalWeightTangentOrbit lam w z 0 = z := rfl

@[simp]
theorem sixNodeCanonicalWeightTangentOrbit_succ
    (lam w z : Fin 6 → ℝ) (n : ℕ) :
    sixNodeCanonicalWeightTangentOrbit lam w z (n + 1) =
      (fderiv ℝ (threeStepWeightMap lam)
        (sixNodeCanonicalWeightOrbit lam w n))
        (sixNodeCanonicalWeightTangentOrbit lam w z n) := rfl

/-- Polynomial first variation of the canonical cubic at a tangent-orbit
phase. -/
def sixNodeTangentOrbitCubicVariation
    (lam w z : Fin 6 → ℝ) (n : ℕ) : Polynomial ℝ :=
  sixNodeCubicDirectionalVariation
    (sixNodeCanonicalCubic lam)
    (sixNodeCanonicalWeightOrbit lam w n)
    (sixNodeCanonicalWeightTangentOrbit lam w z n)

/-- Scalar first variation of the canonical energy at a tangent-orbit
phase. -/
def sixNodeTangentOrbitEnergyVariation
    (lam w z : Fin 6 → ℝ) (n : ℕ) : ℝ :=
  (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v)
    (sixNodeCanonicalWeightOrbit lam w n))
    (sixNodeCanonicalWeightTangentOrbit lam w z n)

/-- Polynomial first variation of the recovered monic quadratic at a
tangent-orbit phase. -/
def sixNodeTangentOrbitQuadraticVariation
    (lam w z : Fin 6 → ℝ) (n : ℕ) : Polynomial ℝ :=
  sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam)
    (sixNodeCanonicalWeightOrbit lam w n)
    (sixNodeCanonicalWeightTangentOrbit lam w z n)

/-- Polynomial first variation of the affine factor normal at a tangent-orbit
phase. -/
def sixNodeTangentOrbitNormalVariation
    (lam w z : Fin 6 → ℝ) (n : ℕ) : Polynomial ℝ :=
  sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam)
    (sixNodeCanonicalWeightOrbit lam w n)
    (sixNodeCanonicalWeightTangentOrbit lam w z n)

/-! ## Chain rules for the polynomial first-variation packages -/

/-- Chain rule for the coefficient package representing a monic-cubic
first variation. -/
theorem sixNodeCubicDirectionalVariation_comp
    {G : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {P : (Fin 6 → ℝ) → Polynomial ℝ}
    {w z : Fin 6 → ℝ}
    (hG : DifferentiableAt ℝ G w)
    (hP : ∀ j : Fin 3,
      DifferentiableAt ℝ (fun v ↦ (P v).coeff (j : ℕ)) (G w)) :
    sixNodeCubicDirectionalVariation (P ∘ G) w z =
      sixNodeCubicDirectionalVariation P (G w) ((fderiv ℝ G w) z) := by
  have hcomp (j : ℕ) (hj : j < 3) :
      (fderiv ℝ (fun v ↦ (P (G v)).coeff j) w) z =
        (fderiv ℝ (fun v ↦ (P v).coeff j) (G w))
          ((fderiv ℝ G w) z) := by
    have h := fderiv_comp w (hP ⟨j, hj⟩) hG
    exact congrArg (fun L ↦ L z) h
  unfold sixNodeCubicDirectionalVariation
  simp only [Function.comp_apply]
  rw [hcomp 0 (by omega), hcomp 1 (by omega), hcomp 2 (by omega)]

/-- Chain rule for the coefficient package representing a monic-quadratic
first variation. -/
theorem sixNodeMonicQuadraticDirectionalVariation_comp
    {G : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {K : (Fin 6 → ℝ) → Polynomial ℝ}
    {w z : Fin 6 → ℝ}
    (hG : DifferentiableAt ℝ G w)
    (hK : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun v ↦ (K v).coeff (j : ℕ)) (G w)) :
    sixNodeMonicQuadraticDirectionalVariation (K ∘ G) w z =
      sixNodeMonicQuadraticDirectionalVariation K (G w)
        ((fderiv ℝ G w) z) := by
  have hcomp (j : ℕ) (hj : j < 2) :
      (fderiv ℝ (fun v ↦ (K (G v)).coeff j) w) z =
        (fderiv ℝ (fun v ↦ (K v).coeff j) (G w))
          ((fderiv ℝ G w) z) := by
    have h := fderiv_comp w (hK ⟨j, hj⟩) hG
    exact congrArg (fun L ↦ L z) h
  unfold sixNodeMonicQuadraticDirectionalVariation
  simp only [Function.comp_apply]
  rw [hcomp 0 (by omega), hcomp 1 (by omega)]

/-- Chain rule for the coefficient package representing an affine
polynomial first variation. -/
theorem sixNodeAffinePolynomialDirectionalVariation_comp
    {G : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {U : (Fin 6 → ℝ) → Polynomial ℝ}
    {w z : Fin 6 → ℝ}
    (hG : DifferentiableAt ℝ G w)
    (hU : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun v ↦ (U v).coeff (j : ℕ)) (G w)) :
    sixNodeAffinePolynomialDirectionalVariation (U ∘ G) w z =
      sixNodeAffinePolynomialDirectionalVariation U (G w)
        ((fderiv ℝ G w) z) := by
  have hcomp (j : ℕ) (hj : j < 2) :
      (fderiv ℝ (fun v ↦ (U (G v)).coeff j) w) z =
        (fderiv ℝ (fun v ↦ (U v).coeff j) (G w))
          ((fderiv ℝ G w) z) := by
    have h := fderiv_comp w (hU ⟨j, hj⟩) hG
    exact congrArg (fun L ↦ L z) h
  unfold sixNodeAffinePolynomialDirectionalVariation
  simp only [Function.comp_apply]
  rw [hcomp 0 (by omega), hcomp 1 (by omega)]

/-- Applied scalar chain rule, in the form used for phase energies. -/
theorem fderiv_comp_apply_sixNode
    {G : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {H : (Fin 6 → ℝ) → ℝ} {w z : Fin 6 → ℝ}
    (hG : DifferentiableAt ℝ G w)
    (hH : DifferentiableAt ℝ H (G w)) :
    (fderiv ℝ (H ∘ G) w) z =
      (fderiv ℝ H (G w)) ((fderiv ℝ G w) z) := by
  exact congrArg (fun L ↦ L z) (fderiv_comp w hH hG)

/-- The derivative of one normalized squared-weight update has zero total
mass. -/
theorem sixNode_threeStepWeightMap_fderiv_sum_zero
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    ∑ i : Fin 6, (fderiv ℝ (threeStepWeightMap lam) w z) i = 0 := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have henergy := sixNode_threeStepWeightEnergy_fderiv_apply
    (z := z) hlam hw
  have hcross := sixNode_cubicDirectionalVariation_cross_sum_zero
    (z := z) hlam hw
  simp_rw [sixNode_threeStepWeightMap_fderiv_apply
    (z := z) hlam hw]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [← Finset.sum_div]
  rw [Finset.sum_add_distrib]
  have hcrossScaled :
      ∑ i : Fin 6,
          2 * w i * (sixNodeCanonicalCubic lam w).eval (lam i) *
            (sixNodeCubicDirectionalVariation
              (sixNodeCanonicalCubic lam) w z).eval (lam i) = 0 := by
    calc
      _ = 2 * (∑ i : Fin 6,
          w i * (sixNodeCanonicalCubic lam w).eval (lam i) *
            (sixNodeCubicDirectionalVariation
              (sixNodeCanonicalCubic lam) w z).eval (lam i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [hcross]; ring
  have hHdef :
      ∑ i : Fin 6, w i *
          (sixNodeCanonicalCubic lam w).eval (lam i) ^ 2 =
        threeStepWeightEnergy lam w := by
    simp [threeStepWeightEnergy, cubicMonicEnergy,
      sixNodeCanonicalCubic_eval, threeStepWeightEval]
  rw [hcrossScaled, add_zero, ← henergy, ← Finset.sum_mul, hHdef]
  field_simp [hHpos.ne'] <;> ring

/-- At a positive fixed-sheet phase, monotonicity forces the first variation
of the next energy to equal the current energy variation in every
probability-tangent direction. -/
theorem sixNode_energyVariation_step_eq_of_positive_fixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (fderiv ℝ
        (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)) w) z =
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z := by
  let line := sixNodeAffineWeightLine w z
  let g : ℝ → ℝ :=
    (fun s ↦ threeStepWeightEnergy lam
      (threeStepWeightMap lam (line s))) -
      fun s ↦ threeStepWeightEnergy lam (line s)
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hw₁ : ∀ i, 0 < threeStepWeightMap lam w i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hmap : DifferentiableAt ℝ (threeStepWeightMap lam) w :=
    (contDiffAt_threeStepWeightMap lam hdet hHpos.ne').differentiableAt
      (by simp)
  have hH : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v) w :=
    (contDiffAt_threeStepWeightEnergy lam hdet).differentiableAt (by simp)
  have hH₁ : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v)
      (threeStepWeightMap lam w) :=
    (contDiffAt_threeStepWeightEnergy lam hdet₁).differentiableAt (by simp)
  have hnext : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)) w := by
    change DifferentiableAt ℝ
      ((fun v ↦ threeStepWeightEnergy lam v) ∘ threeStepWeightMap lam) w
    exact hH₁.comp w hmap
  have hnextLine :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hnext
  have hcurrentLine :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) hH
  have hgderiv : HasDerivAt g
      ((fderiv ℝ
          (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v)) w) z -
        (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z) 0 := by
    simpa [g, line] using hnextLine.sub hcurrentLine
  have hlineSum (s : ℝ) : ∑ i : Fin 6, line s i = 1 := by
    simp only [line, sixNodeAffineWeightLine, Finset.sum_add_distrib,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hsum, hzsum]
    ring
  have hpos := eventually_sixNodeAffineWeightLine_positive (z := z) hw
  have hregular := eventually_sixNodeAffineWeightLine_regular
    (z := z) hlam hw heval
  have hnonneg : ∀ᶠ s in nhds 0, 0 ≤ g s := by
    filter_upwards [hpos, hregular] with s hs hr
    exact sub_nonneg.mpr
      (sixNode_threeStepWeightEnergy_le_next hlam hs (hlineSum s) hr)
  have hgzero : g 0 = 0 := by
    obtain ⟨hHnext, -, -⟩ :=
      sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
    simp [g, line, hHnext]
  have hlocal : IsLocalMin g 0 := by
    show (fun _ ↦ g 0) ≤ᶠ[nhds 0] g
    filter_upwards [hnonneg] with s hs
    simpa [hgzero] using hs
  have hzero := hlocal.hasDerivAt_eq_zero hgderiv
  linarith

/-- The same energy invariance with the chain rule exposed: the energy
variation carried by the differentiated weight update equals the incoming
energy variation. -/
theorem sixNode_energyVariation_tangentStep_eq_of_positive_fixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v)
        (threeStepWeightMap lam w))
        ((fderiv ℝ (threeStepWeightMap lam) w) z) =
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z := by
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  have hw₁ : ∀ i, 0 < threeStepWeightMap lam w i := fun i ↦
    threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hmap : DifferentiableAt ℝ (threeStepWeightMap lam) w :=
    (contDiffAt_threeStepWeightMap lam hdet hHpos.ne').differentiableAt
      (by simp)
  have henergy₁ : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v)
      (threeStepWeightMap lam w) :=
    (contDiffAt_threeStepWeightEnergy lam hdet₁).differentiableAt (by simp)
  calc
    _ = (fderiv ℝ
        ((fun v ↦ threeStepWeightEnergy lam v) ∘
          threeStepWeightMap lam) w) z :=
      (fderiv_comp_apply_sixNode hmap henergy₁).symm
    _ = (fderiv ℝ
        (fun v ↦ threeStepWeightEnergy lam (threeStepWeightMap lam v))
        w) z := by rfl
    _ = _ := sixNode_energyVariation_step_eq_of_positive_fixedSheet
      hlam hw hsum hzsum hfixed

/-- The first variation of the canonical cubic returns after two blocks at a
positive fixed sheet.  The proof differentiates double orthogonality: its
right side is a sum of squares whose defect vanishes at the fixed sheet. -/
theorem sixNode_cubicVariation_twoStep_eq_of_positive_fixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval₀ : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hw₁ : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hw hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_positive_fixedSheet
    hlam hw hfixed
  have heval₁ : ∀ i,
      threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw₁ hfixed₁
  have hreturn := sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet
    hlam hw hfixed
  have hHnext :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed).1
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hH₁pos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) w :=
    contDiffAt_threeStepWeightMap lam hdet₀ hHpos.ne'
  have hreturnDiff : ContDiffAt ℝ ⊤ (threeStepWeightReturn lam) w :=
    contDiffAt_threeStepWeightReturn lam hdet₀ hHpos.ne'
      hdet₁ hH₁pos.ne'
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
  have hpos₀ := eventually_sixNodeAffineWeightLine_positive (z := z) hw
  have hreg₀ := eventually_sixNodeAffineWeightLine_regular
    (z := z) hlam hw heval₀
  have hpos₁ : ∀ᶠ s in nhds 0, ∀ i, 0 < W₁ s i := by
    filter_upwards [hpos₀, hreg₀] with s hs hr
    have hHs := sixNode_threeStepWeightEnergy_pos_of_positive hlam hs
    exact fun i ↦ threeStepWeightMap_pos (hs i) (hr i) hHs
  have hreg₁ : ∀ᶠ s in nhds 0, ∀ i,
      threeStepWeightEval lam (W₁ s) (lam i) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    have ht :=
      (contDiffAt_threeStepWeightEval lam hdet₁ (lam i)).continuousAt.tendsto
        |>.comp hW₁Tendsto
    exact ht.eventually (eventually_ne_nhds (heval₁ i))
  have hpos₂ : ∀ᶠ s in nhds 0, ∀ i, 0 < W₂ s i := by
    filter_upwards [hpos₁, hreg₁] with s hs hr
    have hHs := sixNode_threeStepWeightEnergy_pos_of_positive hlam hs
    intro i
    simpa [W₂, W₁, threeStepWeightReturn] using
      threeStepWeightMap_pos (hs i) (hr i) hHs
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
    filter_upwards [hpos₀, hpos₁, hpos₂] with s hs₀ hs₁ hs₂
    have hE₀ := sixNode_threeStepWeightEnergy_pos_of_positive hlam hs₀
    have hE₁ := sixNode_threeStepWeightEnergy_pos_of_positive hlam hs₁
    have hd₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hs₀
    have hd₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hs₁
    have hd₂ := sixNode_finiteMomentGram_three_det_ne_zero hlam hs₂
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
      hupdate₀ hupdate₁ hE₀.ne' hE₁.ne'
      horth₀' horth₁' horth₂'
    simpa [lhs, rhs, inner, A₀, A₁, A₂, H₀, H₁,
      W₁, W₂, threeStepWeightEval] using hdouble
  have hP₀diff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet₀ j).differentiableAt
      (by simp)
  have hP₁diff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam v)).coeff (j : ℕ)) w := by
    have hc := (contDiffAt_sixNodeCanonicalCubic_coeff hdet₁ j).comp w hmap
    exact hc.differentiableAt (by simp)
  have hP₂diff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam
        (threeStepWeightReturn lam v)).coeff (j : ℕ)) w := by
    have houter := contDiffAt_sixNodeCanonicalCubic_coeff hdet₀ j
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
        (fun v ↦ threeStepWeightReturn lam v i) w :=
      by
        change DifferentiableAt ℝ
          ((fun x : Fin 6 → ℝ ↦ x i) ∘ threeStepWeightReturn lam) w
        exact (differentiableAt_apply i _).comp w hcomp
    simpa [W₂, line] using
      (DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        (z := z) hscalar).differentiableAt
  have hH₀diff : DifferentiableAt ℝ H₀ 0 := by
    have hc := contDiffAt_threeStepWeightEnergy lam hdet₀
    have hh := hc.differentiableAt (by simp)
    simpa [H₀, line] using
      (DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
        (z := z) hh).differentiableAt
  have hH₁diff : DifferentiableAt ℝ H₁ 0 := by
    have hh : DifferentiableAt ℝ
        (fun v ↦ threeStepWeightEnergy lam
          (threeStepWeightMap lam v)) w :=
      by
        have hc := (contDiffAt_threeStepWeightEnergy lam hdet₁).comp w hmap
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
        first | rfl | simp [line, hdefect₀ i] | ring
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 6)))
      (fun i _ ↦ hterm i)
    simpa only [inner, Finset.sum_const_zero] using hsum
  have hrhs (j : Fin 3) : HasDerivAt (rhs j) 0 0 := by
    have hpref : DifferentiableAt ℝ
        (fun s ↦ -(H₀ s * H₁ s)⁻¹) 0 := by
      exact ((hH₀diff.mul hH₁diff).inv (by
        simp [H₀, H₁, W₁, line, hHnext, hHpos.ne'])).neg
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
  have hc : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet₀ hmul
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

/-- Chain-rule form of the preceding theorem: the cubic first variation
transported through the two differentiated weight updates returns to its
incoming value. -/
theorem sixNode_cubicVariation_tangentTwoStep_eq_of_positive_fixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  have hw₁ : ∀ i, 0 < w₁ i := fun i ↦ by
    dsimp [w₁, T]
    exact threeStepWeightMap_pos (hw i) (heval i) hHpos
  have hreturn : w₂ = w := by
    simpa [w₂, w₁, T, threeStepWeightReturn] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hH₁pos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hT₀ : DifferentiableAt ℝ T w :=
    (contDiffAt_threeStepWeightMap lam hdet₀ hHpos.ne').differentiableAt
      (by simp)
  have hT₁ : DifferentiableAt ℝ T w₁ :=
    (contDiffAt_threeStepWeightMap lam hdet₁ hH₁pos.ne').differentiableAt
      (by simp)
  have hP₂ (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (P v).coeff (j : ℕ)) w₂ := by
    rw [hreturn]
    exact (contDiffAt_sixNodeCanonicalCubic_coeff hdet₀ j).differentiableAt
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
    sixNode_cubicVariation_twoStep_eq_of_positive_fixedSheet
      (z := z) hlam hw hfixed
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
          (threeStepWeightReturn lam v)) w z := by
      rfl
    _ = _ := hcomposite

/-- Even cubic phase jet of the canonical tangent orbit. -/
theorem sixNodeTangentOrbitCubicVariation_two_eq_zeroPhase
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitCubicVariation lam w z 2 =
      sixNodeTangentOrbitCubicVariation lam w z 0 := by
  simpa [sixNodeTangentOrbitCubicVariation,
    sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using
    sixNode_cubicVariation_tangentTwoStep_eq_of_positive_fixedSheet
      (z := z) hlam hw hfixed

/-- Odd cubic phase jet of the canonical tangent orbit. -/
theorem sixNodeTangentOrbitCubicVariation_three_eq_onePhase
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitCubicVariation lam w z 3 =
      sixNodeTangentOrbitCubicVariation lam w z 1 := by
  have hw₁ := sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
    hlam hw hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_positive_fixedSheet
    hlam hw hfixed
  simpa [sixNodeTangentOrbitCubicVariation,
    sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit] using
    sixNode_cubicVariation_tangentTwoStep_eq_of_positive_fixedSheet
      (lam := lam) (w := threeStepWeightMap lam w)
      (z := (fderiv ℝ (threeStepWeightMap lam) w) z)
      hlam hw₁ hfixed₁

/-- Energy first jets at phases `0,1,2,3` are all equal along a
probability-tangent orbit. -/
theorem sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeTangentOrbitEnergyVariation lam w z 1 =
        sixNodeTangentOrbitEnergyVariation lam w z 0 ∧
      sixNodeTangentOrbitEnergyVariation lam w z 2 =
        sixNodeTangentOrbitEnergyVariation lam w z 0 ∧
      sixNodeTangentOrbitEnergyVariation lam w z 3 =
        sixNodeTangentOrbitEnergyVariation lam w z 0 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let w₁ := T w
  let w₂ := T w₁
  let z₁ := (fderiv ℝ T w) z
  let z₂ := (fderiv ℝ T w₁) z₁
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ : ∀ i, 0 < w₁ i := by
    simpa [w₁, T] using
      sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
        hlam hw hfixed
  have hH₁pos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hreturn : w₂ = w := by
    simpa [w₂, w₁, T, threeStepWeightReturn] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hw₂ : ∀ i, 0 < w₂ i := by simpa [hreturn] using hw
  have hsum₁ : ∑ i : Fin 6, w₁ i = 1 := by
    simpa [w₁, T] using threeStepWeightMap_sum hHpos.ne'
  have hsum₂ : ∑ i : Fin 6, w₂ i = 1 := by simpa [hreturn] using hsum
  have hzsum₁ : ∑ i : Fin 6, z₁ i = 0 := by
    simpa [z₁, T] using
      sixNode_threeStepWeightMap_fderiv_sum_zero (z := z) hlam hw
  have hzsum₂ : ∑ i : Fin 6, z₂ i = 0 := by
    simpa [z₂, T] using
      sixNode_threeStepWeightMap_fderiv_sum_zero
        (z := z₁) hlam hw₁
  have hfixed₁ := sixNode_reversed_fixedSheet_of_positive_fixedSheet
    hlam hw hfixed
  have hfixed₂ : sixNodeCanonicalCubic lam w₂ *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam w₂) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w₂) := by
    rw [hreturn]
    exact hfixed
  have h₀₁ := sixNode_energyVariation_tangentStep_eq_of_positive_fixedSheet
    (z := z) hlam hw hsum hzsum hfixed
  have h₁₂ := sixNode_energyVariation_tangentStep_eq_of_positive_fixedSheet
    (lam := lam) (w := w₁) (z := z₁)
    hlam hw₁ hsum₁ hzsum₁ hfixed₁
  have h₂₃ := sixNode_energyVariation_tangentStep_eq_of_positive_fixedSheet
    (lam := lam) (w := w₂) (z := z₂)
    hlam hw₂ hsum₂ hzsum₂ hfixed₂
  have hphase₀₁ : sixNodeTangentOrbitEnergyVariation lam w z 1 =
      sixNodeTangentOrbitEnergyVariation lam w z 0 := by
    simpa [sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      w₁, z₁, T] using h₀₁
  have hphase₁₂ : sixNodeTangentOrbitEnergyVariation lam w z 2 =
      sixNodeTangentOrbitEnergyVariation lam w z 1 := by
    simpa [sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      w₁, w₂, z₁, z₂, T] using h₁₂
  have hphase₂₃ : sixNodeTangentOrbitEnergyVariation lam w z 3 =
      sixNodeTangentOrbitEnergyVariation lam w z 2 := by
    simpa [sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      w₁, w₂, z₁, z₂, T] using h₂₃
  exact ⟨hphase₀₁, hphase₁₂.trans hphase₀₁,
    hphase₂₃.trans (hphase₁₂.trans hphase₀₁)⟩

/-! ## The actual first-order factor chain -/

/-- The differentiated exact factor identity, reduced with the fixed-sheet
base values. This is the actual-map version of one equation in the linearized factor identity. -/
theorem sixNode_fixedSheet_factor_directional_identity
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeMonicQuadraticDirectionalVariation
            (sixNodeExplicitRecoveredQuadratic lam) w z +
        sixNodeExplicitRecoveredQuadratic lam w *
          (sixNodeCubicDirectionalVariation
                (sixNodeCanonicalCubic lam) w z *
              sixNodeCanonicalCubic lam (threeStepWeightMap lam w) +
            sixNodeCanonicalCubic lam w *
              sixNodeCubicDirectionalVariation
                (fun v ↦ sixNodeCanonicalCubic lam
                  (threeStepWeightMap lam v)) w z) =
      sixNodeNodalPolynomial lam *
          sixNodeAffinePolynomialDirectionalVariation
            (sixNodeExplicitFactorNormal lam) w z +
        Polynomial.C
            ((fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
              (threeStepWeightMap lam v)) w) z) *
          sixNodeExplicitRecoveredQuadratic lam w +
        Polynomial.C (threeStepWeightEnergy lam w) *
          sixNodeMonicQuadraticDirectionalVariation
            (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
              (threeStepWeightMap lam v)) w z := by
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  obtain ⟨hHnext, hKnext, _hU₀⟩ :=
    sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed
  apply Polynomial.funext
  intro t
  have ht := sixNode_explicit_factor_directional_identity
    (z := z) hlam hw heval t
  have hfixedEval := congrArg (fun F : Polynomial ℝ ↦ F.eval t) hfixed
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    at ht hfixedEval ⊢
  rw [hHnext, hKnext] at ht
  linear_combination ht -
    (sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) w z).eval t * hfixedEval

/-- The odd cubic first variation also returns after two blocks, expressed
as the derivative of the composed odd-phase cubic at the even base. -/
theorem sixNode_composedCubicVariation_tangentTwoStep_eq_of_positive_fixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let z₂ :=
      (fderiv ℝ (threeStepWeightMap lam) (threeStepWeightMap lam w))
        ((fderiv ℝ (threeStepWeightMap lam) w) z)
    sixNodeCubicDirectionalVariation
        (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v))
        w z₂ =
      sixNodeCubicDirectionalVariation
        (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v))
        w z := by
  dsimp only
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let P : (Fin 6 → ℝ) → Polynomial ℝ := sixNodeCanonicalCubic lam
  let w₁ := T w
  let z₁ := (fderiv ℝ T w) z
  let z₂ := (fderiv ℝ T w₁) z₁
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hw₁ : ∀ i, 0 < w₁ i := by
    simpa [w₁, T] using
      sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
        hlam hw hfixed
  have hfixed₁ := sixNode_reversed_fixedSheet_of_positive_fixedSheet
    hlam hw hfixed
  have hreturn : T w₁ = w := by
    simpa [w₁, T, threeStepWeightReturn] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hT₀ : DifferentiableAt ℝ T w :=
    (contDiffAt_threeStepWeightMap lam hdet₀ hHpos.ne').differentiableAt
      (by simp)
  have hP₁ (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (P v).coeff (j : ℕ)) w₁ :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet₁ j).differentiableAt
      (by simp)
  have hchain₀ := sixNodeCubicDirectionalVariation_comp
    (G := T) (P := P) (w := w) (z := z) hT₀ hP₁
  have hchain₂ := sixNodeCubicDirectionalVariation_comp
    (G := T) (P := P) (w := w) (z := z₂) hT₀ hP₁
  have hodd :=
    sixNode_cubicVariation_tangentTwoStep_eq_of_positive_fixedSheet
      (lam := lam) (w := w₁) (z := z₁) hlam hw₁ hfixed₁
  have hodd' : sixNodeCubicDirectionalVariation P w₁
        ((fderiv ℝ T w) z₂) =
      sixNodeCubicDirectionalVariation P w₁ z₁ := by
    simpa [P, T, w₁, z₁, z₂, hreturn] using hodd
  calc
    _ = sixNodeCubicDirectionalVariation P w₁
        ((fderiv ℝ T w) z₂) := hchain₂
    _ = sixNodeCubicDirectionalVariation P w₁ z₁ := hodd'
    _ = _ := hchain₀.symm

/-- The odd-phase energy first variation returns after two blocks. -/
theorem sixNode_composedEnergyVariation_tangentTwoStep_eq_of_positive_fixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let z₂ :=
      (fderiv ℝ (threeStepWeightMap lam) (threeStepWeightMap lam w))
        ((fderiv ℝ (threeStepWeightMap lam) w) z)
    (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
        (threeStepWeightMap lam v)) w) z₂ =
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
        (threeStepWeightMap lam v)) w) z := by
  dsimp only
  let w₁ := threeStepWeightMap lam w
  let z₁ := (fderiv ℝ (threeStepWeightMap lam) w) z
  let z₂ := (fderiv ℝ (threeStepWeightMap lam) w₁) z₁
  have hw₁ : ∀ i, 0 < w₁ i := by
    simpa [w₁] using
      sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
        hlam hw hfixed
  have hzsum₁ : ∑ i : Fin 6, z₁ i = 0 := by
    simpa [z₁] using
      sixNode_threeStepWeightMap_fderiv_sum_zero (z := z) hlam hw
  have hzsum₂ : ∑ i : Fin 6, z₂ i = 0 := by
    simpa [z₂] using
      sixNode_threeStepWeightMap_fderiv_sum_zero
        (z := z₁) hlam hw₁
  have hreturn : threeStepWeightMap lam w₁ = w := by
    simpa [w₁, threeStepWeightReturn] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hphase := sixNodeTangentOrbitEnergyVariation_phases_eq_zeroPhase
    (z := z) hlam hw hsum hzsum hfixed
  have hHeven :
      (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z₂ =
        (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z := by
    simpa [sixNodeTangentOrbitEnergyVariation,
      sixNodeCanonicalWeightOrbit, sixNodeCanonicalWeightTangentOrbit,
      w₁, z₁, z₂, hreturn] using hphase.2.1
  have hstep₀ := sixNode_energyVariation_step_eq_of_positive_fixedSheet
    (z := z) hlam hw hsum hzsum hfixed
  have hstep₂ := sixNode_energyVariation_step_eq_of_positive_fixedSheet
    (z := z₂) hlam hw hsum hzsum₂ hfixed
  calc
    _ = (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z₂ :=
      hstep₂
    _ = (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z := hHeven
    _ = _ := hstep₀.symm

/-- The affine-normal polynomial first variation returns after two blocks.
This is the normal-component content of the linearized factor identity; no claim is made that the
quadratic coordinate returns, because it has the `K`-shear. -/
theorem sixNode_normalVariation_tangentTwoStep_eq_of_positive_fixedSheet
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let z₂ :=
      (fderiv ℝ (threeStepWeightMap lam) (threeStepWeightMap lam w))
        ((fderiv ℝ (threeStepWeightMap lam) w) z)
    sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w z₂ =
      sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w z := by
  dsimp only
  let z₂ :=
    (fderiv ℝ (threeStepWeightMap lam) (threeStepWeightMap lam w))
      ((fderiv ℝ (threeStepWeightMap lam) w) z)
  let D := sixNodeNodalPolynomial lam
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let H := threeStepWeightEnergy lam w
  let p : (Fin 6 → ℝ) → Polynomial ℝ := fun y ↦
    sixNodeCubicDirectionalVariation (sixNodeCanonicalCubic lam) w y
  let q : (Fin 6 → ℝ) → Polynomial ℝ := fun y ↦
    sixNodeCubicDirectionalVariation
      (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) w y
  let k : (Fin 6 → ℝ) → Polynomial ℝ := fun y ↦
    sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) w y
  let k₁ : (Fin 6 → ℝ) → Polynomial ℝ := fun y ↦
    sixNodeMonicQuadraticDirectionalVariation
      (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightMap lam v)) w y
  let u : (Fin 6 → ℝ) → Polynomial ℝ := fun y ↦
    sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w y
  let eta : (Fin 6 → ℝ) → ℝ := fun y ↦
    (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
      (threeStepWeightMap lam v)) w) y
  have hphase₀ : Polynomial.C H * k z + K *
        (p z * sixNodeCanonicalCubic lam (threeStepWeightMap lam w) +
          sixNodeCanonicalCubic lam w * q z) =
      D * u z + Polynomial.C (eta z) * K + Polynomial.C H * k₁ z := by
    simpa [D, K, H, p, q, k, k₁, u, eta] using
      sixNode_fixedSheet_factor_directional_identity
        (z := z) hlam hw hfixed
  have hphase₂ : Polynomial.C H * k z₂ + K *
        (p z₂ * sixNodeCanonicalCubic lam (threeStepWeightMap lam w) +
          sixNodeCanonicalCubic lam w * q z₂) =
      D * u z₂ + Polynomial.C (eta z₂) * K +
        Polynomial.C H * k₁ z₂ := by
    simpa [D, K, H, p, q, k, k₁, u, eta] using
      sixNode_fixedSheet_factor_directional_identity
        (z := z₂) hlam hw hfixed
  have hreturn :
      threeStepWeightMap lam (threeStepWeightMap lam w) = w := by
    simpa [threeStepWeightReturn] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hp : p z₂ = p z := by
    have ht :=
      sixNode_cubicVariation_tangentTwoStep_eq_of_positive_fixedSheet
        (z := z) hlam hw hfixed
    rw [hreturn] at ht
    simpa [p, z₂] using ht
  have hq : q z₂ = q z := by
    simpa [q, z₂] using
      sixNode_composedCubicVariation_tangentTwoStep_eq_of_positive_fixedSheet
        (z := z) hlam hw hfixed
  have heta : eta z₂ = eta z := by
    simpa [eta, z₂] using
      sixNode_composedEnergyVariation_tangentTwoStep_eq_of_positive_fixedSheet
        (z := z) hlam hw hsum hzsum hfixed
  rw [hp, hq, heta] at hphase₂
  have hDU : D * (u z₂ - u z) =
      Polynomial.C H * ((k z₂ - k₁ z₂) - (k z - k₁ z)) := by
    linear_combination hphase₀ - hphase₂
  have hk (y : Fin 6 → ℝ) : (k y).natDegree ≤ 1 := by
    exact sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _
  have hk₁ (y : Fin 6 → ℝ) : (k₁ y).natDegree ≤ 1 := by
    exact sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _
  have hu (y : Fin 6 → ℝ) : (u y).natDegree ≤ 1 := by
    exact sixNodeAffinePolynomialDirectionalVariation_natDegree_le_one _ _ _
  have huDiff : (u z₂ - u z).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hu z₂) (hu z))
  have hkDiff (y : Fin 6 → ℝ) :
      (k y - k₁ y).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hk y) (hk₁ y))
  have hright :
      (Polynomial.C H *
        ((k z₂ - k₁ z₂) - (k z - k₁ z))).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le H _).trans
      ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (hkDiff z₂) (hkDiff z)))
  have hD := sixNodeNodalPolynomial_isMonicOfDegree lam
  have hDne : D ≠ 0 := by simpa [D] using hD.monic.ne_zero
  have hzero : u z₂ - u z = 0 := by
    by_contra hne
    have hdegree : (D * (u z₂ - u z)).natDegree =
        D.natDegree + (u z₂ - u z).natDegree :=
      Polynomial.natDegree_mul hDne hne
    have hge : 6 ≤ (D * (u z₂ - u z)).natDegree := by
      rw [hdegree]
      have hDdegree : D.natDegree = 6 := by simpa [D] using hD.natDegree_eq
      rw [hDdegree]
      omega
    rw [hDU] at hge
    omega
  exact sub_eq_zero.mp hzero

/-- Weight-space coefficient form of the normal first-return statement. -/
theorem sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hzsum : ∑ i : Fin 6, z i = 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    (fderiv ℝ (fun v ↦
      sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam v) -
        sixNodeExplicitFactorNormalCoefficients lam v) w) z = 0 := by
  let T : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightMap lam
  let R : (Fin 6 → ℝ) → (Fin 6 → ℝ) := threeStepWeightReturn lam
  let UC : (Fin 6 → ℝ) → (Fin 2 → ℝ) :=
    sixNodeExplicitFactorNormalCoefficients lam
  let z₂ := (fderiv ℝ T (T w)) ((fderiv ℝ T w) z)
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  have hw₁ : ∀ i, 0 < T w i := by
    simpa [T] using
      sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
        hlam hw hfixed
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hH₁pos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hT₀ : DifferentiableAt ℝ T w :=
    (contDiffAt_threeStepWeightMap lam hdet₀ hHpos.ne').differentiableAt
      (by simp)
  have hT₁ : DifferentiableAt ℝ T (T w) :=
    (contDiffAt_threeStepWeightMap lam hdet₁ hH₁pos.ne').differentiableAt
      (by simp)
  have hRdiff : DifferentiableAt ℝ R w := by
    exact (contDiffAt_threeStepWeightReturn lam hdet₀ hHpos.ne'
      hdet₁ hH₁pos.ne').differentiableAt (by simp)
  have hreturn : R w = w := by
    simpa [R] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hRderiv : (fderiv ℝ R w) z = z₂ := by
    have hc := congrArg (fun L ↦ L z) (fderiv_comp w hT₁ hT₀)
    change (fderiv ℝ (T ∘ T) w) z = z₂
    simpa [z₂] using hc
  have hUCdiff : DifferentiableAt ℝ UC w := by
    rw [differentiableAt_pi]
    intro j
    exact
      (contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
        hlam hw heval j).differentiableAt (by simp)
  have hUCreturnDiff : DifferentiableAt ℝ (UC ∘ R) w := by
    have houter : DifferentiableAt ℝ UC (R w) := by
      rw [hreturn]
      exact hUCdiff
    exact houter.comp w hRdiff
  have hnormal :=
    sixNode_normalVariation_tangentTwoStep_eq_of_positive_fixedSheet
      (z := z) hlam hw hsum hzsum hfixed
  have hnormalCoeff (j : Fin 2) :
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z₂ =
      (fderiv ℝ (fun v ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w) z := by
    fin_cases j
    · have hc := congrArg (fun F : Polynomial ℝ ↦ F.coeff 0) hnormal
      simpa [z₂, T, sixNodeAffinePolynomialDirectionalVariation] using hc
    · have hc := congrArg (fun F : Polynomial ℝ ↦ F.coeff 1) hnormal
      simpa [z₂, T, sixNodeAffinePolynomialDirectionalVariation] using hc
  have hscalar (j : Fin 2) :
      (fderiv ℝ (fun v ↦ (UC (R v)) j) w) z =
        (fderiv ℝ (fun v ↦ (UC v) j) w) z := by
    have houter : DifferentiableAt ℝ (fun v ↦ (UC v) j) (R w) := by
      rw [hreturn]
      change DifferentiableAt ℝ ((fun x : Fin 2 → ℝ ↦ x j) ∘ UC) w
      exact (differentiableAt_apply j _).comp w hUCdiff
    calc
      _ = (fderiv ℝ (fun v ↦ (UC v) j) (R w))
          ((fderiv ℝ R w) z) := by
        change (fderiv ℝ ((fun v ↦ (UC v) j) ∘ R) w) z = _
        exact fderiv_comp_apply_sixNode hRdiff houter
      _ = (fderiv ℝ (fun v ↦ (UC v) j) w) z₂ := by
        rw [hreturn, hRderiv]
      _ = _ := by
        simpa [UC, sixNodeExplicitFactorNormalCoefficients] using
          hnormalCoeff j
  have hvector : (fderiv ℝ (UC ∘ R) w) z =
      (fderiv ℝ UC w) z := by
    funext j
    have hleft := congrArg (fun L ↦ L z) (fderiv_apply hUCreturnDiff j)
    have hright := congrArg (fun L ↦ L z) (fderiv_apply hUCdiff j)
    exact hleft.symm.trans ((hscalar j).trans hright)
  change (fderiv ℝ (fun v ↦ (UC ∘ R) v - UC v) w) z = 0
  rw [fderiv_fun_sub hUCreturnDiff hUCdiff]
  simp only [ContinuousLinearMap.sub_apply]
  exact sub_eq_zero.mpr hvector

/-- The actual local factor-coordinate return has no linear affine-normal
increment.  This is the exact first-jet bridge consumed by the curvature
and Taylor-barrier modules. -/
theorem sixNodeActualFactorNormalIncrement_fderiv_eq_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    fderiv ℝ
      (sixNodeActualFactorNormalIncrement
        hlam hw hsum hfixed hcoprime)
      (sixNodeExplicitFactorCoordinates lam w) = 0 := by
  let a := sixNodeExplicitFactorCoordinates lam w
  let Inv := sixNodeActualFactorCoordinateLocalInverse
    hlam hw hsum hfixed hcoprime
  let W := sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime
  let R := threeStepWeightReturn lam
  let UC := sixNodeExplicitFactorNormalCoefficients lam
  let Gweight : (Fin 6 → ℝ) → (Fin 2 → ℝ) := fun v ↦
    UC (R v) - UC v
  let Gcoord : SixNodeFactorCoordinateSpace → (Fin 2 → ℝ) :=
    Gweight ∘ W
  have hWbase : W a = w := by
    simpa [W, a] using
      sixNodeActualCoordinateWeight_base hlam hw hsum hfixed hcoprime
  have hInvbase : Inv a = 0 := by
    simpa [Inv, a] using
      sixNodeActualFactorCoordinateLocalInverse_base
        hlam hw hsum hfixed hcoprime
  have hInvdiff : DifferentiableAt ℝ Inv a :=
    (contDiffAt_sixNodeActualFactorCoordinateLocalInverse
      hlam hw hsum hfixed hcoprime).differentiableAt (by simp [Inv, a])
  have hWdiff : DifferentiableAt ℝ W a :=
    (contDiffAt_sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime).differentiableAt (by simp [W, a])
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet hlam hw hfixed
  have hw₁ : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet hlam hw hfixed
  have hdet₀ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdet₁ := sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁
  have hH₁pos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hRdiff : DifferentiableAt ℝ R w :=
    (contDiffAt_threeStepWeightReturn lam hdet₀ hHpos.ne'
      hdet₁ hH₁pos.ne').differentiableAt (by simp [R])
  have hRbase : R w = w := by
    simpa [R] using
      sixNode_threeStepWeightReturn_eq_of_positive_fixedSheet hlam hw hfixed
  have hUCdiff : DifferentiableAt ℝ UC w := by
    rw [differentiableAt_pi]
    intro j
    exact
      (contDiffAt_sixNodeExplicitFactorNormal_coeff_of_positive_regular
        hlam hw heval j).differentiableAt (by simp [UC])
  have hUCreturnDiff : DifferentiableAt ℝ (UC ∘ R) w := by
    have houter : DifferentiableAt ℝ UC (R w) := by
      rw [hRbase]
      exact hUCdiff
    exact houter.comp w hRdiff
  have hGweightDiff : DifferentiableAt ℝ Gweight w := by
    exact hUCreturnDiff.sub hUCdiff
  have hGcoordDiff : DifferentiableAt ℝ Gcoord a := by
    have houter : DifferentiableAt ℝ Gweight (W a) := by
      rw [hWbase]
      exact hGweightDiff
    exact houter.comp a hWdiff
  have hlocal :
      sixNodeActualFactorNormalIncrement
          hlam hw hsum hfixed hcoprime =ᶠ[𝓝 a] Gcoord := by
    filter_upwards
      [eventually_sixNodeActualFactorNormalIncrement_eq_actual
        hlam hw hsum hfixed hcoprime] with x hx
    simpa [a, Gcoord, Gweight, W, R, UC, Function.comp_def] using hx
  rw [hlocal.fderiv_eq]
  apply ContinuousLinearMap.ext
  intro dx
  let z := (fderiv ℝ W a) dx
  have htangentAt : DifferentiableAt ℝ (sixNodeTangentWeight w) (Inv a) := by
    rw [hInvbase]
    exact (hasFDerivAt_sixNodeTangentWeight w).differentiableAt
  have hWderiv : fderiv ℝ W a =
      (LinearMap.ker sixNodeWeightSumLinear).subtypeL.comp
        (fderiv ℝ Inv a) := by
    have hc := fderiv_comp a htangentAt hInvdiff
    rw [hInvbase, (hasFDerivAt_sixNodeTangentWeight w).fderiv] at hc
    have hWfun : W = (sixNodeTangentWeight w) ∘ Inv := by
      funext x
      rfl
    rw [hWfun]
    exact hc
  have hzsum : ∑ i : Fin 6, z i = 0 := by
    let dz : SixNodeProbabilityTangent := (fderiv ℝ Inv a) dx
    have hz : z = (LinearMap.ker sixNodeWeightSumLinear).subtypeL dz := by
      dsimp [z, dz]
      rw [hWderiv]
      rfl
    rw [hz]
    exact dz.2
  have hGouter : DifferentiableAt ℝ Gweight (W a) := by
    rw [hWbase]
    exact hGweightDiff
  have hchain := congrArg (fun L ↦ L dx)
    (fderiv_comp a hGouter hWdiff)
  change (fderiv ℝ Gcoord a) dx = 0
  rw [hchain]
  rw [hWbase]
  simpa [Gweight, R, UC, z] using
    sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero
      (z := z) hlam hw hsum hzsum hfixed

end

end ProofProject

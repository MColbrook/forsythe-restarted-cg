module

public import ProofProject.SixNodeEndpointDifferenceCoercivity
public import Mathlib.Topology.Order.Compact

@[expose] public section


/-!
# Uniform coercivity of the endpoint-difference matrix

For fixed strictly ordered spectral nodes, the endpoint-normalized
two-by-two matrix is invertible at every point of the closed root rectangle.
Its determinant/Frobenius coercivity coefficient is continuous and strictly
positive there, hence has a positive uniform lower bound.
-/

namespace ProofProject

noncomputable section

open Set

/-- The full closed parameter rectangle for the two labelled roots. -/
def sixNodeClosedRootParameterRectangle (lam : Fin 6 → ℝ) :
    Set (ℝ × ℝ) :=
  Icc (lam 1) (lam 2) ×ˢ Icc (lam 3) (lam 4)

theorem isCompact_sixNodeClosedRootParameterRectangle
    (lam : Fin 6 → ℝ) :
    IsCompact (sixNodeClosedRootParameterRectangle lam) := by
  exact isCompact_Icc.prod isCompact_Icc

theorem sixNodeClosedRootParameterRectangle_nonempty
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    (sixNodeClosedRootParameterRectangle lam).Nonempty := by
  refine ⟨(lam 1, lam 3), ?_⟩
  exact ⟨⟨le_rfl, hord.2.1.le⟩, ⟨le_rfl, hord.2.2.2.1.le⟩⟩

/-! ## Continuity of the four matrix entries -/

theorem continuous_sixNodeLowerRootGapWeight
    (lam : Fin 6 → ℝ) :
    Continuous (sixNodeLowerRootGapWeight lam) := by
  unfold sixNodeLowerRootGapWeight
  fun_prop

theorem continuous_sixNodeUpperRootGapWeight
    (lam : Fin 6 → ℝ) :
    Continuous (sixNodeUpperRootGapWeight lam) := by
  unfold sixNodeUpperRootGapWeight
  fun_prop

theorem continuous_sixNodeLowerNodalGapQuotient
    (lam : Fin 6 → ℝ) :
    Continuous (sixNodeLowerNodalGapQuotient lam) := by
  unfold sixNodeLowerNodalGapQuotient
  fun_prop

theorem continuous_sixNodeUpperNodalGapQuotient
    (lam : Fin 6 → ℝ) :
    Continuous (sixNodeUpperNodalGapQuotient lam) := by
  unfold sixNodeUpperNodalGapQuotient
  fun_prop

theorem continuousOn_sixNodeEndpointLowerCoupling
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sixNodeEndpointLowerCoupling lam p.1 p.2)
      (sixNodeClosedRootParameterRectangle lam) := by
  intro p hp
  have hsigma : p.2 ∈ Icc (lam 3) (lam 4) := hp.2
  have hden : (p.2 - lam 1) * (p.2 - lam 2) ≠ 0 := by
    apply mul_ne_zero
    · exact (sub_pos.mpr
        ((hord.2.1.trans hord.2.2.1).trans_le hsigma.1)).ne'
    · exact (sub_pos.mpr (hord.2.2.1.trans_le hsigma.1)).ne'
  have hgap : Continuous (fun q : ℝ × ℝ ↦
      sixNodeUpperRootGapWeight lam q.2) :=
    (continuous_sixNodeUpperRootGapWeight lam).comp continuous_snd
  have hquot : Continuous (fun q : ℝ × ℝ ↦
      sixNodeUpperNodalGapQuotient lam q.2) :=
    (continuous_sixNodeUpperNodalGapQuotient lam).comp continuous_snd
  have hdenContinuous : Continuous (fun q : ℝ × ℝ ↦
      (q.2 - lam 1) * (q.2 - lam 2)) := by
    fun_prop
  change ContinuousWithinAt
    (fun q : ℝ × ℝ ↦
      sixNodeUpperRootGapWeight lam q.2 *
        sixNodeUpperNodalGapQuotient lam q.2 /
          ((q.2 - lam 1) * (q.2 - lam 2)))
    (sixNodeClosedRootParameterRectangle lam) p
  exact ((hgap.mul hquot).continuousAt.div
    hdenContinuous.continuousAt hden).continuousWithinAt

theorem continuousOn_sixNodeEndpointUpperCoupling
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sixNodeEndpointUpperCoupling lam p.1 p.2)
      (sixNodeClosedRootParameterRectangle lam) := by
  intro p hp
  have hrho : p.1 ∈ Icc (lam 1) (lam 2) := hp.1
  have hden : (lam 3 - p.1) * (lam 4 - p.1) ≠ 0 := by
    apply mul_ne_zero
    · exact (sub_pos.mpr (hrho.2.trans_lt hord.2.2.1)).ne'
    · exact (sub_pos.mpr
        (hrho.2.trans_lt (hord.2.2.1.trans hord.2.2.2.1))).ne'
  have hgap : Continuous (fun q : ℝ × ℝ ↦
      sixNodeLowerRootGapWeight lam q.1) :=
    (continuous_sixNodeLowerRootGapWeight lam).comp continuous_fst
  have hquot : Continuous (fun q : ℝ × ℝ ↦
      sixNodeLowerNodalGapQuotient lam q.1) :=
    (continuous_sixNodeLowerNodalGapQuotient lam).comp continuous_fst
  have hdenContinuous : Continuous (fun q : ℝ × ℝ ↦
      (lam 3 - q.1) * (lam 4 - q.1)) := by
    fun_prop
  change ContinuousWithinAt
    (fun q : ℝ × ℝ ↦
      sixNodeLowerRootGapWeight lam q.1 *
        sixNodeLowerNodalGapQuotient lam q.1 /
          ((lam 3 - q.1) * (lam 4 - q.1)))
    (sixNodeClosedRootParameterRectangle lam) p
  exact ((hgap.mul hquot).continuousAt.div
    hdenContinuous.continuousAt hden).continuousWithinAt

/-! ## Determinant, Frobenius square, and coercivity coefficient -/

def sixNodeEndpointDifferenceDet
    (lam : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  sixNodeLowerNodalGapQuotient lam rho *
      sixNodeUpperNodalGapQuotient lam sigma -
    sixNodeEndpointLowerCoupling lam rho sigma *
      sixNodeEndpointUpperCoupling lam rho sigma

def sixNodeEndpointDifferenceCoercivityCoefficient
    (lam : Fin 6 → ℝ) (rho sigma : ℝ) : ℝ :=
  sixNodeEndpointDifferenceDet lam rho sigma ^ 2 /
    sixNodeEndpointDifferenceFrobeniusSq lam rho sigma

theorem continuousOn_sixNodeEndpointDifferenceDet
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sixNodeEndpointDifferenceDet lam p.1 p.2)
      (sixNodeClosedRootParameterRectangle lam) := by
  have hLower : Continuous
      (fun p : ℝ × ℝ ↦ sixNodeLowerNodalGapQuotient lam p.1) :=
    (continuous_sixNodeLowerNodalGapQuotient lam).comp continuous_fst
  have hUpper : Continuous
      (fun p : ℝ × ℝ ↦ sixNodeUpperNodalGapQuotient lam p.2) :=
    (continuous_sixNodeUpperNodalGapQuotient lam).comp continuous_snd
  have hLowerCoupling := continuousOn_sixNodeEndpointLowerCoupling hord
  have hUpperCoupling := continuousOn_sixNodeEndpointUpperCoupling hord
  change ContinuousOn
    (((fun p : ℝ × ℝ ↦ sixNodeLowerNodalGapQuotient lam p.1) *
        (fun p : ℝ × ℝ ↦ sixNodeUpperNodalGapQuotient lam p.2)) -
      ((fun p : ℝ × ℝ ↦
          sixNodeEndpointLowerCoupling lam p.1 p.2) *
        (fun p : ℝ × ℝ ↦
          sixNodeEndpointUpperCoupling lam p.1 p.2)))
    (sixNodeClosedRootParameterRectangle lam)
  exact (hLower.continuousOn.mul hUpper.continuousOn).sub
    (hLowerCoupling.mul hUpperCoupling)

theorem continuousOn_sixNodeEndpointDifferenceFrobeniusSq
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sixNodeEndpointDifferenceFrobeniusSq lam p.1 p.2)
      (sixNodeClosedRootParameterRectangle lam) := by
  have hLower : ContinuousOn
      (fun p : ℝ × ℝ ↦ sixNodeLowerNodalGapQuotient lam p.1)
      (sixNodeClosedRootParameterRectangle lam) :=
    ((continuous_sixNodeLowerNodalGapQuotient lam).comp
      continuous_fst).continuousOn
  have hUpper : ContinuousOn
      (fun p : ℝ × ℝ ↦ sixNodeUpperNodalGapQuotient lam p.2)
      (sixNodeClosedRootParameterRectangle lam) :=
    ((continuous_sixNodeUpperNodalGapQuotient lam).comp
      continuous_snd).continuousOn
  have hLowerCoupling := continuousOn_sixNodeEndpointLowerCoupling hord
  have hUpperCoupling := continuousOn_sixNodeEndpointUpperCoupling hord
  change ContinuousOn
    (((((fun p : ℝ × ℝ ↦ sixNodeLowerNodalGapQuotient lam p.1) ^ 2 +
        (fun p : ℝ × ℝ ↦
          sixNodeEndpointLowerCoupling lam p.1 p.2) ^ 2) +
        (fun p : ℝ × ℝ ↦
          sixNodeEndpointUpperCoupling lam p.1 p.2) ^ 2) +
        (fun p : ℝ × ℝ ↦
          sixNodeUpperNodalGapQuotient lam p.2) ^ 2))
    (sixNodeClosedRootParameterRectangle lam)
  exact (((hLower.pow 2).add (hLowerCoupling.pow 2)).add
    (hUpperCoupling.pow 2)).add (hUpper.pow 2)

theorem sixNodeEndpointDifferenceFrobeniusSq_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < sixNodeEndpointDifferenceFrobeniusSq lam rho sigma := by
  unfold sixNodeEndpointDifferenceFrobeniusSq twoByTwoFrobeniusSq
  have hLower := sixNodeLowerNodalGapQuotient_pos hord hrho
  have hUpper := sixNodeUpperNodalGapQuotient_pos hord hsigma
  positivity

theorem continuousOn_sixNodeEndpointDifferenceCoercivityCoefficient
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        sixNodeEndpointDifferenceCoercivityCoefficient lam p.1 p.2)
      (sixNodeClosedRootParameterRectangle lam) := by
  apply (continuousOn_sixNodeEndpointDifferenceDet hord).pow 2 |>.div
    (continuousOn_sixNodeEndpointDifferenceFrobeniusSq hord)
  intro p hp
  exact (sixNodeEndpointDifferenceFrobeniusSq_pos
    hord hp.1 hp.2).ne'

theorem sixNodeEndpointDifferenceCoercivityCoefficient_pos
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {rho sigma : ℝ}
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4)) :
    0 < sixNodeEndpointDifferenceCoercivityCoefficient lam rho sigma := by
  unfold sixNodeEndpointDifferenceCoercivityCoefficient
    sixNodeEndpointDifferenceDet
  exact div_pos
    (sq_pos_of_pos (sixNodeEndpointDifferenceMatrix_det_pos
      hord hrho hsigma))
    (sixNodeEndpointDifferenceFrobeniusSq_pos hord hrho hsigma)

/-! ## Uniform coercivity on the full closed rectangle -/

/-- For fixed strictly ordered nodes, one positive constant works for every
point of the full closed root rectangle and every root-normal vector. -/
theorem exists_sixNodeEndpointDifference_uniform_coercivity
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {rho sigma : ℝ},
        rho ∈ Icc (lam 1) (lam 2) →
        sigma ∈ Icc (lam 3) (lam 4) →
        ∀ zRho zSigma : ℝ,
          c * (zRho ^ 2 + zSigma ^ 2) ≤
            sixNodeEndpointDifferenceImageSq
              lam rho sigma zRho zSigma := by
  let rectangle := sixNodeClosedRootParameterRectangle lam
  let coefficient : ℝ × ℝ → ℝ := fun p ↦
    sixNodeEndpointDifferenceCoercivityCoefficient lam p.1 p.2
  have hcompact : IsCompact rectangle :=
    isCompact_sixNodeClosedRootParameterRectangle lam
  have hcontinuous : ContinuousOn coefficient rectangle := by
    simpa [rectangle, coefficient] using
      continuousOn_sixNodeEndpointDifferenceCoercivityCoefficient hord
  have hpositive : ∀ p ∈ rectangle, 0 < coefficient p := by
    intro p hp
    exact sixNodeEndpointDifferenceCoercivityCoefficient_pos
      hord hp.1 hp.2
  obtain ⟨c, hc, hcLower⟩ :=
    hcompact.exists_forall_le' hcontinuous hpositive
  refine ⟨c, hc, ?_⟩
  intro rho sigma hrho hsigma zRho zSigma
  have hcoefficient : c ≤
      sixNodeEndpointDifferenceCoercivityCoefficient lam rho sigma := by
    exact hcLower (rho, sigma) ⟨hrho, hsigma⟩
  have hnorm : 0 ≤ zRho ^ 2 + zSigma ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlower := mul_le_mul_of_nonneg_right hcoefficient hnorm
  exact hlower.trans (sixNodeEndpointDifferenceMatrix_coercive
    hord hrho hsigma)

end

end ProofProject

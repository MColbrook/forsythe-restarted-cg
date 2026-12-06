module

public import ProofProject.FiveNodeCompletionFaceProductRemainder

@[expose] public section


/-!
# Scalar error absorption for the five-node moving-root cancellation

The exact identities cancel the face divided difference with
the modelled root shear. The actual first variation and actual root
increment differ from those two exact quantities by `O(X^2)`. These two
elementary lemmas collect the resulting errors while retaining only a lower
bound for the pivot--missing-root gap.
-/

namespace ProofProject

noncomputable section

/-- Distinct-root scalar error bound, with one inverse gap. -/
theorem abs_fiveNodeDistinctCancellation_error_le
    {beta H g dD dDFace dDExact rootIncrement rootModel rhs X
      K₁ K₂ K₃ gamma : ℝ}
    (hX : 0 ≤ X) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₃ : 0 ≤ K₃) (hgamma : 0 < gamma)
    (hgap : gamma ≤ |g|)
    (hactualFace : |dD - dDFace| ≤ K₁ * X ^ 2)
    (hfaceExact : |dDFace - dDExact| ≤ K₂ * X ^ 2)
    (hroot : |rootIncrement - rootModel| ≤ K₃ * X ^ 2)
    (hexact :
      -2 * beta / H * dDExact - beta * rootModel / g = rhs) :
    |(-2 * beta / H * dD - beta * rootIncrement / g) - rhs| ≤
      (|-2 * beta / H| * (K₁ + K₂) +
          (|beta| / gamma) * K₃) * X ^ 2 := by
  have hfirst : |dD - dDExact| ≤ (K₁ + K₂) * X ^ 2 := by
    calc
      |dD - dDExact| = |(dD - dDFace) + (dDFace - dDExact)| := by ring
      _ ≤ |dD - dDFace| + |dDFace - dDExact| := abs_add_le _ _
      _ ≤ K₁ * X ^ 2 + K₂ * X ^ 2 :=
        add_le_add hactualFace hfaceExact
      _ = (K₁ + K₂) * X ^ 2 := by ring
  have hgapPos : 0 < |g| := hgamma.trans_le hgap
  have hgapCoeff : |beta / g| ≤ |beta| / gamma := by
    rw [abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg beta) hgamma hgap
  rw [← hexact]
  have hrearrange :
      (-2 * beta / H * dD - beta * rootIncrement / g) -
          (-2 * beta / H * dDExact - beta * rootModel / g) =
        (-2 * beta / H) * (dD - dDExact) -
          (beta / g) * (rootIncrement - rootModel) := by
    ring
  rw [hrearrange]
  calc
    |(-2 * beta / H) * (dD - dDExact) -
          (beta / g) * (rootIncrement - rootModel)| ≤
        |(-2 * beta / H) * (dD - dDExact)| +
          |(beta / g) * (rootIncrement - rootModel)| := abs_sub _ _
    _ = |-2 * beta / H| * |dD - dDExact| +
          |beta / g| * |rootIncrement - rootModel| := by
      rw [abs_mul, abs_mul]
    _ ≤ |-2 * beta / H| * ((K₁ + K₂) * X ^ 2) +
          (|beta| / gamma) * (K₃ * X ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hfirst (abs_nonneg _))
        (by
          calc
            |beta / g| * |rootIncrement - rootModel| ≤
                (|beta| / gamma) * |rootIncrement - rootModel| :=
              mul_le_mul_of_nonneg_right hgapCoeff (abs_nonneg _)
            _ ≤ (|beta| / gamma) * (K₃ * X ^ 2) :=
              mul_le_mul_of_nonneg_left hroot
                (div_nonneg (abs_nonneg beta) hgamma.le))
    _ = (|-2 * beta / H| * (K₁ + K₂) +
          (|beta| / gamma) * K₃) * X ^ 2 := by ring

/-- Confluent scalar error bound, with the squared inverse gap. -/
theorem abs_fiveNodeConfluentCancellation_error_le
    {kappa H g dD dDFace dDExact rootIncrement rootModel rhs X
      K₁ K₂ K₃ gamma : ℝ}
    (hX : 0 ≤ X) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₃ : 0 ≤ K₃) (hgamma : 0 < gamma)
    (hgap : gamma ≤ |g|)
    (hactualFace : |dD - dDFace| ≤ K₁ * X ^ 2)
    (hfaceExact : |dDFace - dDExact| ≤ K₂ * X ^ 2)
    (hroot : |rootIncrement - rootModel| ≤ K₃ * X ^ 2)
    (hexact :
      -2 * kappa / H * dDExact + kappa * rootModel / g ^ 2 = rhs) :
    |(-2 * kappa / H * dD + kappa * rootIncrement / g ^ 2) - rhs| ≤
      (|-2 * kappa / H| * (K₁ + K₂) +
          (|kappa| / gamma ^ 2) * K₃) * X ^ 2 := by
  have hfirst : |dD - dDExact| ≤ (K₁ + K₂) * X ^ 2 := by
    calc
      |dD - dDExact| = |(dD - dDFace) + (dDFace - dDExact)| := by ring
      _ ≤ |dD - dDFace| + |dDFace - dDExact| := abs_add_le _ _
      _ ≤ K₁ * X ^ 2 + K₂ * X ^ 2 :=
        add_le_add hactualFace hfaceExact
      _ = (K₁ + K₂) * X ^ 2 := by ring
  have hgammaSq : 0 < gamma ^ 2 := sq_pos_of_pos hgamma
  have hgapSq : gamma ^ 2 ≤ |g| ^ 2 := by gcongr
  have hgapCoeff : |kappa / g ^ 2| ≤ |kappa| / gamma ^ 2 := by
    rw [abs_div, abs_pow]
    exact div_le_div_of_nonneg_left (abs_nonneg kappa) hgammaSq hgapSq
  rw [← hexact]
  have hrearrange :
      (-2 * kappa / H * dD + kappa * rootIncrement / g ^ 2) -
          (-2 * kappa / H * dDExact + kappa * rootModel / g ^ 2) =
        (-2 * kappa / H) * (dD - dDExact) +
          (kappa / g ^ 2) * (rootIncrement - rootModel) := by
    ring
  rw [hrearrange]
  calc
    |(-2 * kappa / H) * (dD - dDExact) +
          (kappa / g ^ 2) * (rootIncrement - rootModel)| ≤
        |(-2 * kappa / H) * (dD - dDExact)| +
          |(kappa / g ^ 2) * (rootIncrement - rootModel)| := abs_add_le _ _
    _ = |-2 * kappa / H| * |dD - dDExact| +
          |kappa / g ^ 2| * |rootIncrement - rootModel| := by
      rw [abs_mul, abs_mul]
    _ ≤ |-2 * kappa / H| * ((K₁ + K₂) * X ^ 2) +
          (|kappa| / gamma ^ 2) * (K₃ * X ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hfirst (abs_nonneg _))
        (by
          calc
            |kappa / g ^ 2| * |rootIncrement - rootModel| ≤
                (|kappa| / gamma ^ 2) * |rootIncrement - rootModel| :=
              mul_le_mul_of_nonneg_right hgapCoeff (abs_nonneg _)
            _ ≤ (|kappa| / gamma ^ 2) * (K₃ * X ^ 2) :=
              mul_le_mul_of_nonneg_left hroot
                (div_nonneg (abs_nonneg kappa) hgammaSq.le))
    _ = (|-2 * kappa / H| * (K₁ + K₂) +
          (|kappa| / gamma ^ 2) * K₃) * X ^ 2 := by ring

end

end ProofProject

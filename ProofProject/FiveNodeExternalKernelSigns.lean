module

public import ProofProject.FiveNodeNeutralGeometry

@[expose] public section


/-!
# The exact external-kernel endpoint signs on a five-node fixed sheet

This file formalizes the manifestly signed end of the calculation in the root response. After affinely sending the two second-kind roots to `0,1`, a
positive phase cubic and its preceding monic quadratic have the forms

`P = (t-a) t (t-1) - b (t-c)` and
`R = (t-1+c) (t-a) - b`,

with `b > 0` and `0 < c < 1`. The coefficient extraction in the
Christoffel--Darboux response gives the affine response below. The two
endpoint evaluations reduce to the root response, whose signs do not use a
factor resultant and therefore also cover confluent completion factors.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The normalized common second-kind quadratic `t(t-1)`. -/
def fiveNodeNormalizedSecondKind : ℝ[X] := X * (X - C 1)

/-- The phase cubic with second-kind roots normalized to zero and one. -/
def fiveNodeNormalizedPhaseCubic (a b c : ℝ) : ℝ[X] :=
  (X - C a) * fiveNodeNormalizedSecondKind - C b * (X - C c)

/-- The preceding monic quadratic. -/
def fiveNodeNormalizedPrecedingQuadratic (a b c : ℝ) : ℝ[X] :=
  (X - C (1 - c)) * (X - C a) - C b

/-- The squared norm in the normalized positive Jacobi chart. -/
def fiveNodeNormalizedPrecedingNorm (b c : ℝ) : ℝ :=
  b * c * (1 - c)

@[simp]
theorem fiveNodeNormalizedPhaseCubic_eval
    (a b c t : ℝ) :
    (fiveNodeNormalizedPhaseCubic a b c).eval t =
      (t - a) * t * (t - 1) - b * (t - c) := by
  simp only [fiveNodeNormalizedPhaseCubic, fiveNodeNormalizedSecondKind,
    eval_sub, eval_mul, eval_X, eval_C]
  ring

@[simp]
theorem fiveNodeNormalizedPrecedingQuadratic_eval
    (a b c t : ℝ) :
    (fiveNodeNormalizedPrecedingQuadratic a b c).eval t =
      (t - 1 + c) * (t - a) - b := by
  simp only [fiveNodeNormalizedPrecedingQuadratic, eval_sub, eval_mul,
    eval_X, eval_C]
  ring

/-- The leading coefficient of
`P k_Q(·,h) - Q k_P(·,h)` after the two CD denominators are included. -/
def fiveNodeNormalizedExternalResponseSlope
    (a b c A B f h : ℝ) : ℝ :=
  (fiveNodeNormalizedPrecedingQuadratic A B f).eval h /
      fiveNodeNormalizedPrecedingNorm B f -
    (fiveNodeNormalizedPrecedingQuadratic a b c).eval h /
      fiveNodeNormalizedPrecedingNorm b c

/-- The affine polynomial obtained by the exact top-two-coefficient division
in the root response. Multiplication by `4 P(h)` is the Uvarov return factor from the five-node estimates. -/
def fiveNodeNormalizedExternalResponse
    (a b c A B f h : ℝ) : ℝ[X] :=
  let P := fiveNodeNormalizedPhaseCubic a b c
  let Q := fiveNodeNormalizedPhaseCubic A B f
  let HP := fiveNodeNormalizedPrecedingNorm b c
  let HQ := fiveNodeNormalizedPrecedingNorm B f
  let s₅ := fiveNodeNormalizedExternalResponseSlope a b c A B f h
  C (4 * P.eval h) *
    (C s₅ * X + C ((h - 1) * s₅ + P.eval h / HP - Q.eval h / HQ))

/-- The lower-root response before using neutrality. -/
theorem fiveNodeNormalizedExternalResponse_eval_zero
    {a b c A B f h : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : 1 - c ≠ 0)
    (hB : B ≠ 0) (hf : f ≠ 0) (hf1 : 1 - f ≠ 0)
    (hh : h ≠ 0) :
    (fiveNodeNormalizedExternalResponse a b c A B f h).eval 0 =
      4 * (fiveNodeNormalizedPhaseCubic a b c).eval h / h *
        ((fiveNodeNormalizedPhaseCubic a b c).eval h / (b * c) -
          (fiveNodeNormalizedPhaseCubic A B f).eval h / (B * f)) := by
  simp only [fiveNodeNormalizedExternalResponse, eval_mul, eval_C, eval_add,
    eval_X, zero_mul, add_zero]
  simp only [fiveNodeNormalizedExternalResponseSlope,
    fiveNodeNormalizedPrecedingNorm,
    fiveNodeNormalizedPhaseCubic_eval,
    fiveNodeNormalizedPrecedingQuadratic_eval]
  field_simp [hb, hc, hc1, hB, hf, hf1, hh]
  ring

/-- The upper-root response before using neutrality. -/
theorem fiveNodeNormalizedExternalResponse_eval_one
    {a b c A B f h : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : 1 - c ≠ 0)
    (hB : B ≠ 0) (hf : f ≠ 0) (hf1 : 1 - f ≠ 0)
    (hh : h - 1 ≠ 0) :
    (fiveNodeNormalizedExternalResponse a b c A B f h).eval 1 =
      (4 * (fiveNodeNormalizedPhaseCubic a b c).eval h / (h - 1)) *
        (-(fiveNodeNormalizedPhaseCubic a b c).eval h / (b * (1 - c)) +
          (fiveNodeNormalizedPhaseCubic A B f).eval h / (B * (1 - f))) := by
  simp only [fiveNodeNormalizedExternalResponse, eval_mul, eval_C, eval_add,
    eval_X, mul_one]
  simp only [fiveNodeNormalizedExternalResponseSlope,
    fiveNodeNormalizedPrecedingNorm,
    fiveNodeNormalizedPhaseCubic_eval,
    fiveNodeNormalizedPrecedingQuadratic_eval]
  field_simp [hb, hc, hc1, hB, hf, hf1, hh]
  ring

/-- Root response in equality form. -/
theorem fiveNodeNormalizedExternalResponse_eval_zero_of_neutral
    {a b c A B f h C₀ : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : 1 - c ≠ 0)
    (hB : B ≠ 0) (hf : f ≠ 0) (hf1 : 1 - f ≠ 0)
    (hh : h ≠ 0)
    (hneutral :
      (fiveNodeNormalizedPhaseCubic a b c).eval h *
        (fiveNodeNormalizedPhaseCubic A B f).eval h = -C₀) :
    (fiveNodeNormalizedExternalResponse a b c A B f h).eval 0 =
      4 / h *
        ((fiveNodeNormalizedPhaseCubic a b c).eval h ^ 2 / (b * c) +
          C₀ / (B * f)) := by
  rw [fiveNodeNormalizedExternalResponse_eval_zero
    hb hc hc1 hB hf hf1 hh]
  have hC₀ : C₀ = -((fiveNodeNormalizedPhaseCubic a b c).eval h *
      (fiveNodeNormalizedPhaseCubic A B f).eval h) := by
    linarith
  rw [hC₀]
  ring

/-- Root response in equality form. -/
theorem fiveNodeNormalizedExternalResponse_eval_one_of_neutral
    {a b c A B f h C₀ : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hc1 : 1 - c ≠ 0)
    (hB : B ≠ 0) (hf : f ≠ 0) (hf1 : 1 - f ≠ 0)
    (hh : h - 1 ≠ 0)
    (hneutral :
      (fiveNodeNormalizedPhaseCubic a b c).eval h *
        (fiveNodeNormalizedPhaseCubic A B f).eval h = -C₀) :
    (fiveNodeNormalizedExternalResponse a b c A B f h).eval 1 =
      -(4 / (h - 1)) *
        ((fiveNodeNormalizedPhaseCubic a b c).eval h ^ 2 /
            (b * (1 - c)) +
          C₀ / (B * (1 - f))) := by
  rw [fiveNodeNormalizedExternalResponse_eval_one
    hb hc hc1 hB hf hf1 hh]
  have hC₀ : C₀ = -((fiveNodeNormalizedPhaseCubic a b c).eval h *
      (fiveNodeNormalizedPhaseCubic A B f).eval h) := by
    linarith
  rw [hC₀]
  ring

/-- Five-node estimates at the lower normalized second-kind root. -/
theorem fiveNodeNormalizedExternalResponse_eval_zero_sign
    {a b c A B f h C₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC₀ : 0 < C₀) (hh : h ≠ 0)
    (hneutral :
      (fiveNodeNormalizedPhaseCubic a b c).eval h *
        (fiveNodeNormalizedPhaseCubic A B f).eval h = -C₀) :
    ((0 < h →
        0 < (fiveNodeNormalizedExternalResponse a b c A B f h).eval 0) ∧
      (h < 0 →
        (fiveNodeNormalizedExternalResponse a b c A B f h).eval 0 < 0)) := by
  have heq := fiveNodeNormalizedExternalResponse_eval_zero_of_neutral
    hb.ne' hc.ne' (sub_ne_zero.mpr (ne_of_gt hc1)) hB.ne' hf.ne'
      (sub_ne_zero.mpr (ne_of_gt hf1)) hh hneutral
  have hbracket : 0 <
      (fiveNodeNormalizedPhaseCubic a b c).eval h ^ 2 / (b * c) +
        C₀ / (B * f) := by
    have hfirst : 0 ≤
        (fiveNodeNormalizedPhaseCubic a b c).eval h ^ 2 / (b * c) :=
      div_nonneg (sq_nonneg _) (mul_pos hb hc).le
    have hsecond : 0 < C₀ / (B * f) := div_pos hC₀ (mul_pos hB hf)
    linarith
  constructor
  · intro hhpos
    rw [heq]
    exact mul_pos (div_pos (by norm_num) hhpos) hbracket
  · intro hhneg
    rw [heq]
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by norm_num) hhneg)
      hbracket

/-- Five-node estimates at the upper normalized second-kind root. -/
theorem fiveNodeNormalizedExternalResponse_eval_one_sign
    {a b c A B f h C₀ : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC₀ : 0 < C₀) (hh : h ≠ 1)
    (hneutral :
      (fiveNodeNormalizedPhaseCubic a b c).eval h *
        (fiveNodeNormalizedPhaseCubic A B f).eval h = -C₀) :
    ((h < 1 →
        0 < (fiveNodeNormalizedExternalResponse a b c A B f h).eval 1) ∧
      (1 < h →
        (fiveNodeNormalizedExternalResponse a b c A B f h).eval 1 < 0)) := by
  have heq := fiveNodeNormalizedExternalResponse_eval_one_of_neutral
    hb.ne' hc.ne' (sub_ne_zero.mpr (ne_of_gt hc1)) hB.ne' hf.ne'
      (sub_ne_zero.mpr (ne_of_gt hf1)) (sub_ne_zero.mpr hh) hneutral
  have hbracket : 0 <
      (fiveNodeNormalizedPhaseCubic a b c).eval h ^ 2 /
          (b * (1 - c)) + C₀ / (B * (1 - f)) := by
    have hfirst : 0 ≤
        (fiveNodeNormalizedPhaseCubic a b c).eval h ^ 2 /
          (b * (1 - c)) :=
      div_nonneg (sq_nonneg _) (mul_pos hb (sub_pos.mpr hc1)).le
    have hsecond : 0 < C₀ / (B * (1 - f)) :=
      div_pos hC₀ (mul_pos hB (sub_pos.mpr hf1))
    linarith
  constructor
  · intro hhleft
    rw [heq]
    have hden : h - 1 < 0 := sub_neg.mpr hhleft
    exact mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg (by norm_num) hden))
      hbracket
  · intro hhright
    rw [heq]
    have hden : 0 < h - 1 := sub_pos.mpr hhright
    exact mul_neg_of_neg_of_pos
      (neg_neg_of_pos (div_pos (by norm_num) hden)) hbracket

/-- Five-node estimates at the lower second-kind root, once the exact
Uvarov derivative has been identified with the normalized response. The
coefficient has the sign opposite to `h - theta` (here `theta = 0`). -/
theorem fiveNode_normalizedLower_returnedMomentCoefficient_sign
    {a b c A B f h C₀ curvature nodal kappa : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC₀ : 0 < C₀) (hcurvature : 0 < curvature) (hnodal : nodal < 0)
    (hh : h ≠ 0)
    (hneutral :
      (fiveNodeNormalizedPhaseCubic a b c).eval h *
        (fiveNodeNormalizedPhaseCubic A B f).eval h = -C₀)
    (hkappa : kappa = curvature * nodal / C₀ *
      (fiveNodeNormalizedExternalResponse a b c A B f h).eval 0) :
    (0 < h → kappa < 0) ∧ (h < 0 → 0 < kappa) := by
  have hresponse := fiveNodeNormalizedExternalResponse_eval_zero_sign
    hb hc hc1 hB hf hf1 hC₀ hh hneutral
  have hprefactor : curvature * nodal / C₀ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcurvature hnodal) hC₀
  constructor
  · intro hhpos
    rw [hkappa]
    exact mul_neg_of_neg_of_pos hprefactor (hresponse.1 hhpos)
  · intro hhneg
    rw [hkappa]
    exact mul_pos_of_neg_of_neg hprefactor (hresponse.2 hhneg)

/-- Five-node estimates at the upper second-kind root, normalized to
`theta = 1`. Again the returned moment-normal coefficient has sign opposite
to `h - theta`. -/
theorem fiveNode_normalizedUpper_returnedMomentCoefficient_sign
    {a b c A B f h C₀ curvature nodal kappa : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC₀ : 0 < C₀) (hcurvature : 0 < curvature) (hnodal : 0 < nodal)
    (hh : h ≠ 1)
    (hneutral :
      (fiveNodeNormalizedPhaseCubic a b c).eval h *
        (fiveNodeNormalizedPhaseCubic A B f).eval h = -C₀)
    (hkappa : kappa = curvature * nodal / C₀ *
      (fiveNodeNormalizedExternalResponse a b c A B f h).eval 1) :
    (1 < h → kappa < 0) ∧ (h < 1 → 0 < kappa) := by
  have hresponse := fiveNodeNormalizedExternalResponse_eval_one_sign
    hb hc hc1 hB hf hf1 hC₀ hh hneutral
  have hprefactor : 0 < curvature * nodal / C₀ :=
    div_pos (mul_pos hcurvature hnodal) hC₀
  constructor
  · intro hhright
    rw [hkappa]
    exact mul_neg_of_pos_of_neg hprefactor (hresponse.2 hhright)
  · intro hhleft
    rw [hkappa]
    exact mul_pos hprefactor (hresponse.1 hhleft)

end

end ProofProject

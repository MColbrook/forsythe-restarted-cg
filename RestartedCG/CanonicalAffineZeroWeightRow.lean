module

public import RestartedCG.CanonicalAffineZeroWeightRowStatement
public import RestartedCG.FiniteAffineWeightChart

@[expose] public section


open Filter Polynomial ProofProject
open scoped Topology

namespace RestartedCG

theorem canonicalAffineZeroWeightRow.{u} : CanonicalAffineZeroWeightRow.{u} := by
  intro ι _ _ s lam p u i W T H P w G hd₀ hd₁ hH₀ hH₁ hui hQ
  let D := weightCoordinatesWithout p
  let V := {i : ι // i ≠ p} → ℝ
  let F := T ∘ T
  let q (v : V) := (P (W v)).eval (lam i) * (P (T (W v))).eval (lam i)
  let a (v : V) := q v ^ 2 / (H (W v) * H (T (W v)))
  obtain ⟨_, _, _, hW, hD, _⟩ := finiteAffineWeightChart p
  have hT : AnalyticAt ℝ T w := analyticAt_generalMonicSquaredWeightMap s lam hd₀ hH₀
  have hF : AnalyticAt ℝ F w :=
    (analyticAt_generalMonicSquaredWeightMap s lam hd₁ hH₁).comp hT
  have hG : AnalyticAt ℝ G u := by
    have hInner : AnalyticAt ℝ (F ∘ W) u := hF.comp (hW u)
    have hOuter : AnalyticAt ℝ D ((F ∘ W) u) := hD _
    have hh := hOuter.comp hInner
    exact hh
  have hP : AnalyticAt ℝ (fun v ↦ (P v).eval (lam i)) w :=
    analyticAt_canonicalMonicPolynomial_eval s lam hd₀ (lam i)
  have hPT : AnalyticAt ℝ (fun v ↦ (P (T v)).eval (lam i)) w :=
    (analyticAt_canonicalMonicPolynomial_eval s lam hd₁ (lam i)).comp hT
  have hq : AnalyticAt ℝ q u := by
    have hOuter : AnalyticAt ℝ (fun v ↦ (P v).eval (lam i) * (P (T v)).eval (lam i)) (W u) :=
      hP.mul hPT
    have h := hOuter.comp (hW u)
    exact h
  have hH : AnalyticAt ℝ H w := analyticAt_canonicalMonicEnergy s lam hd₀
  have hHT : AnalyticAt ℝ (H ∘ T) w := (analyticAt_canonicalMonicEnergy s lam hd₁).comp hT
  have hHChart : AnalyticAt ℝ (H ∘ W) u := hH.comp (hW u)
  have hHTChart : AnalyticAt ℝ ((H ∘ T) ∘ W) u := hHT.comp (hW u)
  have ha : AnalyticAt ℝ a u := (hq.pow 2).div (hHChart.mul hHTChart) (mul_ne_zero hH₀ hH₁)
  have ha₀ : a u = 1 := by
    change q u ^ 2 / (H w * H (T w)) = 1
    change q u ^ 2 = H w * H (T w) at hQ
    rw [hQ, div_self (mul_ne_zero hH₀ hH₁)]
  let pr : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hDer : HasFDerivAt (fun v ↦ G v i) pr u := by
    have h := (hasFDerivAt_apply (𝕜 := ℝ) i u).mul ha.differentiableAt.hasFDerivAt
    change HasFDerivAt (fun v ↦ v i * a v) _ u at h
    have h' : HasFDerivAt (fun v ↦ v i * a v) pr u := by
      simpa only [hui, ha₀, zero_smul, one_smul, add_zero, zero_add, pr] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [hHChart.continuousAt.eventually_ne hH₀, hHTChart.continuousAt.eventually_ne hH₁]
      with v hv hv'
    change T (T (W v)) i = v i * a v
    have hWeight : W v i = v i := dif_neg i.property
    rw [show T (T (W v)) i = T (W v) i * (P (T (W v))).eval (lam i) ^ 2 / H (T (W v)) from rfl,
      show T (W v) i = W v i * (P (W v)).eval (lam i) ^ 2 / H (W v) from rfl, hWeight]
    dsimp only [a, q]
    field_simp [hv, hv'] <;> ring
  intro z
  have hj := (hasFDerivAt_apply (𝕜 := ℝ) i (G u)).comp u hG.differentiableAt.hasFDerivAt
  have h := congrArg (fun A : V →L[ℝ] ℝ ↦ A z) (hj.fderiv.symm.trans hDer.fderiv)
  exact h

end RestartedCG

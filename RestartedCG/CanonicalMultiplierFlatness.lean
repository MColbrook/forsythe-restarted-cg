module

public import RestartedCG.CanonicalMultiplierFlatnessStatement
public import RestartedCG.CanonicalEnergyChangeFlatness
public import RestartedCG.CanonicalReturnCoefficientFlatness

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

private structure SameScalarJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (p : E) : Prop where
  value_eq : f p = g p
  derivative : ∃ A : E →L[ℝ] ℝ, HasFDerivAt f A p ∧ HasFDerivAt g A p

private theorem sameScalarJet_of_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (heq : f p = g p)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hflat : HasFDerivAt (fun v ↦ f v - g v) (0 : E →L[ℝ] ℝ) p) :
    SameScalarJet f g p := by
  have h := hf.hasFDerivAt.sub hg.hasFDerivAt
  change HasFDerivAt (fun v ↦ f v - g v) _ p at h
  have hed := sub_eq_zero.mp (h.fderiv.symm.trans hflat.fderiv)
  exact ⟨heq, _, hf.hasFDerivAt, hed ▸ hg.hasFDerivAt⟩

private theorem SameScalarJet.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' g g' : E → ℝ} {p : E} (hf : SameScalarJet f f' p)
    (hg : SameScalarJet g g' p) :
    SameScalarJet (fun x ↦ f x * g x) (fun x ↦ f' x * g' x) p := by
  obtain ⟨hf0, A, hf1, hf2⟩ := hf
  obtain ⟨hg0, B, hg1, hg2⟩ := hg
  have h := hf2.mul hg2
  rw [← hf0, ← hg0] at h
  exact ⟨by rw [hf0, hg0], _, hf1.mul hg1, h⟩

private theorem SameScalarJet.div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' g g' : E → ℝ} {p : E} (hf : SameScalarJet f f' p)
    (hg : SameScalarJet g g' p) (hgNe : g p ≠ 0) :
    SameScalarJet (fun x ↦ f x / g x) (fun x ↦ f' x / g' x) p := by
  obtain ⟨hg0, A, hg1, hg2⟩ := hg
  have hginv := (hasDerivAt_inv hgNe).hasFDerivAt.comp p hg1
  have hgNe' : g' p ≠ 0 := hg0 ▸ hgNe
  have hginv' := (hasDerivAt_inv hgNe').hasFDerivAt.comp p hg2
  rw [← hg0] at hginv'
  have h : SameScalarJet (fun x ↦ (g x)⁻¹) (fun x ↦ (g' x)⁻¹) p :=
    ⟨by rw [hg0], _, hginv, hginv'⟩
  simpa only [div_eq_mul_inv] using hf.mul h

private theorem SameScalarJet.flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E} (h : SameScalarJet f g p) :
    HasFDerivAt (fun v ↦ f v - g v) (0 : E →L[ℝ] ℝ) p := by
  obtain ⟨_, A, hf, hg⟩ := h
  have hh := hf.sub hg
  change HasFDerivAt (fun v ↦ f v - g v) (A - A) p at hh
  simpa only [sub_self] using hh

private theorem evalIncrement_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (C C' : E → Fin s → ℝ) (p : E) (t : ℝ)
    (h : ∀ j, HasFDerivAt (fun v ↦ C' v j - C v j) (0 : E →L[ℝ] ℝ) p) :
    HasFDerivAt
      (fun v ↦ generalMonicEval s (C' v) t - generalMonicEval s (C v) t)
      (0 : E →L[ℝ] ℝ) p := by
  have hterm (j : Fin s) : HasFDerivAt
      (fun v ↦ (C' v j - C v j) * t ^ (j : ℕ)) (0 : E →L[ℝ] ℝ) p := by
    have hj := (h j).mul_const (t ^ (j : ℕ))
    simpa only [smul_zero] using hj
  have hs : HasFDerivAt (fun v ↦ ∑ j, (C' v j - C v j) * t ^ (j : ℕ))
      (0 : E →L[ℝ] ℝ) p := by
    simpa only [Finset.sum_const_zero] using
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin s))) (fun j _ ↦ hterm j)
  apply hs.congr_of_eventuallyEq
  exact Eventually.of_forall fun v ↦ by
    change generalMonicEval s (C' v) t - generalMonicEval s (C v) t = _
    rw [generalMonicEval_sub]
    rfl

theorem canonicalMultiplierFlatness.{u} : CanonicalMultiplierFlatness.{u} := by
  intro ι _ s lam w T H P B hd₀ hd₁ hH₀ hH₁eq hProduct
  let V := ι → ℝ
  let G : V → V := T ∘ T
  let C := generalMonicCoefficients s lam
  have hH₁ : H (T w) ≠ 0 := hH₁eq ▸ hH₀
  have hTdef (v : V) (i : ι) : T v i = v i * (P v).eval (lam i) ^ 2 / H v := rfl
  have hFixed : G w = w := by
    funext i
    change T (T w) i = w i
    rw [hTdef (T w), hTdef w, div_mul_eq_mul_div, div_div, mul_assoc, ← mul_pow,
      hProduct i, ← hH₁eq, ← pow_two, mul_div_cancel_right₀ _ (pow_ne_zero 2 hH₁)]
  have hd₂ : (finiteMomentGram s lam (G w)).det ≠ 0 := hFixed.symm ▸ hd₀
  have hd₃ : (finiteMomentGram s lam (T (G w))).det ≠ 0 := hFixed.symm ▸ hd₁
  have hH₂ : H (G w) ≠ 0 := hFixed.symm ▸ hH₀
  have hProduct₁ (i : ι) :
      (P (T w)).eval (lam i) * (P (G w)).eval (lam i) = H (G w) := by
    rw [hFixed, mul_comm, hProduct, hH₁eq]
  have hT : AnalyticAt ℝ T w := analyticAt_generalMonicSquaredWeightMap s lam hd₀ hH₀
  have hG : AnalyticAt ℝ G w :=
    (analyticAt_generalMonicSquaredWeightMap s lam hd₁ hH₁).comp hT
  have hHT : AnalyticAt ℝ (H ∘ T) w := (analyticAt_canonicalMonicEnergy s lam hd₁).comp hT
  have hHTG : AnalyticAt ℝ ((H ∘ T) ∘ G) w := by
    apply AnalyticAt.comp _ hG
    simpa only [hFixed] using hHT
  have hH : AnalyticAt ℝ H w := analyticAt_canonicalMonicEnergy s lam hd₀
  have hsumT (v : V) (hv : H v ≠ 0) : (∑ i, T v i) = 1 := by
    simp only [hTdef, ← Finset.sum_div]
    exact div_self hv
  have hE₀ := canonicalEnergyChangeFlatness s lam w hd₀ hd₁ hH₀ hH₁ hProduct
  have hE₁ := canonicalEnergyChangeFlatness s lam (T w) hd₁ hd₂ hH₁ hH₂ hProduct₁
  have hΔ₁ : HasFDerivAt (fun v ↦ H (G v) - H (T v)) (0 : V →L[ℝ] ℝ) w := by
    have h : HasFDerivAt
        (fun v ↦ H (G v) * (∑ i, T v i) - H (T v)) (0 : V →L[ℝ] ℝ) w := by
      simpa only [G, H, T, Function.comp_def, ContinuousLinearMap.zero_comp] using
        hE₁.comp w hT.differentiableAt.hasFDerivAt
    apply h.congr_of_eventuallyEq
    filter_upwards [hH.continuousAt.eventually_ne hH₀] with v hv
    simp only [hsumT v hv, mul_one]
  have hΔ₂ : HasFDerivAt (fun v ↦ H (T (G v)) - H (G v)) (0 : V →L[ℝ] ℝ) w := by
    have he : HasFDerivAt (fun v ↦ H (T v) * (∑ i, v i) - H v) (0 : V →L[ℝ] ℝ) (G w) :=
      hFixed.symm ▸ hE₀
    have h : HasFDerivAt
        (fun v ↦ H (T (G v)) * (∑ i, G v i) - H (G v)) (0 : V →L[ℝ] ℝ) w := by
      simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using
        he.comp w hG.differentiableAt.hasFDerivAt
    apply h.congr_of_eventuallyEq
    filter_upwards [hHT.continuousAt.eventually_ne hH₁] with v hv
    change H (T (G v)) - H (G v) = H (T (G v)) * (∑ i, T (T v) i) - H (G v)
    rw [hsumT (T v) hv, mul_one]
  have hΔ : HasFDerivAt (fun v ↦ H (T (G v)) - H (T v)) (0 : V →L[ℝ] ℝ) w := by
    have h := hΔ₂.add hΔ₁
    rw [add_zero] at h
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall fun v ↦ by
      change H (T (G v)) - H (T v) = (H (T (G v)) - H (G v)) + (H (G v) - H (T v))
      ring
  have hJetH : SameScalarJet (fun v ↦ H (T (G v))) (fun v ↦ H (T v)) w :=
    sameScalarJet_of_flat (by rw [hFixed]) hHTG.differentiableAt hHT.differentiableAt hΔ
  refine ⟨hFixed, fun i ↦ ⟨?_, ?_⟩⟩
  · change (((P w).eval (lam i) * (P (T w)).eval (lam i)) / H (T w)) ^ 2 = 1
    rw [hProduct, div_self hH₁, one_pow]
  · let f (x : V) := (P x).eval (lam i)
    have hf : AnalyticAt ℝ f w := analyticAt_canonicalMonicPolynomial_eval s lam hd₀ (lam i)
    have hf₁ : AnalyticAt ℝ f (T w) := analyticAt_canonicalMonicPolynomial_eval s lam hd₁ (lam i)
    have hfT := hf₁.comp hT
    have hfG : AnalyticAt ℝ (f ∘ G) w := ((hFixed.symm ▸ hf) : AnalyticAt ℝ f (G w)).comp hG
    have hfTG : AnalyticAt ℝ ((f ∘ T) ∘ G) w :=
      ((hFixed.symm ▸ hfT) : AnalyticAt ℝ (f ∘ T) (G w)).comp hG
    have hfΔ (u : V) (h : ∀ j : Fin s, HasFDerivAt
        (fun v ↦ C (G v) j - C v j) (0 : V →L[ℝ] ℝ) u) :
        HasFDerivAt (fun v ↦ f (G v) - f v) (0 : V →L[ℝ] ℝ) u := by
      simpa only [f, P, C, Function.comp_def, canonicalMonicPolynomial_eval] using
        evalIncrement_flat C (C ∘ G) u (lam i) h
    have hJet₀ : SameScalarJet (fun v ↦ f (G v)) f w :=
      sameScalarJet_of_flat (by rw [hFixed]) hfG.differentiableAt hf.differentiableAt
        (hfΔ _ (canonicalReturnCoefficientFlatness s lam w hd₀ hd₁ hd₂ hH₀ hH₁ hProduct))
    have hFlat₁ := hfΔ _ (canonicalReturnCoefficientFlatness s lam (T w) hd₁ hd₂ hd₃ hH₁ hH₂ hProduct₁)
    have hfΔ₁ : HasFDerivAt (fun v ↦ f (T (G v)) - f (T v)) (0 : V →L[ℝ] ℝ) w := by
      simpa only [G, Function.comp_def, ContinuousLinearMap.zero_comp] using
        hFlat₁.comp w hT.differentiableAt.hasFDerivAt
    have hJet₁ : SameScalarJet (fun v ↦ f (T (G v))) (fun v ↦ f (T v)) w :=
      sameScalarJet_of_flat (by rw [hFixed]) hfTG.differentiableAt hfT.differentiableAt hfΔ₁
    have hH₃ : H (T (G w)) ≠ 0 := by
      rw [hFixed]
      exact hH₁
    have hRatio := (hJet₀.mul hJet₁).div hJetH hH₃
    simpa only [B, G, f, Function.comp_def, pow_two] using (hRatio.mul hRatio).flat

end RestartedCG

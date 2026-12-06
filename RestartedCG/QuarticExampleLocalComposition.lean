module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section


open scoped BigOperators ContDiff
open Filter Set Topology

namespace ForsytheCG

/-- The quantitative chain rule with local smoothness hypotheses. -/
theorem prescribedLocalCompositionBound
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (g : F → G) (x : E) (n k : ℕ) (hk : k ≤ n)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) (C D : ℝ)
    (hG : ∀ j ≤ k, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (hF : ∀ j ≤ k, 1 ≤ j → ‖iteratedFDeriv ℝ j f x‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ (k.factorial : ℝ) * C * D ^ k := by
  obtain ⟨u, hu, hxu, hfu⟩ := hf.contDiffOn' (le_refl _) (by simp)
  obtain ⟨v, hv, hfxv, hgv⟩ := hg.contDiffOn' (le_refl _) (by simp)
  have hfo : ContDiffOn ℝ n f u := by simpa using hfu
  have hgo : ContDiffOn ℝ n g v := by simpa using hgv
  have hpre : f ⁻¹' v ∈ 𝓝 x := hf.continuousAt.preimage_mem_nhds (hv.mem_nhds hfxv)
  obtain ⟨U, hUpre, hUopen, hxU⟩ := mem_nhds_iff.mp hpre
  let s := u ∩ U
  have hs := (hu.inter hUopen).uniqueDiffOn (𝕜 := ℝ)
  have ht := hv.uniqueDiffOn (𝕜 := ℝ)
  have hx : x ∈ s := ⟨hxu, hxU⟩
  have hmap : MapsTo f s v := fun _ hz ↦ hUpre hz.2
  have hgb (j : ℕ) (hj : j ≤ k) : ‖iteratedFDerivWithin ℝ j g v (f x)‖ ≤ C := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv ht (hg.of_le (by exact_mod_cast hj.trans hk)) hfxv]
    exact hG j hj
  have hfb (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ k) : ‖iteratedFDerivWithin ℝ j f s x‖ ≤ D ^ j := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.of_le (by exact_mod_cast hj.trans hk)) hx]
    exact hF j hj hj₀
  have hh := norm_iteratedFDerivWithin_comp_le hgo (hfo.mono inter_subset_left)
    (show (k : ℕ∞ω) ≤ n by exact_mod_cast hk) ht hs hmap hx hgb hfb
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((hg.comp x hf).of_le (by exact_mod_cast hk)) hx] at hh
  exact hh

/-- Assemble the independently evaluated coordinates in the maximum norm. -/
theorem prescribedLocalPiJetBound
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (f : E → ι → ℝ) (x : E) (n k : ℕ) (hk : k ≤ n) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i, ContDiffAt ℝ n (fun z ↦ f z i) x)
    (h : ∀ i, ‖iteratedFDeriv ℝ k (fun z ↦ f z i) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  have hf' : ContDiffAt ℝ n f x := contDiffAt_pi.mpr hf
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro m
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB
    (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j)))).mpr ?_
  intro i
  let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := L.iteratedFDeriv_comp_left hf' (show (k : ℕ∞ω) ≤ n by exact_mod_cast hk)
  have heq : (iteratedFDeriv ℝ k f x m) i =
      iteratedFDeriv ℝ k (fun z ↦ f z i) x m := (DFunLike.congr_fun he m).symm
  rw [heq]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (h i) (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j)))

/-- Positive-order derivatives of a continuous linear map are controlled by
its operator norm, with equality in order one. -/
theorem prescribedLinearPositiveOrderJet
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (x : E) (k : ℕ) (hk : 1 ≤ k) :
    ‖iteratedFDeriv ℝ k L x‖ ≤ ‖L‖ ^ k := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => rw [norm_iteratedFDeriv_one, L.fderiv, pow_one]
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv]
      have he : fderiv ℝ (fun z ↦ L z) = fun _ ↦ L := funext fun _ ↦ L.fderiv
      rw [he, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact pow_nonneg (norm_nonneg _) _

/-- Assemble the two parts of a product in the maximum norm. -/
theorem prescribedProductJetBound
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F × G) (x : E) (n k : ℕ) (hk : k ≤ n) (B : ℝ) (hB : 0 ≤ B)
    (hf : ContDiffAt ℝ n f x)
    (h1 : ‖iteratedFDeriv ℝ k (fun z ↦ (f z).1) x‖ ≤ B)
    (h2 : ‖iteratedFDeriv ℝ k (fun z ↦ (f z).2) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  let p := ContinuousLinearMap.fst ℝ F G
  let q := ContinuousLinearMap.snd ℝ F G
  have hP := p.iteratedFDeriv_comp_left hf (show (k : ℕ∞ω) ≤ n by exact_mod_cast hk)
  have hQ := q.iteratedFDeriv_comp_left hf (show (k : ℕ∞ω) ≤ n by exact_mod_cast hk)
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro m
  have heP : (iteratedFDeriv ℝ k f x m).1 = iteratedFDeriv ℝ k (fun z ↦ (f z).1) x m :=
    (DFunLike.congr_fun hP m).symm
  have heQ : (iteratedFDeriv ℝ k f x m).2 = iteratedFDeriv ℝ k (fun z ↦ (f z).2) x m :=
    (DFunLike.congr_fun hQ m).symm
  rw [Prod.norm_def, heP, heQ]
  exact max_le
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j))))
    ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun j _ ↦ norm_nonneg (m j))))

end ForsytheCG
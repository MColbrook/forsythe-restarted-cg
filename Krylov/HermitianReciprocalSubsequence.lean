module
public import Krylov.HermitianReciprocalClusters
/-! # Extraction of a common reciprocal dual limit from any sequence of restarts

The parity selection and compactness argument are adapted from
`RestartedCG.finiteDualPointwiseCommonSubsequenceLimits`. The dual
interpolation step uses the residual-polynomial normalisation.
-/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

theorem reciprocal_subsequence
    {ι : Type*} [DecidableEq ι] (J A : Finset ι) (s d : ℕ)
    (x : ι → ℝ) (w : ℕ → ι → ℝ) (P K : ℕ → ℝ[X])
    (Pe Po : ℝ[X]) (H : ℕ → ℝ) (h : ℝ) :
    let S := J ∪ A
    let z := fun i => (x i)⁻¹
    let D := Lagrange.nodal S z
    Disjoint J A → d < J.card → Set.InjOn z (S : Set ι) → (∀ i∈S, x i≠0) → 0 < h →
    (∀ n, H n ≠ 0) →
    (∀ n, IsMonicOfDegree (K n) (A.card + d)) →
    (∀ n i, i ∈ S → w n i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ n i, i ∈ S → w n i * (P n).eval (x i)*x i^s = H n * (K n).eval (z i) / D.derivative.eval (z i)) →
    (∀ n i, i ∈ S → w (n + 1) i = w n i * (P n).eval (x i) ^ 2 / H n) →
    Tendsto H atTop (𝓝 h) →
    (∀ i ∈ S, Tendsto (fun n ↦ (P (2 * n)).eval (x i)) atTop (𝓝 (Pe.eval (x i)))) →
    (∀ i ∈ S, Tendsto (fun n ↦ (P (2 * n + 1)).eval (x i)) atTop (𝓝 (Po.eval (x i)))) →
    (∀ i ∈ A, Tendsto (fun n ↦ w n i) atTop (𝓝 0)) →
    (∀ i ∈ J, Pe.eval (x i) * Po.eval (x i) = h) →
    ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ (ψ : ℕ → ℕ) (u : ι → ℝ) (R : ℝ[X]) (b : ℕ),
      StrictMono ψ ∧ b ≤ 1 ∧ (∀ n, φ (ψ n) % 2 = b) ∧
      (∀ i ∈ S, Tendsto (fun n ↦ w (φ (ψ n)) i) atTop (𝓝 (u i))) ∧
      (∀ i, 0 ≤ u i) ∧
      IsMonicOfDegree R d ∧
      (∀ j, Tendsto (fun n ↦ (K (φ (ψ n))).coeff j) atTop
        (𝓝 ((Lagrange.nodal A z * R).coeff j))) ∧
      (∀ j, Tendsto (fun n ↦ (K (φ (ψ n) + 1)).coeff j) atTop
        (𝓝 ((Lagrange.nodal A z * R).coeff j))) ∧
      (∀ i ∈ J, (u i*x i^s) * (if b = 0 then Pe else Po).eval (x i) =
        h * R.eval (z i) / (Lagrange.nodal J z).derivative.eval (z i)) := by
  intro S z D hJA hd hx hx0 hh hHne hK hweights hDual hUpd hH hPe hPo hExt hProd φ hφ
  let W : Set (↥S → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hW : IsCompact W := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hParity : ∃ (χ : ℕ → ℕ) (b : ℕ), StrictMono χ ∧ b ≤ 1 ∧ ∀ n, φ (χ n) % 2 = b := by
    by_cases hEven : ∃ᶠ n in atTop, φ n % 2 = 0
    · obtain ⟨χ, hχ, hm⟩ := extraction_of_frequently_atTop hEven
      exact ⟨χ, 0, hχ, by decide, hm⟩
    · have hOdd : ∃ᶠ n in atTop, φ n % 2 = 1 :=
        ((not_frequently.mp hEven).mono fun n hn ↦ (Nat.mod_two_eq_zero_or_one (φ n)).resolve_left hn).frequently
      obtain ⟨χ, hχ, hm⟩ := extraction_of_frequently_atTop hOdd
      exact ⟨χ, 1, hχ, le_rfl, hm⟩
  obtain ⟨χ, b, hχ, hb, hpar⟩ := hParity
  let wS (n : ℕ) (i : ↥S) := w n i
  obtain ⟨uS, huW, τ, hτ, hu⟩ := hW.tendsto_subseq
    (x := wS ∘ φ ∘ χ) (fun n i _ ↦ hweights (φ (χ n)) i i.property)
  let u (i : ι) : ℝ := if hi : i ∈ S then uS ⟨i, hi⟩ else 0
  let ψ := χ ∘ τ
  let f := φ ∘ ψ
  have hψ : StrictMono ψ := hχ.comp hτ
  have hf : StrictMono f := hφ.comp hψ
  have hm (n : ℕ) : f n % 2 = b := hpar (τ n)
  have hu' (i : ι) (hi : i ∈ S) : Tendsto (fun n ↦ w (f n) i) atTop (𝓝 (u i)) := by
    have h := (continuous_apply (⟨i, hi⟩ : ↥S)).continuousAt.tendsto.comp hu
    simpa only [u, dif_pos hi, Function.comp_def, wS, f, ψ] using h
  have hu0 (i : ι) : 0 ≤ u i := by
    by_cases hi : i ∈ S
    · simpa only [u, dif_pos hi] using (huW (⟨i, hi⟩ : ↥S) (Set.mem_univ _)).1
    · simp only [u, dif_neg hi, le_rfl]
  have hz (i : ι) (hi : i ∈ A) : u i = 0 :=
    tendsto_nhds_unique (hu' i (Finset.mem_union_right _ hi))
      ((hExt i hi).comp hf.tendsto_atTop)
  let Pe' := if b = 0 then Pe else Po
  let Po' := if b = 0 then Po else Pe
  have hp : ∀ i ∈ J, Pe'.eval (x i) * Po'.eval (x i) = h := by
    intro i hi
    by_cases hz : b = 0
    · simpa only [Pe', Po', if_pos hz] using hProd i hi
    · simpa only [Pe', Po', if_neg hz, mul_comm] using hProd i hi
  let g (n : ℕ) := f n / 2
  have hIndex (n : ℕ) : f n = 2 * g n + b := by
    simpa only [g, hm] using (Nat.div_add_mod (f n) 2).symm
  have hg : StrictMono g := by
    intro m n hmn
    have h := hf hmn
    rw [hIndex m, hIndex n] at h
    omega
  have hPe' (i : ι) (hi : i ∈ S) :
      Tendsto (fun n ↦ (P (f n)).eval (x i)) atTop (𝓝 (Pe'.eval (x i))) := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · simpa only [hIndex, add_zero, Pe', if_pos rfl, Function.comp_def] using
        (hPe i hi).comp hg.tendsto_atTop
    · obtain rfl : b = 1 := by omega
      simpa only [hIndex, Pe', if_neg (by decide : (1 : ℕ) ≠ 0), Function.comp_def] using
        (hPo i hi).comp hg.tendsto_atTop
  have hPo' (i : ι) (hi : i ∈ S) :
      Tendsto (fun n ↦ (P (f n + 1)).eval (x i)) atTop (𝓝 (Po'.eval (x i))) := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · simpa only [hIndex, add_zero, Po', if_pos rfl, Function.comp_def] using
        (hPo i hi).comp hg.tendsto_atTop
    · obtain rfl : b = 1 := by omega
      have he (n : ℕ) : f n + 1 = 2 * (g n + 1) := by rw [hIndex]; omega
      have hNext : StrictMono (fun n ↦ g n + 1) := fun _ _ hmn ↦ Nat.succ_lt_succ (hg hmn)
      simpa only [he, Po', if_neg (by decide : (1 : ℕ) ≠ 0), Function.comp_def] using
        (hPe i hi).comp hNext.tendsto_atTop
  have hf' : StrictMono (fun n ↦ f n + 1) := fun _ _ hmn ↦ Nat.succ_lt_succ (hf hmn)
  obtain ⟨R, hR, hCoeff, hCoeff', hRec⟩ :=
    reciprocal_cluster_transport J A s d x u (w ∘ f) (fun n ↦ w (f n + 1))
      (P ∘ f) (fun n ↦ P (f n + 1)) (K ∘ f) (fun n ↦ K (f n + 1))
      Pe' Po' (H ∘ f) (fun n ↦ H (f n + 1)) h hJA hd hx hx0 hh
      (fun n ↦ ⟨hHne _, hHne _⟩) (fun n ↦ ⟨hK _, hK _⟩)
      (fun n ↦ hDual (f n)) (fun n ↦ hDual (f n + 1)) (fun n ↦ hUpd (f n))
      (hH.comp hf.tendsto_atTop) (hH.comp hf'.tendsto_atTop)
      hu' hPe' hPo' hz hp
  exact ⟨ψ, u, R, b, hψ, hb, hm, hu', hu0, hR, hCoeff, hCoeff', hRec⟩

end ForsytheKrylov.Hermitian

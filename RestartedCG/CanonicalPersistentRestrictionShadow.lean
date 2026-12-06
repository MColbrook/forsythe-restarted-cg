module

public import RestartedCG.CanonicalPersistentRestrictionShadowStatement
public import RestartedCG.CanonicalSpectralRestrictionShadow
public import RestartedCG.CanonicalPersistentSupportBounds

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

theorem canonicalPersistentRestrictionShadow : CanonicalPersistentRestrictionShadow := by
  intro ι _ _ S p s lam w Pe Po h hNE T H P q mu T' m r
    hs hlam hlPos hh hdegE hdegO hw hsum hOrb hSupport hHlim hPe hPo hLevel hRet hp hPos hOmit
  obtain ⟨hRatio, hDecay, hClusterS⟩ :=
    canonicalPersistentSupportBounds S s lam w Pe Po h hh hdegE hdegO hw hsum hOrb
      hHlim hPe hPo hLevel hRet hPos hOmit
  obtain ⟨N₀, C, θ, hC, hθ, hθ1, hO⟩ := hDecay
  let w₀ (n : ℕ) := w (2 * N₀ + n)
  have hEven (n : ℕ) : w₀ (2 * n) = w (2 * (N₀ + n)) := by simp [w₀, Nat.mul_add]
  have hOdd (n : ℕ) : w₀ (2 * n + 1) = w (2 * (N₀ + n) + 1) := by
    simp only [w₀, Nat.mul_add, Nat.add_assoc]
  have hShift (k : ℕ) : Tendsto (fun n : ℕ ↦ k + n) atTop atTop := by
    simpa only [Nat.add_comm k] using tendsto_add_atTop_nat k
  have hOrbit₀ (n : ℕ) : w₀ (n + 1) = T (w₀ n) := by
    simpa only [w₀, Nat.add_assoc] using hOrb (2 * N₀ + n)
  have hSupport₀ (a : ι → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (ha : Tendsto (w₀ ∘ φ) atTop (𝓝 a)) : ∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < a (e j) :=
    hSupport a (fun n ↦ 2 * N₀ + φ n) (fun _ _ hab ↦ Nat.add_lt_add_left (hφ hab) (2 * N₀)) ha
  have hH₀ : Tendsto (fun n ↦ H (w₀ n)) atTop (𝓝 h) := hHlim.comp (hShift (2 * N₀))
  have hPe₀ (j : ℕ) : Tendsto (fun n ↦ (P (w₀ (2 * n))).coeff j) atTop (𝓝 (Pe.coeff j)) := by
    simpa only [Function.comp_def, hEven] using (hPe j).comp (hShift N₀)
  have hPo₀ (j : ℕ) : Tendsto (fun n ↦ (P (w₀ (2 * n + 1))).coeff j) atTop (𝓝 (Po.coeff j)) := by
    simpa only [Function.comp_def, hOdd] using (hPo j).comp (hShift N₀)
  have hLevel₀ (a : ι → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (ha : Tendsto (fun n ↦ w₀ (2 * φ n)) atTop (𝓝 a)) (i : ι) (hi : 0 < a i) : q i = h :=
    hLevel a (fun n ↦ N₀ + φ n) (fun _ _ hab ↦ Nat.add_lt_add_left (hφ hab) N₀)
      (by simpa only [hEven] using ha) i hi
  have hPos₀ (n : ℕ) (i : ι) (hi : i ∈ S) : 0 < w₀ (2 * n) i := by
    rw [hEven]
    exact hPos (N₀ + n) i hi
  have hRatio₀ (i : ι) (hi : i ∈ S) :
      Tendsto (fun n ↦ w₀ (2 * (n + 1)) i / w₀ (2 * n) i) atTop (𝓝 1) := by
    simpa only [Function.comp_def, hEven, Nat.add_assoc] using (hRatio i hi).comp (hShift N₀)
  have hm₀ (n : ℕ) : 0 < (∑ i ∈ S, w₀ (2 * n) i) ∧
      1 - (∑ i ∈ S, w₀ (2 * n) i) ≤ C * θ ^ n := by
    refine ⟨(hPos₀ n p p.property).trans_le ?_, ?_⟩
    · exact Finset.single_le_sum (fun i _ ↦ hw _ i) p.property
    · simpa only [hEven] using (hO n).2
  obtain ⟨v, N, B, hB, hV, hVpos, hClose, hLift⟩ :=
    canonicalSpectralRestrictionShadow S p s lam w₀ Pe Po h C θ hNE hs hlam hlPos hh hC hθ hθ1
      (fun n ↦ hw _) (fun n ↦ hsum _) hOrbit₀ hSupport₀ hH₀ hPe₀ hPo₀
      hLevel₀ hRet hp hPos₀ hRatio₀ hm₀
  refine ⟨v, N₀ + N, B, θ, hB, hθ, hθ1, hV, hVpos, ?_, ?_, hClusterS⟩
  · intro n
    simpa only [r, m, hEven, Nat.add_assoc] using hClose n
  · simpa only [hEven, Nat.add_assoc] using hLift

end RestartedCG

module

public import RestartedCG.CanonicalSupportRestrictionStatement
public import RestartedCG.CanonicalPersistentRestrictionShadow
public import RestartedCG.CanonicalParityTransfer
public import RestartedCG.CanonicalLimitPhases
public import RestartedCG.CompactSequenceClusterSet

@[expose] public section


open Filter Set Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

private theorem subsequenceLimit_iff_tail {E : Type*} [MetricSpace E]
    (f : ℕ → E) (N : ℕ) (p : E) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ f (φ n)) atTop (𝓝 p)) ↔
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ f (N + φ n)) atTop (𝓝 p)) := by
  let shift := fun n : ℕ ↦ N + n
  have hMap : Filter.map shift atTop = atTop := by
    simpa only [shift, Nat.add_comm N] using map_add_atTop_eq_nat N
  have hCluster : MapClusterPt p atTop (f ∘ shift) ↔ MapClusterPt p atTop f := by
    rw [mapClusterPt_comp, hMap]
  constructor
  · rintro ⟨φ, hφ, hf⟩
    have hc := hCluster.mpr (MapClusterPt.of_comp hφ.tendsto_atTop hf.mapClusterPt)
    exact hc.tendsto_subseq
  · rintro ⟨φ, hφ, hf⟩
    have hc := hCluster.mp (MapClusterPt.of_comp hφ.tendsto_atTop hf.mapClusterPt)
    exact hc.tendsto_subseq

set_option maxHeartbeats 2000000 in
theorem canonicalSupportRestriction : CanonicalSupportRestriction := by
  intro ι _ _ S p s lam w Pe Po h hNE T H P q mu T' m r
    hs hlam hlamPos hh hdeg₀ hdeg₁ hw hSum hOrb hEach hSupp hLimH hPe hPo hLevel hRet hp hPos hOmit
  obtain ⟨v, N, B, θ, hB, hθ, hθ1, hVr, hVpos, hClose, hLift, hClusterS⟩ :=
    canonicalPersistentRestrictionShadow S p s lam w Pe Po h hNE hs hlam hlamPos hh hdeg₀ hdeg₁
      hw hSum hOrb hSupp hLimH hPe hPo hLevel hRet hp hPos hOmit
  let T₀ := generalSquaredWeightMap s lam
  let T₀' := generalSquaredWeightMap s mu
  let wN (n : ℕ) := w (2 * N + n)
  let E := extendWeightsByZero S
  have heven (n : ℕ) : wN (2 * n) = w (2 * (N + n)) := by simp [wN, Nat.mul_add]
  have hodd (n : ℕ) : wN (2 * n + 1) = w (2 * (N + n) + 1) := by
    simp only [wN, Nat.mul_add, Nat.add_assoc]
  have hShift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hT₀ (n : ℕ) : T₀ (wN n) = T (wN n) := by
    obtain ⟨e, he⟩ := hEach (2 * N + n)
    exact (canonicalSupportedSinglePhase s lam (wN n) hs hlam hlamPos (hw _) e he).map_eq_monic
  have hOrbN (n : ℕ) : wN (n + 1) = T₀ (wN n) := by
    rw [hT₀]
    simpa only [wN, Nat.add_assoc] using hOrb (2 * N + n)
  have hNeS : ∃ e : Fin (s + 1) ↪ ↥S, True := by
    let K : Set (ι → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)
    have hk : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hkMem (n : ℕ) : w (2 * n) ∈ K := by
      intro i _
      exact ⟨hw _ _, (Finset.single_le_sum (fun j _ ↦ hw (2 * n) j) (Finset.mem_univ i)).trans_eq
        (hSum (2 * n))⟩
    obtain ⟨a, _, φ, hφ, ha⟩ := hk.tendsto_subseq hkMem
    have h2φ : StrictMono (fun n ↦ 2 * φ n) :=
      fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left (hφ hab) (by decide)
    obtain ⟨e, he⟩ := hSupp a (fun n ↦ 2 * φ n) h2φ ha
    exact ⟨⟨fun j ↦ ⟨e j, hClusterS a φ hφ ha (e j) (he j)⟩,
      fun _ _ hj ↦ e.injective (congrArg Subtype.val hj)⟩, trivial⟩
  obtain ⟨f, _⟩ := hNeS
  have hT₀' (n : ℕ) : T₀' (v n) = T' (v n) := by
    have h0 (i : ↥S) : 0 ≤ v n i := ((hVpos n).2.2 i).1.le
    exact (canonicalSupportedSinglePhase s mu (v n) hs (hlam.comp Subtype.val_injective)
      (fun i ↦ hlamPos i) h0 f (fun j ↦ ((hVpos n).2.2 (f j)).1)).map_eq_monic
  have hSuppN (a : ι → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (ha : Tendsto (fun n ↦ wN (2 * φ n)) atTop (𝓝 a)) :
      (∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < a (e j)) ∧
      (∃ e : Fin (s + 1) ↪ ι, ∀ j, 0 < T₀ a (e j)) := by
    let ψ (n : ℕ) := N + φ n
    have hψ : StrictMono ψ := fun _ _ h ↦ Nat.add_lt_add_left (hφ h) N
    have ha' : Tendsto (fun n ↦ w (2 * ψ n)) atTop (𝓝 a) := by simpa only [heven, ψ] using ha
    have hP := canonicalLimitPhases s lam w Pe Po h hs hlam hlamPos hw hSum hOrb hSupp hLimH hPe hPo
      a ψ hψ ha'
    have hEvenMono : StrictMono (fun n ↦ 2 * ψ n) :=
      fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (hψ h) (by decide)
    have hOddMono : StrictMono (fun n ↦ 2 * ψ n + 1) :=
      fun _ _ h ↦ Nat.succ_lt_succ (hEvenMono h)
    refine ⟨hSupp a (fun n ↦ 2 * ψ n) hEvenMono ha', ?_⟩
    rw [show T₀ a = T a from hP.1.map_eq_monic]
    exact hSupp (T a) (fun n ↦ 2 * ψ n + 1) hOddMono hP.2.2.1
  have hPeN (j : ℕ) : Tendsto (fun n ↦ (P (wN (2 * n))).coeff j) atTop (𝓝 (Pe.coeff j)) := by
    simpa only [heven, Function.comp_def] using (hPe j).comp hShift
  have hPoN (j : ℕ) : Tendsto (fun n ↦ (P (wN (2 * n + 1))).coeff j) atTop (𝓝 (Po.coeff j)) := by
    simpa only [hodd, Function.comp_def] using (hPo j).comp hShift
  have hLiftN : Tendsto (fun n ↦ dist (E (v n)) (wN (2 * n))) atTop (𝓝 0) := by
    simpa only [heven] using hLift
  obtain ⟨hMatch, hCoeffE, hCoeffO⟩ :=
    canonicalParityTransfer S s lam wN v Pe Po hs hlam hlamPos (fun n ↦ hw _) (fun n ↦ hSum _)
      hOrbN hSuppN hLiftN hPeN hPoN
  refine ⟨v, N, B, θ, hB, hθ, hθ1, hVr, hVpos, hClose, hLift, ?_, hCoeffE, ?_⟩
  · intro a
    constructor
    · refine (subsequenceLimit_iff_tail (fun n ↦ w (2 * n)) N a).trans ?_
      constructor
      · rintro ⟨φ, hφ, ha⟩
        refine ⟨φ, hφ, (hMatch a φ hφ).1.mp ?_⟩
        simpa only [heven] using ha
      · rintro ⟨φ, hφ, ha⟩
        refine ⟨φ, hφ, ?_⟩
        simpa only [heven] using (hMatch a φ hφ).1.mpr ha
    · refine (subsequenceLimit_iff_tail (fun n ↦ w (2 * n + 1)) N a).trans ?_
      constructor
      · rintro ⟨φ, hφ, ha⟩
        have h : Tendsto (fun n ↦ E (T₀' (v (φ n)))) atTop (𝓝 a) :=
          (hMatch a φ hφ).2.mp (by simpa only [hodd] using ha)
        exact ⟨φ, hφ, by simpa only [hT₀'] using h⟩
      · rintro ⟨φ, hφ, ha⟩
        have h : Tendsto (fun n ↦ E (T₀' (v (φ n)))) atTop (𝓝 a) := by
          simpa only [hT₀'] using ha
        exact ⟨φ, hφ, by simpa only [hodd] using (hMatch a φ hφ).2.mpr h⟩
  · intro j
    have h := hCoeffO j
    change Tendsto ((fun u ↦ (canonicalMonicPolynomial s mu u).coeff j) ∘
      (fun n ↦ T₀' (v n))) atTop _ at h
    rw [funext hT₀'] at h
    exact h

end RestartedCG

module
public import Krylov.ShadowRates
/-! Adaptation of RestartedCG.PeriodicMapLocalEstimates to Hölder-order local errors. -/
@[expose] public section
namespace KrylovAnalysis
open ForsytheCG Set
open scoped BigOperators

/-- The exact discrete period maps have a uniform linearization along
the periodic orbit, a bounded weighted right inverse at each phase,
and state estimates throughout each block. -/
def LocalWithRate : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (U : Set E) (G : E → E) (γ : ℝ → E) (T : ℝ) (F : ℕ → E → E) (β : ℝ), 0 < β → β ≤ 1 →
      IsOpen U → ContDiffOn ℝ 3 G U → 0 < T → Function.Periodic γ T →
      (∀ t, γ t ∈ U ∧ HasDerivAt γ (G (γ t)) t) →
      Consistency U G F β →
      ∃ (N₀ : ℕ) (ρ r C Q : ℝ), 2 ≤ N₀ ∧
        1 ≤ (N₀ : ℝ) * (Real.exp T - 1) ∧ Real.exp (-T * β) < ρ ∧ ρ < 1 ∧
        0 < r ∧ 1 ≤ C ∧ 1 ≤ Q ∧ LipschitzWith C.toNNReal γ ∧
        ∀ φ ∈ Set.Icc (0 : ℝ) T,
          ∃ (L : E →L[ℝ] E) (K : RestartedCG.ShadowingSequence E →L[ℝ] RestartedCG.ShadowingSequence E),
            ‖K‖ ≤ Q ∧
            (∀ f j, RestartedCG.shadowingCoordinate ρ (K f) (j + 1) -
              L (RestartedCG.shadowingCoordinate ρ (K f) j) = RestartedCG.shadowingCoordinate ρ f j) ∧
            ∀ N ≥ N₀,
              let b := fun j : ℕ ↦ ⌊(N : ℝ) * Real.exp ((j : ℝ) * T)⌋₊
              ∀ (j : ℕ) (x : E), ‖x - γ φ‖ ≤ r →
                let m := b j
                let l := b (j + 1) - m
                (∀ i ≤ l,
                  let z := indexedComposition F m i x
                  z ∈ U ∧ ‖z - γ (Real.log (((m + i : ℕ) : ℝ) / m) + φ)‖ ≤
                    C * (‖x - γ φ‖ + (m : ℝ)⁻¹ ^ β)) ∧
                ∃ D : E →L[ℝ] E, HasFDerivAt (indexedComposition F m l) D x ∧
                  ‖D - L‖ ≤ C * (‖x - γ φ‖ + (m : ℝ)⁻¹ ^ β)

private theorem shiftIndexedComposition {E : Type} (F : ℕ → E → E) (m k : ℕ) :
    indexedComposition (fun i ↦ F (m + i)) 0 k = indexedComposition F m k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [indexedComposition, zero_add, ih]

theorem localWithRate : LocalWithRate := by
  intro E _ _ _ U G γ T F β hβ hβ1 hU hG hT hγ hODE hF
  obtain ⟨r, M, hr, hM, tube⟩ := periodicOrbitTubeBounds E U G γ T hU hG hT hγ hODE
  obtain ⟨C₀, hC₀, n₀, hn₀, hCons⟩ := hF
  let A (t : ℝ) := fderiv ℝ G (γ t)
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hA : Continuous A := by
    have hLip : LipschitzWith (⟨M ^ 2, sq_nonneg M⟩ : NNReal) A :=
      LipschitzWith.of_dist_le_mul fun s t ↦ by
        change dist (A s) (A t) ≤ M ^ 2 * dist s t
        simpa only [A, dist_eq_norm, Real.norm_eq_abs] using tube.variational_lipschitz s t
    exact hLip.continuous
  have hAper : Function.Periodic A T := fun t ↦ by dsimp [A]; rw [hγ t]
  have hABound (t : ℝ) : ‖A t‖ ≤ M :=
    tube.derivative_bound t _ (Metric.mem_closedBall_self hr.le)
  obtain ⟨ρ, B, D, J, Q, V, hρT, hρ1, hB, hD, hJ, hQ, hVar⟩ :=
    variationalWithRate E A T M (Real.exp (-T * β)) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hβ)) hA hAper hT hM hABound tube.variational_lipschitz
  have hCut : Real.exp (-T) < ρ := (Real.exp_le_exp.mpr (by nlinarith)).trans_lt hρT
  let H := T + 1
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let S := Real.exp (M * H)
  have hS : 0 < S := Real.exp_pos _
  let P := (C₀ + M ^ 2) * H
  have hP : 0 ≤ P := mul_nonneg (add_nonneg hC₀ (sq_nonneg M)) hH
  let Cs := (1 + P) * S
  have hCs : 0 < Cs := mul_pos (by linarith) hS
  let Sd := Real.exp ((M + C₀) * H)
  let Cd := ((M * B * Cs + (C₀ * B + J)) * H) * Sd + 2 * D
  let C := 1 + max (M + Cs) Cd
  have hC : 1 ≤ C := by
    have hmax : 0 ≤ max (M + Cs) Cd := (add_nonneg hM0 hCs.le).trans (le_max_left _ _)
    dsimp only [C]
    linarith
  have hMC : M + Cs ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hCdC : Cd ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hML : M ≤ C := (le_add_of_nonneg_right hCs.le).trans hMC
  let d := r / (2 * Cs)
  have hd : 0 < d := div_pos hr (by positivity)
  have hExp : 0 < Real.exp T - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hT)
  obtain ⟨nStar, htiny⟩ := tailSmall hβ hd
  obtain ⟨ng, hng⟩ := exists_nat_ge (1 / (Real.exp T - 1))
  let N₀ := max (max n₀ 2) (max nStar ng)
  have hN₀ : 2 ≤ N₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hGap : 1 ≤ (N₀ : ℝ) * (Real.exp T - 1) :=
    (div_le_iff₀ hExp).1 (hng.trans (by exact_mod_cast ((le_max_right nStar ng).trans (le_max_right (max n₀ 2) _))))
  have hγLip : LipschitzWith C.toNNReal γ := LipschitzWith.of_dist_le_mul fun s t ↦ by
    have hL := (tube.orbit_lipschitz s t).trans (mul_le_mul_of_nonneg_right hML (abs_nonneg _))
    simpa only [dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal C (zero_le_one.trans hC)] using hL
  refine ⟨N₀, ρ, d, C, Q, hN₀, hGap, hρT, hρ1, hd, hC, hQ, hγLip, ?_⟩
  intro φ hφ
  obtain ⟨hV0, hVBound, hVLip, hVstep, K, hK, hRight⟩ := hVar φ hφ
  refine ⟨V φ T, K, hK, hRight, ?_⟩
  intro N hN b j x hx m l
  let h (i : ℕ) := ((m + i : ℕ) : ℝ)⁻¹
  let τ := eulerBlockTime h
  let R := (m : ℝ)⁻¹ ^ β
  have hNGap : 1 ≤ (N : ℝ) * (Real.exp T - 1) := hGap.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hExp.le)
  obtain ⟨hmN, ⟨hinv0, hinv1⟩, _, hh, hprefix, hτH, hτT⟩ :=
    harmonicPeriodBlockEstimates N T ρ (hN₀.trans hN) hT hCut hρ1 hNGap j
  have hmN₀ : N₀ ≤ m := hN.trans hmN
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hInvR : (m : ℝ)⁻¹ ≤ R := inv_le_power hinv0 hinv1 hβ.le hβ1
  have hR0 : 0 ≤ R := Real.rpow_nonneg hinv0 _
  have hR1 : R ≤ 1 := Real.rpow_le_one hinv0 hinv1 hβ.le
  have hRd : R ≤ d := htiny m (((le_max_left nStar ng).trans (le_max_right (max n₀ 2) _)).trans hmN₀)
  let a := ‖x - γ φ‖
  have ha : 0 ≤ a := norm_nonneg _
  let dmax := (a + P * R) * S
  have hdBound : dmax ≤ Cs * (a + R) := by
    dsimp only [dmax, Cs]
    calc
      (a + P * R) * S ≤ ((1 + P) * (a + R)) * S := by
        apply mul_le_mul_of_nonneg_right _ hS.le
        nlinarith only [hR0, mul_nonneg hP ha]
      _ = _ := by ring
  have hdSmall : dmax ≤ r := hdBound.trans (by
    calc
      Cs * (a + R) ≤ Cs * (d + d) :=
        mul_le_mul_of_nonneg_left (add_le_add hx hRd) hCs.le
      _ = r := by dsimp only [d]; field_simp [hCs.ne']; ring)
  have hτIcc (i : ℕ) (hi : i ≤ l) : τ i ∈ Icc (0 : ℝ) H := by
    constructor
    · exact Finset.sum_nonneg fun k _ ↦ (hh k).1
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        (fun k _ _ ↦ (hh k).1)).trans hτH
  have hVCons (i : ℕ) (hi : i < l) :
      ‖V φ (τ (i + 1)) - (1 + h i • A (φ + τ i)) * V φ (τ i)‖ ≤ J * (h i) ^ 2 := by
    have hEq : τ (i + 1) = τ i + h i := Finset.sum_range_succ h i
    rw [hEq]
    exact hVstep (τ i) (hτIcc i hi.le) (h i) (hEq ▸ hτIcc (i + 1) hi)
  have hn₀N₀ : n₀ ≤ N₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hFCons (i : ℕ) (hi : i < l) : ContDiffOn ℝ 1 (F (m + i)) U ∧
      ∀ z ∈ Metric.closedBall (γ (φ + τ i)) r,
        ‖F (m + i) z - (z + h i • G z)‖ ≤ C₀ * (R * h i) ∧
        ‖fderiv ℝ (F (m + i)) z - (1 + h i • fderiv ℝ G z)‖ ≤ C₀ * (R * h i) := by
    have hin : n₀ ≤ m + i := (hn₀N₀.trans hmN₀).trans (Nat.le_add_right _ _)
    obtain ⟨hNdiff, hnBound⟩ := hCons (m + i) hin
    refine ⟨hNdiff, fun z hz ↦ ?_⟩
    have hE := hnBound z (tube.ball_subset _ hz)
    have hpow : h i ^ β ≤ R := Real.rpow_le_rpow (hh i).1 (hh i).2 hβ.le
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (hh i).1) hC₀
    exact ⟨hE.1.trans hmul, hE.2.trans hmul⟩
  have hsmall :
      (a + (C₀ + M ^ 2) * R * H) * Real.exp (M * H) ≤ r := by
    simpa only [dmax, P, S, mul_assoc, mul_comm, mul_left_comm] using hdSmall
  obtain ⟨hTrajectory, D₁, hD₁, hD₁err⟩ :=
    blockWithDefect E U G γ r M hU hM tube (fun i ↦ F (m + i)) (V φ)
      h l φ H R C₀ B J hH hR0 hR1 hC₀ (zero_le_one.trans hB) hJ
      (fun i _ ↦ ⟨(hh i).1, (hh i).2.trans hInvR⟩) hτH hV0 hVBound hVCons hFCons x a ha le_rfl hsmall
  have hClockD : ‖V φ (τ l) - V φ T‖ ≤ D * (2 * R) :=
    (hVLip (τ l) (hτIcc l le_rfl) T ⟨hT.le, by linarith⟩).trans
      (mul_le_mul_of_nonneg_left (hτT.trans (by gcongr)) hD)
  have hD₁err' : ‖D₁ - V φ (τ l)‖ ≤
      (M * B * dmax + (C₀ * B + J) * R) * H * Sd := by
    simpa only [dmax, P, S, Sd, mul_assoc, mul_comm, mul_left_comm] using hD₁err
  refine ⟨?_, D₁, ?_, ?_⟩
  · intro i hi
    obtain ⟨hIn, hState⟩ := hTrajectory i hi
    rw [shiftIndexedComposition] at hIn hState
    have hBound : ‖indexedComposition F m i x - γ (φ + τ i)‖ ≤ dmax := by
      simpa only [dmax, P, S, mul_assoc, mul_comm, mul_left_comm] using hState
    have hMove : ‖γ (φ + τ i) - γ (Real.log (((m + i : ℕ) : ℝ) / m) + φ)‖ ≤ M * R := by
      apply (tube.orbit_lipschitz _ _).trans
      apply mul_le_mul_of_nonneg_left _ hM0
      have htEq : φ + τ i - (Real.log (((m + i : ℕ) : ℝ) / m) + φ) =
          τ i - Real.log (((m + i : ℕ) : ℝ) / m) := by ring
      rw [htEq]
      exact (hprefix i hi).trans hInvR
    refine ⟨hIn, ?_⟩
    have hTri := norm_sub_le_norm_sub_add_norm_sub (indexedComposition F m i x) (γ (φ + τ i))
      (γ (Real.log (((m + i : ℕ) : ℝ) / m) + φ))
    calc
      _ ≤ dmax + M * R := hTri.trans (add_le_add hBound hMove)
      _ ≤ Cs * (a + R) + M * (a + R) :=
        add_le_add hdBound (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) hM0)
      _ = (M + Cs) * (a + R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMC (add_nonneg ha hR0)
  · rwa [shiftIndexedComposition] at hD₁
  · have hA₁ : 0 ≤ M * B := mul_nonneg hM0 (zero_le_one.trans hB)
    have hA₂ : 0 ≤ C₀ * B + J := add_nonneg (mul_nonneg hC₀ (zero_le_one.trans hB)) hJ
    have hRate : M * B * dmax + (C₀ * B + J) * R ≤
        (M * B * Cs + (C₀ * B + J)) * (a + R) := by
      calc
        _ ≤ M * B * (Cs * (a + R)) + (C₀ * B + J) * (a + R) :=
          add_le_add (mul_le_mul_of_nonneg_left hdBound hA₁)
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) hA₂)
        _ = _ := by ring
    calc
      ‖D₁ - V φ T‖ ≤ ‖D₁ - V φ (τ l)‖ + ‖V φ (τ l) - V φ T‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (M * B * dmax + (C₀ * B + J) * R) * H * Sd + D * (2 * R) :=
        add_le_add hD₁err' hClockD
      _ ≤ ((M * B * Cs + (C₀ * B + J)) * (a + R)) * H * Sd + D * (2 * (a + R)) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRate hH)
          (Real.exp_pos _).le) (by gcongr; exact le_add_of_nonneg_left ha)
      _ = Cd * (a + R) := by dsimp only [Cd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCdC (add_nonneg ha hR0)

end KrylovAnalysis

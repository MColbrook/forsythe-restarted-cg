module

public import Mathlib

@[expose] public section


/-!
# Scalar convergence under summable and geometric perturbations
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- A bounded real sequence converges when, after subtracting the partial
sums of a summable error, it is eventually monotone in either direction. -/
theorem bounded_tendsto_of_summable_error_and_eventually_oriented
    {alpha mainTerm eta : ℕ → ℝ}
    (hbelow : BddBelow (Set.range alpha))
    (habove : BddAbove (Set.range alpha))
    (heta : Summable eta)
    (hstep : ∀ n, alpha (n + 1) - alpha n = mainTerm n + eta n)
    (horiented : (∀ᶠ n in atTop, 0 ≤ mainTerm n) ∨
      (∀ᶠ n in atTop, mainTerm n ≤ 0)) :
    ∃ a, Tendsto alpha atTop (nhds a) := by
  let errorSum : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, eta i
  let beta : ℕ → ℝ := fun n ↦ alpha n - errorSum n
  let S : ℝ := ∑' n, |eta n|
  have hetaAbs : Summable (fun n ↦ |eta n|) := heta.abs
  have hSnonneg : 0 ≤ S := tsum_nonneg fun _ ↦ abs_nonneg _
  have herrorSum_abs (n : ℕ) : |errorSum n| ≤ S := by
    calc
      |errorSum n| ≤ ∑ i ∈ Finset.range n, |eta i| := by
        simpa [errorSum] using Finset.abs_sum_le_sum_abs eta (Finset.range n)
      _ ≤ S := hetaAbs.sum_le_tsum (Finset.range n) (fun _ _ ↦ abs_nonneg _)
  have herrorSum : Tendsto errorSum atTop (nhds (∑' n, eta n)) := by
    simpa [errorSum] using heta.hasSum.tendsto_sum_nat
  have hbeta_step (n : ℕ) : beta (n + 1) - beta n = mainTerm n := by
    have he : errorSum (n + 1) = errorSum n + eta n := by
      simp [errorSum, Finset.sum_range_succ]
    dsimp [beta]
    rw [he]
    linarith [hstep n]
  obtain ⟨lo, hlo⟩ := hbelow
  obtain ⟨hi, hhi⟩ := habove
  rcases horiented with hpos | hneg
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
    let shifted : ℕ → ℝ := fun n ↦ beta (n + N)
    have hmono : Monotone shifted := monotone_nat_of_le_succ fun n ↦ by
      have hs := hbeta_step (n + N)
      have hm := hN (n + N) (by omega)
      dsimp [shifted]
      rw [show n + 1 + N = (n + N) + 1 by omega]
      linarith
    have hshiftedAbove : BddAbove (Set.range shifted) := by
      refine ⟨hi + S, ?_⟩
      rintro x ⟨n, rfl⟩
      have ha := hhi ⟨n + N, rfl⟩
      have he := herrorSum_abs (n + N)
      dsimp [shifted, beta]
      rw [abs_le] at he
      linarith
    have hbetaLim : Tendsto shifted atTop (nhds (⨆ n, shifted n)) :=
      tendsto_atTop_ciSup hmono hshiftedAbove
    have herrorShift : Tendsto (fun n ↦ errorSum (n + N)) atTop
        (nhds (∑' n, eta n)) :=
      herrorSum.comp (tendsto_add_atTop_nat N)
    have halphaShift : Tendsto (fun n ↦ alpha (n + N)) atTop
        (nhds ((⨆ n, shifted n) + ∑' n, eta n)) := by
      convert hbetaLim.add herrorShift using 1
      ext n
      simp [shifted, beta]
    exact ⟨_, (tendsto_add_atTop_iff_nat N).mp halphaShift⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hneg
    let shifted : ℕ → ℝ := fun n ↦ beta (n + N)
    have hanti : Antitone shifted := antitone_nat_of_succ_le fun n ↦ by
      have hs := hbeta_step (n + N)
      have hm := hN (n + N) (by omega)
      dsimp [shifted]
      rw [show n + 1 + N = (n + N) + 1 by omega]
      linarith
    have hshiftedBelow : BddBelow (Set.range shifted) := by
      refine ⟨lo - S, ?_⟩
      rintro x ⟨n, rfl⟩
      have ha := hlo ⟨n + N, rfl⟩
      have he := herrorSum_abs (n + N)
      dsimp [shifted, beta]
      rw [abs_le] at he
      linarith
    have hbetaLim : Tendsto shifted atTop (nhds (⨅ n, shifted n)) :=
      tendsto_atTop_ciInf hanti hshiftedBelow
    have herrorShift : Tendsto (fun n ↦ errorSum (n + N)) atTop
        (nhds (∑' n, eta n)) :=
      herrorSum.comp (tendsto_add_atTop_nat N)
    have halphaShift : Tendsto (fun n ↦ alpha (n + N)) atTop
        (nhds ((⨅ n, shifted n) + ∑' n, eta n)) := by
      convert hbetaLim.add herrorShift using 1
      ext n
      simp [shifted, beta]
    exact ⟨_, (tendsto_add_atTop_iff_nat N).mp halphaShift⟩

/-- A solution of a scalar recurrence with eventually positive multiplier
cannot return across zero after it rises above a suitably chosen geometric
error envelope. -/
theorem eventually_pos_of_geometric_recurrence_above
    {c M xi : ℕ → ℝ} {C theta m D : ℝ} {N n : ℕ}
    (htheta : 0 ≤ theta) (hm : 0 < m) (hD : 0 ≤ D)
    (henvelope : C + D * theta < D * m)
    (hM : ∀ k, N ≤ k → m ≤ M k)
    (hxi : ∀ k, N ≤ k → |xi k| ≤ C * theta ^ k)
    (hrec : ∀ k, c (k + 1) = M k * c k + xi k)
    (hn : N ≤ n) (hc : D * theta ^ n < c n) :
    ∀ᶠ k in atTop, 0 < c k := by
  have hprop : ∀ j : ℕ, D * theta ^ (n + j) < c (n + j) := by
    intro j
    induction j with
    | zero => simpa using hc
    | succ j ih =>
        let k := n + j
        have hkN : N ≤ k := by dsimp [k]; omega
        have ih' : D * theta ^ k < c k := by simpa [k] using ih
        have hpow : 0 ≤ theta ^ k := pow_nonneg htheta _
        have hck : 0 < c k :=
          lt_of_le_of_lt (mul_nonneg hD hpow) ih'
        have hgap : 0 < D * m - C - D * theta := by linarith
        have hstrict : D * theta ^ (k + 1) < m * c k - C * theta ^ k := by
          rw [pow_succ]
          have hfirst : 0 < m * (c k - D * theta ^ k) :=
            mul_pos hm (sub_pos.mpr ih')
          have hsecond : 0 ≤ (D * m - C - D * theta) * theta ^ k :=
            mul_nonneg hgap.le hpow
          nlinarith
        have hMmul : m * c k ≤ M k * c k :=
          mul_le_mul_of_nonneg_right (hM k hkN) hck.le
        have hxiLower : -(C * theta ^ k) ≤ xi k := by
          have habs := hxi k hkN
          exact (neg_le_neg habs).trans (neg_abs_le (xi k))
        calc
          D * theta ^ (n + (j + 1)) = D * theta ^ (k + 1) := by
            congr 2 <;> omega
          _ < m * c k - C * theta ^ k := hstrict
          _ ≤ M k * c k + xi k := by linarith
          _ = c (k + 1) := (hrec k).symm
          _ = c (n + (j + 1)) := by
            congr 1 <;> omega
  refine eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩
  have hp := hprop (k - n)
  rw [Nat.add_sub_of_le hk] at hp
  exact lt_of_le_of_lt (mul_nonneg hD (pow_nonneg htheta _)) hp

/-- Orientation under exponentially summable perturbations, in the form
needed for the retracted restart-two orbit. -/
theorem orientation_under_geometric_perturbations
    {alpha c M A xi eta : ℕ → ℝ} {C theta : ℝ}
    (hC : 0 < C) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (hbelow : BddBelow (Set.range alpha))
    (habove : BddAbove (Set.range alpha))
    (hc : ∀ n, c (n + 1) = M n * c n + xi n)
    (hMlim : Tendsto M atTop (nhds 1))
    (halpha : ∀ n, alpha (n + 1) - alpha n = A n * c n + eta n)
    (herr : ∀ n, |xi n| + |eta n| ≤ C * theta ^ n)
    (hAbound : ∀ n, |A n| ≤ C)
    (hAsign : (∀ n, 0 ≤ A n) ∨ (∀ n, A n ≤ 0)) :
    ∃ a, Tendsto alpha atTop (nhds a) := by
  have hxiBound (n : ℕ) : |xi n| ≤ C * theta ^ n := by
    have := herr n
    linarith [abs_nonneg (eta n)]
  have hetaBound (n : ℕ) : |eta n| ≤ C * theta ^ n := by
    have := herr n
    linarith [abs_nonneg (xi n)]
  have hgeom : Summable (fun n : ℕ ↦ C * theta ^ n) :=
    (summable_geometric_of_lt_one htheta0 htheta1).mul_left C
  have hetaAbs : Summable (fun n ↦ |eta n|) :=
    Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) hetaBound hgeom
  have hetaSummable : Summable eta := hetaAbs.of_abs
  by_cases hcsign : (∀ᶠ n in atTop, 0 ≤ c n) ∨
      (∀ᶠ n in atTop, c n ≤ 0)
  · apply bounded_tendsto_of_summable_error_and_eventually_oriented
      hbelow habove hetaSummable halpha
    rcases hAsign with hA | hA <;> rcases hcsign with hcpos | hcneg
    · left
      filter_upwards [hcpos] with n hn
      exact mul_nonneg (hA n) hn
    · right
      filter_upwards [hcneg] with n hn
      exact mul_nonpos_of_nonneg_of_nonpos (hA n) hn
    · right
      filter_upwards [hcpos] with n hn
      exact mul_nonpos_of_nonpos_of_nonneg (hA n) hn
    · left
      filter_upwards [hcneg] with n hn
      exact mul_nonneg_of_nonpos_of_nonpos (hA n) hn
  · have hnpos : ¬ ∀ᶠ n in atTop, 0 ≤ c n := fun h ↦ hcsign (Or.inl h)
    have hnneg : ¬ ∀ᶠ n in atTop, c n ≤ 0 := fun h ↦ hcsign (Or.inr h)
    let m : ℝ := (theta + 1) / 2
    have hmpos : 0 < m := by dsimp [m]; linarith
    have htheta_m : theta < m := by dsimp [m]; linarith
    have hm_one : m < 1 := by dsimp [m]; linarith
    have hgap : 0 < m - theta := sub_pos.mpr htheta_m
    let D : ℝ := (C + 1) / (m - theta)
    have hDpos : 0 < D := by dsimp [D]; positivity
    have hDeq : D * (m - theta) = C + 1 := by
      dsimp [D]
      field_simp
    have henvelope : C + D * theta < D * m := by
      nlinarith
    have hMlate : ∀ᶠ n in atTop, m ≤ M n :=
      ((tendsto_order.1 hMlim).1 m hm_one).mono fun _ h ↦ h.le
    obtain ⟨N, hMN⟩ := eventually_atTop.mp hMlate
    have hcbound : ∀ᶠ n in atTop, |c n| ≤ D * theta ^ n := by
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [abs_le]
      constructor
      · by_contra hnot
        have hstart : D * theta ^ n < -c n := by linarith
        have hnegRec : ∀ k, -c (k + 1) = M k * (-c k) + (-xi k) := by
          intro k
          rw [hc k]
          ring
        have hnegXi : ∀ k, N ≤ k → |-xi k| ≤ C * theta ^ k := by
          intro k _
          simpa only [abs_neg] using hxiBound k
        have hevent := eventually_pos_of_geometric_recurrence_above
          (c := fun k ↦ -c k) (M := M) (xi := fun k ↦ -xi k)
          htheta0 hmpos hDpos.le henvelope hMN hnegXi hnegRec hn hstart
        apply hnneg
        exact hevent.mono fun k hk ↦ by linarith
      · by_contra hnot
        have hstart : D * theta ^ n < c n := lt_of_not_ge hnot
        have hevent := eventually_pos_of_geometric_recurrence_above
          htheta0 hmpos hDpos.le henvelope hMN
          (fun k _ ↦ hxiBound k) hc hn hstart
        apply hnpos
        exact hevent.mono fun _ hk ↦ hk.le
    let K : ℝ := C * (D + 1)
    have hKgeom : Summable (fun n : ℕ ↦ K * theta ^ n) :=
      (summable_geometric_of_lt_one htheta0 htheta1).mul_left K
    have hincBound : ∀ᶠ n in atTop,
        ‖alpha (n + 1) - alpha n‖ ≤ K * theta ^ n := by
      filter_upwards [hcbound] with n hcn
      have hAc : |A n| * |c n| ≤ C * (D * theta ^ n) :=
        mul_le_mul (hAbound n) hcn (abs_nonneg _) hC.le
      rw [halpha n, Real.norm_eq_abs]
      calc
        |A n * c n + eta n| ≤ |A n * c n| + |eta n| := abs_add_le _ _
        _ = |A n| * |c n| + |eta n| := by rw [abs_mul]
        _ ≤ C * (D * theta ^ n) + C * theta ^ n :=
          add_le_add hAc (hetaBound n)
        _ = K * theta ^ n := by simp [K]; ring
    have hinc : Summable (fun n ↦ alpha (n + 1) - alpha n) :=
      hKgeom.of_norm_bounded_eventually_nat hincBound
    have hdist : Summable (fun n ↦ dist (alpha n) (alpha (n + 1))) := by
      simpa [Real.dist_eq, abs_sub_comm] using hinc.norm
    obtain ⟨a, ha⟩ :=
      cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
    exact ⟨a, ha⟩

end

end ProofProject

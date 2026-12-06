module

public import RestartedCG.RootLimitStatement

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

theorem extremeRootDistanceLimit : ExtremeRootDistanceLimit := by
  intro d u C hd hbounded hu hC hub hratio hstep
  have hmono : Monotone d := by
    apply monotone_nat_of_le_succ
    intro j
    by_contra! hj
    let q := d (j + 1) / d j
    have hq : 0 < q := div_pos (hd _) (hd _)
    have hq1 : q < 1 := (div_lt_one (hd _)).mpr hj
    obtain ⟨ρ, hqρ, hρ1⟩ := exists_between hq1
    have hρ : 0 < ρ := hq.trans hqρ
    have hratio_mono : Antitone (fun n ↦ d (n + 1) / d n) :=
      antitone_nat_of_succ_le (fun k ↦ hratio k)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep ρ hρ1)
    let m := max j N
    have hdecrease (k : ℕ) : d (m + k + 1) ≤ q * d (m + k) := by
      have hindex : j ≤ m + k := (le_max_left j N).trans (Nat.le_add_right _ _)
      exact (div_le_iff₀ (hd _)).mp (hratio_mono hindex)
    have hincrease (k : ℕ) : ρ * u (m + k) ≤ u (m + k + 1) :=
      hN _ ((le_max_right j N).trans (Nat.le_add_right _ _))
    have hupper (k : ℕ) : d (m + k) ≤ d m * q ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          d (m + (k + 1)) ≤ q * d (m + k) := hdecrease k
          _ ≤ q * (d m * q ^ k) := mul_le_mul_of_nonneg_left ih hq.le
          _ = d m * q ^ (k + 1) := by rw [pow_succ]; ring
    have hlower (k : ℕ) : u m * ρ ^ k ≤ u (m + k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          u m * ρ ^ (k + 1) = ρ * (u m * ρ ^ k) := by rw [pow_succ]; ring
          _ ≤ ρ * u (m + k) := mul_le_mul_of_nonneg_left ih hρ.le
          _ ≤ u (m + (k + 1)) := hincrease k
    have habs (k : ℕ) : u m ≤ (C * d m) * (q / ρ) ^ k := by
      have h := (hlower k).trans ((hub _).trans (mul_le_mul_of_nonneg_left (hupper k) hC.le))
      rw [div_pow]
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (pow_pos hρ k)).mpr (by simpa [mul_assoc] using h)
    have ht := (tendsto_const_nhds (x := C * d m) (f := (atTop : Filter ℕ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq.le hρ.le)
        ((div_lt_one hρ).2 hqρ))
    have hf : Tendsto (fun k : ℕ ↦ (C * d m) * (q / ρ) ^ k) atTop (𝓝 0) := by
      simpa using ht
    have hnonpos := ge_of_tendsto hf (Eventually.of_forall habs)
    exact (hu m).not_ge hnonpos
  refine ⟨hmono, ⨆ n, d n, ?_, tendsto_atTop_ciSup hmono hbounded⟩
  exact (hd 0).trans_le (le_ciSup hbounded 0)

end ForsytheCG

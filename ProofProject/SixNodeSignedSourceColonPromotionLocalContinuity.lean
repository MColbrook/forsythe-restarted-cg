module

public import ProofProject.SixNodeSignedSourceColonPromotion
public import ProofProject.SmoothHadamardLocalContinuity

@[expose] public section


/-!
# Locally continuous signed-colon promotion

This is the neighbourhood-regular version of the reflection and recovery
step in the endpoint factorization. It differs from the pointwise constructor only in
retaining enough regularity to glue its coefficients on an open cover.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Reflection upgrades a local `(y,z)` representation to `(y²,z)`, and
recovery replaces `y²` by the endpoint gap.  With one positive derivative
of regularity retained in the non-Hadamard coefficients, both resulting
coefficients are continuous at every point of some neighbourhood. -/
theorem exists_locallyContinuous_even_span_pair_recovery_promotion
    {p₀ : P} {b z a c d u : P × ℝ → ℝ}
    (ha : ContDiffAt ℝ 2 a (p₀, 0))
    (hc : ContDiffAt ℝ 1 c (p₀, 0))
    (hu : ContDiffAt ℝ 1 u (p₀, 0))
    (hmem : ∀ᶠ p in nhds (p₀, 0),
      b p = p.2 * a p + z p * c p)
    (hbeven :
      (fun p : P × ℝ ↦ b (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] b)
    (hzeven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0),
      p.2 ^ 2 = u p * d p) :
    ∃ C B : P × ℝ → ℝ,
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt C p) ∧
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt B p) ∧
      ∀ᶠ p in nhds (p₀, 0),
        b p = z p * C p + d p * B p := by
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  let evenRemainder : P × ℝ → ℝ := fun p ↦
    p.2 * (a p - a (reflect p))
  have hreflect : ContDiff ℝ 2 reflect := by
    dsimp [reflect]
    fun_prop
  have hreflect₀ : reflect (p₀, 0) = (p₀, 0) := by
    simp [reflect]
  have haReflect : ContDiffAt ℝ 2 (fun p ↦ a (reflect p)) (p₀, 0) := by
    have ha' : ContDiffAt ℝ 2 a (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using ha
    exact ha'.comp (p₀, 0) hreflect.contDiffAt
  have hevenRemainderSmooth :
      ContDiffAt ℝ 2 evenRemainder (p₀, 0) := by
    have hy : ContDiffAt ℝ 2 (fun p : P × ℝ ↦ p.2) (p₀, 0) := by
      fun_prop
    exact hy.mul (ha.sub haReflect)
  have hevenRemainderFace : ∀ᶠ p in nhds p₀,
      evenRemainder (p, 0) = 0 := by
    filter_upwards [] with p
    simp [evenRemainder]
  have hevenRemainderEven :
      (fun p : P × ℝ ↦ evenRemainder (p.1, -p.2))
        =ᶠ[nhds (p₀, 0)] evenRemainder := by
    filter_upwards [] with p
    simp [evenRemainder, reflect]
    ring
  obtain ⟨B₀, hB₀Continuous, hfactor⟩ :=
    exists_continuous_sq_factor_last_of_even_face
      hevenRemainderSmooth hevenRemainderFace hevenRemainderEven
  let C : P × ℝ → ℝ := fun p ↦
    (c p + c (reflect p)) / 2
  let B : P × ℝ → ℝ := fun p ↦ u p * (B₀ p / 2)
  have hcReflect : ContDiffAt ℝ 1 (fun p ↦ c (reflect p)) (p₀, 0) := by
    have hc' : ContDiffAt ℝ 1 c (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using hc
    exact hc'.comp (p₀, 0) (hreflect.contDiffAt.of_le (by norm_num))
  have hCAt : ContDiffAt ℝ 1 C (p₀, 0) := by
    exact (hc.add hcReflect).div_const 2
  have hCLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt C p := by
    filter_upwards [hCAt.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have huLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt u p := by
    filter_upwards [hu.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hBLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt B p := by
    filter_upwards [huLocal] with p hup
    exact hup.mul (hB₀Continuous.continuousAt.div_const 2)
  refine ⟨C, B, hCLocal, hBLocal, ?_⟩
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    have hcReflectAt : ContinuousAt reflect (p₀, 0) :=
      hreflect.continuous.continuousAt
    simpa only [hreflect₀] using hcReflectAt.tendsto
  have hmemReflect := hreflectT.eventually hmem
  filter_upwards [hmem, hmemReflect, hbeven, hzeven, hfactor,
      hrecovery] with p hp hpReflect hbEven hzEven hpFactor hrecover
  have hpReflect' :
      b p = -p.2 * a (reflect p) + z p * c (reflect p) := by
    rw [show reflect p = (p.1, -p.2) by rfl] at hpReflect
    rw [hbEven, hzEven] at hpReflect
    simpa using hpReflect
  have hpFactor' : evenRemainder p = p.2 ^ 2 * B₀ p := by
    simpa [smul_eq_mul] using hpFactor
  calc
    b p = ((p.2 * a p + z p * c p) +
          (-p.2 * a (reflect p) + z p * c (reflect p))) / 2 := by
      linarith [hp, hpReflect']
    _ = z p * C p + evenRemainder p / 2 := by
      simp only [C, evenRemainder]
      ring
    _ = z p * C p + p.2 ^ 2 * (B₀ p / 2) := by
      rw [hpFactor']
      ring
    _ = z p * C p + d p * B p := by
      rw [hrecover]
      simp only [B]
      ring

/-- Complete post-outer-square promotion with neighbourhood continuity of
both produced coefficients. -/
theorem exists_locallyContinuous_primary_colon_promotion_after_outer_square
    {p₀ : P} {q z s L b a c d u : P × ℝ → ℝ}
    (hL : ContDiffAt ℝ 1 L (p₀, 0))
    (hs : ContDiffAt ℝ 1 s (p₀, 0))
    (ha : ContDiffAt ℝ 2 a (p₀, 0))
    (hc : ContDiffAt ℝ 1 c (p₀, 0))
    (hu : ContDiffAt ℝ 1 u (p₀, 0))
    (hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * L p + s p ^ 2 * b p)
    (hcolon : ∀ᶠ p in nhds (p₀, 0),
      b p = p.2 * a p + z p * c p)
    (hbeven :
      (fun p : P × ℝ ↦ b (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] b)
    (hzeven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0),
      p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt A p) ∧
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt B p) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  obtain ⟨C, B, hCLocal, hBLocal, hb⟩ :=
    exists_locallyContinuous_even_span_pair_recovery_promotion
      ha hc hu hcolon hbeven hzeven hrecovery
  let A : P × ℝ → ℝ := fun p ↦ L p + s p ^ 2 * C p
  have hLLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt L p := by
    filter_upwards [hL.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hsLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt s p := by
    filter_upwards [hs.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hALocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt A p := by
    filter_upwards [hLLocal, hsLocal, hCLocal] with p hLp hsp hCp
    exact hLp.add ((hsp.pow 2).mul hCp)
  refine ⟨A, B, hALocal, hBLocal, ?_⟩
  filter_upwards [hjet, hb] with p hpJet hpB
  rw [hpJet, hpB]
  dsimp [A]
  ring

/-- Analytic local-ring form of the preceding construction, preserving the
primary coefficient at the zero section. This is the neighbourhood-
regular replacement for the pointwise promotion consumed by the root-outer adapter. -/
theorem
    exists_locallyContinuous_primary_promotion_of_analytic_face_colon_of_even_jet_with_base
    {p₀ : P} {q z s L b d u : P × ℝ → ℝ}
    (hL : AnalyticAt ℝ L (p₀, 0))
    (hs : AnalyticAt ℝ s (p₀, 0))
    (hu : AnalyticAt ℝ u (p₀, 0))
    (hb : AnalyticAt ℝ b (p₀, 0))
    (hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * L p + s p ^ 2 * b p)
    (hcolon : AnalyticPairColonCancellationAt s
      (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hface : AnalyticPairIdealMembershipAt
      (s ^ 2 * b) (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hqEven : (fun p : P × ℝ ↦ q (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] q)
    (hzEven : (fun p : P × ℝ ↦ z (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] z)
    (hsEven : (fun p : P × ℝ ↦ s (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] s)
    (hs₀ : s (p₀, 0) = 0)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0), p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt A p) ∧
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt B p) ∧
      A (p₀, 0) = L (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  have hreflect : AnalyticAt ℝ reflect (p₀, 0) := by
    dsimp [reflect]
    exact analyticAt_fst.prod analyticAt_snd.neg
  have hreflect₀ : reflect (p₀, 0) = (p₀, 0) := by
    simp [reflect]
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    have hc : ContinuousAt reflect (p₀, 0) := hreflect.continuousAt
    simpa only [hreflect₀] using hc.tendsto
  let Lsym : P × ℝ → ℝ := fun p ↦
    (L p + L (reflect p)) / 2
  let bsym : P × ℝ → ℝ := fun p ↦
    (b p + b (reflect p)) / 2
  have hLReflect : AnalyticAt ℝ (fun p ↦ L (reflect p)) (p₀, 0) := by
    have hL' : AnalyticAt ℝ L (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using hL
    exact hL'.comp hreflect
  have hbReflect : AnalyticAt ℝ (fun p ↦ b (reflect p)) (p₀, 0) := by
    have hb' : AnalyticAt ℝ b (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using hb
    exact hb'.comp hreflect
  have hLsym : AnalyticAt ℝ Lsym (p₀, 0) :=
    (hL.add hLReflect).div_const
  have hbsym : AnalyticAt ℝ bsym (p₀, 0) :=
    (hb.add hbReflect).div_const
  have hLsym₀ : Lsym (p₀, 0) = L (p₀, 0) := by
    simp [Lsym, reflect]
  have hjetReflect := hreflectT.eventually hjet
  have hjetSym : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * Lsym p + s p ^ 2 * bsym p := by
    filter_upwards [hjet, hjetReflect, hqEven, hzEven, hsEven] with
        p hp hpReflect hqE hzE hsE
    calc
      q p = (q p + q (reflect p)) / 2 := by rw [hqE]; ring
      _ = ((z p * L p + s p ^ 2 * b p) +
          (z (reflect p) * L (reflect p) +
            s (reflect p) ^ 2 * b (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = z p * Lsym p + s p ^ 2 * bsym p := by
        rw [hzE, hsE]
        dsimp only [Lsym, bsym]
        ring
  rcases hface with ⟨a, c, ha, hc, hmem⟩
  let asym : P × ℝ → ℝ := fun p ↦
    (a p - a (reflect p)) / 2
  let csym : P × ℝ → ℝ := fun p ↦
    (c p + c (reflect p)) / 2
  have haReflect : AnalyticAt ℝ (fun p ↦ a (reflect p)) (p₀, 0) := by
    have ha' : AnalyticAt ℝ a (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using ha
    exact ha'.comp hreflect
  have hcReflect : AnalyticAt ℝ (fun p ↦ c (reflect p)) (p₀, 0) := by
    have hc' : AnalyticAt ℝ c (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using hc
    exact hc'.comp hreflect
  have hasym : AnalyticAt ℝ asym (p₀, 0) :=
    (ha.sub haReflect).div_const
  have hcsym : AnalyticAt ℝ csym (p₀, 0) :=
    (hc.add hcReflect).div_const
  have hmemReflect := hreflectT.eventually hmem
  have hfaceSym : AnalyticPairIdealMembershipAt
      (s ^ 2 * bsym) (fun p : P × ℝ ↦ p.2) z (p₀, 0) := by
    refine ⟨asym, csym, hasym, hcsym, ?_⟩
    filter_upwards [hmem, hmemReflect, hzEven, hsEven] with
        p hp hpReflect hzE hsE
    change s p ^ 2 * b p = p.2 * a p + z p * c p at hp
    change s (reflect p) ^ 2 * b (reflect p) =
      (reflect p).2 * a (reflect p) + z (reflect p) * c (reflect p)
        at hpReflect
    calc
      s p ^ 2 * bsym p =
          (s p ^ 2 * b p + s (reflect p) ^ 2 * b (reflect p)) / 2 := by
        rw [hsE]
        dsimp only [bsym]
        ring
      _ = ((p.2 * a p + z p * c p) +
          ((reflect p).2 * a (reflect p) +
            z (reflect p) * c (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = p.2 * asym p + z p * csym p := by
        rw [hzE]
        dsimp only [asym, csym, reflect]
        ring
  have hbsymEven :
      (fun p : P × ℝ ↦ bsym (p.1, -p.2))
        =ᶠ[nhds (p₀, 0)] bsym := by
    filter_upwards [] with p
    dsimp [bsym, reflect]
    ring
  have hbsymMem := hcolon bsym hbsym hfaceSym
  rcases hbsymMem with ⟨a', c', ha', hc', hmem'⟩
  have ha'Two : ContDiffAt ℝ 2 a' (p₀, 0) := ha'.contDiffAt
  have hc'One : ContDiffAt ℝ 1 c' (p₀, 0) := hc'.contDiffAt
  have huOne : ContDiffAt ℝ 1 u (p₀, 0) := hu.contDiffAt
  obtain ⟨C, B, hCLocal, hBLocal, hbPromoted⟩ :=
    exists_locallyContinuous_even_span_pair_recovery_promotion
      ha'Two hc'One huOne hmem' hbsymEven hzEven hrecovery
  let A : P × ℝ → ℝ := fun p ↦ Lsym p + s p ^ 2 * C p
  have hLsymOne : ContDiffAt ℝ 1 Lsym (p₀, 0) := hLsym.contDiffAt
  have hLsymLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt Lsym p := by
    filter_upwards [hLsymOne.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hsOne : ContDiffAt ℝ 1 s (p₀, 0) := hs.contDiffAt
  have hsLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt s p := by
    filter_upwards [hsOne.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hALocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt A p := by
    filter_upwards [hLsymLocal, hsLocal, hCLocal] with p hLp hsp hCp
    exact hLp.add ((hsp.pow 2).mul hCp)
  have hA₀ : A (p₀, 0) = L (p₀, 0) := by
    simp [A, hLsym₀, hs₀]
  refine ⟨A, B, hALocal, hBLocal, hA₀, ?_⟩
  filter_upwards [hjetSym, hbPromoted] with p hpJet hpB
  rw [hpJet, hpB]
  dsimp only [A]
  ring

/-- The preceding analytic-face promotion, retaining its value on the whole
common-zero sheet.  The additional conclusion follows from the explicit
symmetrized primary coefficient used in the construction when the original
primary coefficient is even in the signed amplitude. -/
theorem
    exists_locallyContinuous_primary_promotion_of_analytic_face_colon_of_even_jet_with_fixed
    {p₀ : P} {q z s L b d u : P × ℝ → ℝ}
    (hL : AnalyticAt ℝ L (p₀, 0))
    (hs : AnalyticAt ℝ s (p₀, 0))
    (hu : AnalyticAt ℝ u (p₀, 0))
    (hb : AnalyticAt ℝ b (p₀, 0))
    (hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * L p + s p ^ 2 * b p)
    (hcolon : AnalyticPairColonCancellationAt s
      (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hface : AnalyticPairIdealMembershipAt
      (s ^ 2 * b) (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hqEven : (fun p : P × ℝ ↦ q (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] q)
    (hzEven : (fun p : P × ℝ ↦ z (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] z)
    (hsEven : (fun p : P × ℝ ↦ s (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] s)
    (hLEven : ∀ᶠ p in nhds (p₀, 0),
      z p = 0 → s p = 0 → L (p.1, -p.2) = L p)
    (hs₀ : s (p₀, 0) = 0)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0), p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt A p) ∧
      (∀ᶠ p in nhds (p₀, 0), ContinuousAt B p) ∧
      A (p₀, 0) = L (p₀, 0) ∧
      (∀ᶠ p in nhds (p₀, 0),
        z p = 0 → s p = 0 → A p = L p) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  have hreflect : AnalyticAt ℝ reflect (p₀, 0) := by
    dsimp [reflect]
    exact analyticAt_fst.prod analyticAt_snd.neg
  have hreflect₀ : reflect (p₀, 0) = (p₀, 0) := by
    simp [reflect]
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    have hc : ContinuousAt reflect (p₀, 0) := hreflect.continuousAt
    simpa only [hreflect₀] using hc.tendsto
  let Lsym : P × ℝ → ℝ := fun p ↦
    (L p + L (reflect p)) / 2
  let bsym : P × ℝ → ℝ := fun p ↦
    (b p + b (reflect p)) / 2
  have hLReflect : AnalyticAt ℝ (fun p ↦ L (reflect p)) (p₀, 0) := by
    have hL' : AnalyticAt ℝ L (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using hL
    exact hL'.comp hreflect
  have hbReflect : AnalyticAt ℝ (fun p ↦ b (reflect p)) (p₀, 0) := by
    have hb' : AnalyticAt ℝ b (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using hb
    exact hb'.comp hreflect
  have hLsym : AnalyticAt ℝ Lsym (p₀, 0) :=
    (hL.add hLReflect).div_const
  have hbsym : AnalyticAt ℝ bsym (p₀, 0) :=
    (hb.add hbReflect).div_const
  have hLsym₀ : Lsym (p₀, 0) = L (p₀, 0) := by
    simp [Lsym, reflect]
  have hjetReflect := hreflectT.eventually hjet
  have hjetSym : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * Lsym p + s p ^ 2 * bsym p := by
    filter_upwards [hjet, hjetReflect, hqEven, hzEven, hsEven] with
        p hp hpReflect hqE hzE hsE
    calc
      q p = (q p + q (reflect p)) / 2 := by rw [hqE]; ring
      _ = ((z p * L p + s p ^ 2 * b p) +
          (z (reflect p) * L (reflect p) +
            s (reflect p) ^ 2 * b (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = z p * Lsym p + s p ^ 2 * bsym p := by
        rw [hzE, hsE]
        dsimp only [Lsym, bsym]
        ring
  rcases hface with ⟨a, c, ha, hc, hmem⟩
  let asym : P × ℝ → ℝ := fun p ↦
    (a p - a (reflect p)) / 2
  let csym : P × ℝ → ℝ := fun p ↦
    (c p + c (reflect p)) / 2
  have haReflect : AnalyticAt ℝ (fun p ↦ a (reflect p)) (p₀, 0) := by
    have ha' : AnalyticAt ℝ a (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using ha
    exact ha'.comp hreflect
  have hcReflect : AnalyticAt ℝ (fun p ↦ c (reflect p)) (p₀, 0) := by
    have hc' : AnalyticAt ℝ c (reflect (p₀, 0)) := by
      simpa only [hreflect₀] using hc
    exact hc'.comp hreflect
  have hasym : AnalyticAt ℝ asym (p₀, 0) :=
    (ha.sub haReflect).div_const
  have hcsym : AnalyticAt ℝ csym (p₀, 0) :=
    (hc.add hcReflect).div_const
  have hmemReflect := hreflectT.eventually hmem
  have hfaceSym : AnalyticPairIdealMembershipAt
      (s ^ 2 * bsym) (fun p : P × ℝ ↦ p.2) z (p₀, 0) := by
    refine ⟨asym, csym, hasym, hcsym, ?_⟩
    filter_upwards [hmem, hmemReflect, hzEven, hsEven] with
        p hp hpReflect hzE hsE
    change s p ^ 2 * b p = p.2 * a p + z p * c p at hp
    change s (reflect p) ^ 2 * b (reflect p) =
      (reflect p).2 * a (reflect p) + z (reflect p) * c (reflect p)
        at hpReflect
    calc
      s p ^ 2 * bsym p =
          (s p ^ 2 * b p + s (reflect p) ^ 2 * b (reflect p)) / 2 := by
        rw [hsE]
        dsimp only [bsym]
        ring
      _ = ((p.2 * a p + z p * c p) +
          ((reflect p).2 * a (reflect p) +
            z (reflect p) * c (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = p.2 * asym p + z p * csym p := by
        rw [hzE]
        dsimp only [asym, csym, reflect]
        ring
  have hbsymEven :
      (fun p : P × ℝ ↦ bsym (p.1, -p.2))
        =ᶠ[nhds (p₀, 0)] bsym := by
    filter_upwards [] with p
    dsimp [bsym, reflect]
    ring
  have hbsymMem := hcolon bsym hbsym hfaceSym
  rcases hbsymMem with ⟨a', c', ha', hc', hmem'⟩
  have ha'Two : ContDiffAt ℝ 2 a' (p₀, 0) := ha'.contDiffAt
  have hc'One : ContDiffAt ℝ 1 c' (p₀, 0) := hc'.contDiffAt
  have huOne : ContDiffAt ℝ 1 u (p₀, 0) := hu.contDiffAt
  obtain ⟨C, B, hCLocal, hBLocal, hbPromoted⟩ :=
    exists_locallyContinuous_even_span_pair_recovery_promotion
      ha'Two hc'One huOne hmem' hbsymEven hzEven hrecovery
  let A : P × ℝ → ℝ := fun p ↦ Lsym p + s p ^ 2 * C p
  have hLsymOne : ContDiffAt ℝ 1 Lsym (p₀, 0) := hLsym.contDiffAt
  have hLsymLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt Lsym p := by
    filter_upwards [hLsymOne.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hsOne : ContDiffAt ℝ 1 s (p₀, 0) := hs.contDiffAt
  have hsLocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt s p := by
    filter_upwards [hsOne.eventually (by norm_num)] with p hp
    exact hp.continuousAt
  have hALocal : ∀ᶠ p in nhds (p₀, 0), ContinuousAt A p := by
    filter_upwards [hLsymLocal, hsLocal, hCLocal] with p hLp hsp hCp
    exact hLp.add ((hsp.pow 2).mul hCp)
  have hA₀ : A (p₀, 0) = L (p₀, 0) := by
    simp [A, hLsym₀, hs₀]
  have hAfixed : ∀ᶠ p in nhds (p₀, 0),
      z p = 0 → s p = 0 → A p = L p := by
    filter_upwards [hLEven] with p hLE
    intro hzP hsP
    simp only [A, Lsym, hsP, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_mul, add_zero]
    change (L p + L (p.1, -p.2)) / 2 = L p
    rw [hLE hzP hsP]
    ring
  refine ⟨A, B, hALocal, hBLocal, hA₀, hAfixed, ?_⟩
  filter_upwards [hjetSym, hbPromoted] with p hpJet hpB
  rw [hpJet, hpB]
  dsimp only [A]
  ring

end

end ProofProject

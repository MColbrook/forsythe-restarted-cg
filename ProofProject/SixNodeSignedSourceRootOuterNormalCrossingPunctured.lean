module

public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnNormalCrossing

@[expose] public section


/-!
# Punctured-amplitude continuation on a horizontal normal crossing

In the quadratic-gcd chart the two signed endpoint amplitudes are coordinate slots. Hence a value-and-first-jet identity proved where both
amplitudes are nonzero extends, by continuity, to the whole common zero set
of the two intrinsic normals. This is the small topological bridge needed
to pass the positive-sheet calculation of the root quotient through
the collision axes.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 4000000

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a horizontal normal-crossing chart with scalar passive coordinate,
the points on the common zero set at which both amplitude coordinates are
nonzero are dense in each crossing axis.  Consequently a `C²` value-and-full
first-jet identity on that punctured locus extends to the complete local
common zero set. -/
theorem HorizontalNormalCrossingChartData.eventually_corner_jet_of_punctured_amplitudes
    {f primary opposite horizontal : E → ℝ} {x₀ : E}
    (d : HorizontalNormalCrossingChartData
      (P := ℝ) primary opposite horizontal x₀)
    (hf : ContDiffAt ℝ 2 f x₀)
    (hpunctured : ∀ᶠ x in nhds x₀,
      primary x = 0 → opposite x = 0 →
      (d.chart x).1.1.1.1 ≠ 0 → (d.chart x).1.1.1.2 ≠ 0 →
        f x = 0 ∧ fderiv ℝ f x = 0) :
    ∀ᶠ x in nhds x₀, primary x = 0 → opposite x = 0 →
      f x = 0 ∧ fderiv ℝ f x = 0 := by
  let Coord := (((ℝ × ℝ) × ℝ) × ℝ) × ℝ
  let Axis := (ℝ × ℝ) × ℝ
  have height : (8 : WithTop ℕ∞) ≠ 0 := by norm_num
  let inverse : Coord → E :=
    d.chart_contDiffAt.localInverse d.chart_hasFDerivAt height
  have hinverse₀ : inverse 0 = x₀ := by
    have h := d.chart_contDiffAt.localInverse_apply_image
      d.chart_hasFDerivAt height
    rw [d.chart_base] at h
    exact h
  have hinverseSmooth : ContDiffAt ℝ 2 inverse 0 := by
    have h := d.chart_contDiffAt.to_localInverse
      d.chart_hasFDerivAt height
    rw [d.chart_base] at h
    exact h.of_le (by norm_num)
  have hstrict :=
    d.chart_contDiffAt.hasStrictFDerivAt' d.chart_hasFDerivAt height
  have hright : ∀ᶠ q in nhds 0, d.chart (inverse q) = q := by
    have h := hstrict.eventually_right_inverse
    rw [d.chart_base] at h
    simpa only [inverse, ContDiffAt.localInverse] using h
  have hleft : ∀ᶠ x in nhds x₀, inverse (d.chart x) = x := by
    simpa only [inverse, ContDiffAt.localInverse] using
      hstrict.eventually_left_inverse
  have hinverseT : Tendsto inverse (nhds 0) (nhds x₀) := by
    simpa only [hinverse₀] using hinverseSmooth.continuousAt.tendsto
  have hprimaryInv := hinverseT.eventually d.primary_eq
  have hoppositeInv := hinverseT.eventually d.opposite_eq
  have hpuncturedInv := hinverseT.eventually hpunctured
  have hunitNe : ∀ᶠ x in nhds x₀, d.unit x ≠ 0 :=
    d.unit_contDiffAt.continuousAt.tendsto.eventually
      (eventually_ne_nhds d.unit_ne)
  have hunitInv := hinverseT.eventually hunitNe
  have hfAround : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 2 f x :=
    hf.eventually (by simp)
  have hfInv := hinverseT.eventually hfAround
  have hinverseAround : ∀ᶠ q in nhds 0, ContDiffAt ℝ 1 inverse q :=
    (hinverseSmooth.of_le (by norm_num)).eventually (by simp)
  let G : Coord → ℝ × (E →L[ℝ] ℝ) := fun q ↦
    (f (inverse q), fderiv ℝ f (inverse q))
  have hGContinuous : ∀ᶠ q in nhds 0, ContinuousAt G q := by
    filter_upwards [hfInv, hinverseAround] with q hfq hiq
    have hval : ContinuousAt (fun r : Coord ↦ f (inverse r)) q :=
      hfq.continuousAt.comp hiq.continuousAt
    have hjet : ContinuousAt
        (fun r : Coord ↦ fderiv ℝ f (inverse r)) q :=
      (hfq.continuousAt_fderiv (by norm_num)).comp hiq.continuousAt
    exact hval.prodMk hjet
  have hall : ∀ᶠ q in nhds 0,
      d.chart (inverse q) = q ∧
      primary (inverse q) = (d.chart (inverse q)).2 ∧
      opposite (inverse q) =
        d.unit (inverse q) *
            ((d.chart (inverse q)).1.1.2 *
              (d.chart (inverse q)).1.2) +
          primary (inverse q) * d.shear (inverse q) ∧
      (primary (inverse q) = 0 → opposite (inverse q) = 0 →
        (d.chart (inverse q)).1.1.1.1 ≠ 0 →
        (d.chart (inverse q)).1.1.1.2 ≠ 0 →
          f (inverse q) = 0 ∧ fderiv ℝ f (inverse q) = 0) ∧
      d.unit (inverse q) ≠ 0 ∧ ContinuousAt G q := by
    filter_upwards [hright, hprimaryInv, hoppositeInv, hpuncturedInv,
      hunitInv, hGContinuous] with q hr hp ho hj hu hc
    exact ⟨hr, hp, ho, hj, hu, hc⟩
  rcases mem_nhds_iff.1 hall with ⟨U, hUsub, hUopen, hzeroU⟩
  let D : Set Axis := (({0}ᶜ ×ˢ {0}ᶜ) ×ˢ Set.univ)
  have hD : Dense D := by
    exact ((dense_compl_singleton (0 : ℝ)).prod
      (dense_compl_singleton (0 : ℝ))).prod dense_univ

  -- The `v = z = 0` crossing axis.
  let sliceU : Axis → Coord := fun a ↦
    ((((a.1.1, a.1.2), a.2), 0), 0)
  have hsliceU : Continuous sliceU := by
    dsimp [sliceU]
    fun_prop
  let UU : Set Axis := sliceU ⁻¹' U
  have hUUopen : IsOpen UU := hUopen.preimage hsliceU
  have hGUContinuous : ContinuousOn (fun a ↦ G (sliceU a)) UU := by
    intro a ha
    exact (hUsub ha).2.2.2.2.2.comp hsliceU.continuousAt
      |>.continuousWithinAt
  have hGUZeroDense : Set.EqOn (fun a ↦ G (sliceU a))
      (fun _ ↦ (0 : ℝ × (E →L[ℝ] ℝ))) (UU ∩ D) := by
    intro a ha
    obtain ⟨hr, hp, ho, hj, -, -⟩ := hUsub ha.1
    have hpzero : primary (inverse (sliceU a)) = 0 := by
      rw [hp, hr]
    have hozero : opposite (inverse (sliceU a)) = 0 := by
      rw [ho, hr, hpzero]
      simp [sliceU]
    have ha₁ : a.1.1 ≠ 0 := by
      simpa [D] using ha.2.1.1
    have ha₂ : a.1.2 ≠ 0 := by
      simpa [D] using ha.2.1.2
    have hjzero := hj hpzero hozero
      (by rw [hr]; simpa [sliceU] using ha₁)
      (by rw [hr]; simpa [sliceU] using ha₂)
    change (f (inverse (sliceU a)), fderiv ℝ f (inverse (sliceU a))) = 0
    exact Prod.ext hjzero.1 hjzero.2
  have hGUZero : Set.EqOn (fun a ↦ G (sliceU a))
      (fun _ ↦ (0 : ℝ × (E →L[ℝ] ℝ))) UU :=
    hGUZeroDense.of_subset_closure hGUContinuous continuousOn_const
      inter_subset_left (hD.open_subset_closure_inter hUUopen)

  -- The reflected `u = z = 0` crossing axis.
  let sliceV : Axis → Coord := fun a ↦
    ((((a.1.1, a.1.2), 0), a.2), 0)
  have hsliceV : Continuous sliceV := by
    dsimp [sliceV]
    fun_prop
  let UV : Set Axis := sliceV ⁻¹' U
  have hUVopen : IsOpen UV := hUopen.preimage hsliceV
  have hGVContinuous : ContinuousOn (fun a ↦ G (sliceV a)) UV := by
    intro a ha
    exact (hUsub ha).2.2.2.2.2.comp hsliceV.continuousAt
      |>.continuousWithinAt
  have hGVZeroDense : Set.EqOn (fun a ↦ G (sliceV a))
      (fun _ ↦ (0 : ℝ × (E →L[ℝ] ℝ))) (UV ∩ D) := by
    intro a ha
    obtain ⟨hr, hp, ho, hj, -, -⟩ := hUsub ha.1
    have hpzero : primary (inverse (sliceV a)) = 0 := by
      rw [hp, hr]
    have hozero : opposite (inverse (sliceV a)) = 0 := by
      rw [ho, hr, hpzero]
      simp [sliceV]
    have ha₁ : a.1.1 ≠ 0 := by
      simpa [D] using ha.2.1.1
    have ha₂ : a.1.2 ≠ 0 := by
      simpa [D] using ha.2.1.2
    have hjzero := hj hpzero hozero
      (by rw [hr]; simpa [sliceV] using ha₁)
      (by rw [hr]; simpa [sliceV] using ha₂)
    change (f (inverse (sliceV a)), fderiv ℝ f (inverse (sliceV a))) = 0
    exact Prod.ext hjzero.1 hjzero.2
  have hGVZero : Set.EqOn (fun a ↦ G (sliceV a))
      (fun _ ↦ (0 : ℝ × (E →L[ℝ] ℝ))) UV :=
    hGVZeroDense.of_subset_closure hGVContinuous continuousOn_const
      inter_subset_left (hD.open_subset_closure_inter hUVopen)

  have hchartT : Tendsto d.chart (nhds x₀) (nhds 0) := by
    simpa only [d.chart_base] using d.chart_contDiffAt.continuousAt.tendsto
  have hchartU : ∀ᶠ x in nhds x₀, d.chart x ∈ U :=
    hchartT.eventually (hUopen.mem_nhds hzeroU)
  filter_upwards [hleft, d.primary_eq, d.opposite_eq, hunitNe, hchartU] with
      x hix hp ho hu hxU
  intro hpzero hozero
  have hz : (d.chart x).2 = 0 := by
    rw [← hp]
    exact hpzero
  have huv : (d.chart x).1.1.2 * (d.chart x).1.2 = 0 := by
    have hraw : d.unit x *
        ((d.chart x).1.1.2 * (d.chart x).1.2) = 0 := by
      calc
        d.unit x * ((d.chart x).1.1.2 * (d.chart x).1.2) =
            d.unit x * ((d.chart x).1.1.2 * (d.chart x).1.2) +
              primary x * d.shear x := by rw [hpzero]; ring
        _ = opposite x := ho.symm
        _ = 0 := hozero
    exact (mul_eq_zero.mp hraw).resolve_left hu
  rcases mul_eq_zero.mp huv with huAxis | hvAxis
  · let a : Axis :=
      (((d.chart x).1.1.1.1, (d.chart x).1.1.1.2),
        (d.chart x).1.2)
    have hslice : sliceV a = d.chart x := by
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext <;> rfl
          · simpa [sliceV, a] using huAxis.symm
        · rfl
      · simpa [sliceV, a] using hz.symm
    have haUV : a ∈ UV := by
      change sliceV a ∈ U
      rw [hslice]
      exact hxU
    have hzero := hGVZero haUV
    have hpair : G (d.chart x) = 0 := by
      rw [← hslice]
      exact hzero
    have hval := congrArg Prod.fst hpair
    have hjet := congrArg Prod.snd hpair
    constructor
    · simpa [G, hix] using hval
    · simpa [G, hix] using hjet
  · let a : Axis :=
      (((d.chart x).1.1.1.1, (d.chart x).1.1.1.2),
        (d.chart x).1.1.2)
    have hslice : sliceU a = d.chart x := by
      apply Prod.ext
      · apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext <;> rfl
          · rfl
        · simpa [sliceU, a] using hvAxis.symm
      · simpa [sliceU, a] using hz.symm
    have haUU : a ∈ UU := by
      change sliceU a ∈ U
      rw [hslice]
      exact hxU
    have hzero := hGUZero haUU
    have hpair : G (d.chart x) = 0 := by
      rw [← hslice]
      exact hzero
    have hval := congrArg Prod.fst hpair
    have hjet := congrArg Prod.snd hpair
    constructor
    · simpa [G, hix] using hval
    · simpa [G, hix] using hjet

end

end ProofProject

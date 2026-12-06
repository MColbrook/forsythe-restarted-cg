module

public import ProofProject.AnalyticLocalRingColon

@[expose] public section


/-!
# Colon regularity after an invertible two-generator change

The cancellation does not intrinsically require a minimal-prime
calculation. If `g, h` is a regular pair after imposing the horizontal
coordinate `y`, then every invertible two-by-two change

`z = a*g + b*h`, `s = c*g + d*h`

has `s` regular modulo `(y,z)`. This is the elementary syzygy argument
behind the reduced-component formulation.
-/

namespace ProofProject

noncomputable section

/-- An invertible change of a regular pair preserves the colon cancellation
needed for the second generator.  The determinant is supplied together with
an explicit inverse, which is the convenient germ-ring form of being a unit.
-/
theorem isSMulRegular_quotient_span_pair_of_regularPair_generatorChange
    {R : Type*} [CommRing R]
    {y g h z s a b c d detInv : R}
    (hz : z = a * g + b * h)
    (hs : s = c * g + d * h)
    (hdet : detInv * (a * d - b * c) = 1)
    (hg : IsSMulRegular (R ⧸ Ideal.span ({y} : Set R)) g)
    (hh : IsSMulRegular (R ⧸ Ideal.span ({y, g} : Set R)) h) :
    IsSMulRegular (R ⧸ Ideal.span ({y, z} : Set R)) s := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro r hsr
  change s * r ∈ Ideal.span ({y, z} : Set R) at hsr
  rw [Ideal.mem_span_pair] at hsr
  obtain ⟨uY, uZ, hsr⟩ := hsr
  let u : R := c * r - uZ * a
  let v : R := d * r - uZ * b
  have huv : g * u + h * v ∈ Ideal.span ({y} : Set R) := by
    rw [Ideal.mem_span_singleton]
    refine ⟨uY, ?_⟩
    dsimp only [u, v]
    rw [hs, hz] at hsr
    calc
      g * (c * r - uZ * a) + h * (d * r - uZ * b) =
          (c * g + d * h) * r - uZ * (a * g + b * h) := by ring
      _ = uY * y := by rw [← hsr]; ring
      _ = y * uY := by ring
  have hvMul : h * v ∈ Ideal.span ({y, g} : Set R) := by
    have huv' : g * u + h * v ∈ Ideal.span ({y, g} : Set R) :=
      Ideal.span_mono (by simp) huv
    have hgu : g * u ∈ Ideal.span ({y, g} : Set R) := by
      rw [Ideal.mem_span_pair]
      exact ⟨0, u, by ring⟩
    convert (Ideal.span ({y, g} : Set R)).sub_mem huv' hgu using 1 <;> ring
  have hv : v ∈ Ideal.span ({y, g} : Set R) := by
    apply mem_of_isSMulRegular_quotient_of_smul_mem hh
    simpa only [smul_eq_mul] using hvMul
  rw [Ideal.mem_span_pair] at hv
  obtain ⟨vY, k, hv⟩ := hv
  have huMul : g * (u + h * k) ∈ Ideal.span ({y} : Set R) := by
    have hv' : v = vY * y + k * g := hv.symm
    rw [hv'] at huv
    rw [Ideal.mem_span_singleton] at huv
    obtain ⟨q, hq⟩ := huv
    rw [Ideal.mem_span_singleton]
    refine ⟨q - h * vY, ?_⟩
    have hy : g * u + h * (vY * y + k * g) = y * q := hq
    calc
      g * (u + h * k) =
          (g * u + h * (vY * y + k * g)) - y * (h * vY) := by ring
      _ = y * q - y * (h * vY) := by rw [hy]
      _ = y * (q - h * vY) := by ring
  have hu : u + h * k ∈ Ideal.span ({y} : Set R) := by
    apply mem_of_isSMulRegular_quotient_of_smul_mem hg
    simpa only [smul_eq_mul] using huMul
  have hdetMul : (a * d - b * c) * r ∈
      Ideal.span ({y, z} : Set R) := by
    have hu' : u + h * k ∈ Ideal.span ({y, z} : Set R) :=
      Ideal.span_mono (by simp) hu
    have hv' : v - g * k ∈ Ideal.span ({y, z} : Set R) := by
      rw [Ideal.mem_span_pair]
      refine ⟨vY, 0, ?_⟩
      calc
        vY * y + 0 * z = vY * y := by ring
        _ = v - g * k := by rw [← hv]; ring
    have hlin : a * (v - g * k) - b * (u + h * k) ∈
        Ideal.span ({y, z} : Set R) :=
      (Ideal.span ({y, z} : Set R)).sub_mem
        ((Ideal.span ({y, z} : Set R)).mul_mem_left a hv')
        ((Ideal.span ({y, z} : Set R)).mul_mem_left b hu')
    have hzmem : z * k ∈ Ideal.span ({y, z} : Set R) :=
      (Ideal.span ({y, z} : Set R)).mul_mem_right k
        (Ideal.subset_span (by simp))
    have hsum := (Ideal.span ({y, z} : Set R)).add_mem hlin hzmem
    convert hsum using 1
    dsimp only [u, v]
    rw [hz]
    ring
  have hscaled : detInv * ((a * d - b * c) * r) ∈
      Ideal.span ({y, z} : Set R) :=
    (Ideal.span ({y, z} : Set R)).mul_mem_left detInv hdetMul
  convert hscaled using 1
  rw [← mul_assoc, hdet, one_mul]

/-- Analytic-germ form of the invertible generator-change argument.  This
separates the universal analytic local-algebra input (`g, h` is a regular
pair after imposing `y`) from the concrete coefficient calculation which
expresses the two current normals in that pair. -/
theorem analyticPairColonCancellationAt_of_regularPair_generatorChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y g h z s a b c d : E → ℝ} {x : E}
    (hyA : AnalyticAt ℝ y x)
    (hgA : AnalyticAt ℝ g x) (hhA : AnalyticAt ℝ h x)
    (hzA : AnalyticAt ℝ z x) (hsA : AnalyticAt ℝ s x)
    (haA : AnalyticAt ℝ a x) (hbA : AnalyticAt ℝ b x)
    (hcA : AnalyticAt ℝ c x) (hdA : AnalyticAt ℝ d x)
    (hz : z =ᶠ[nhds x] a * g + b * h)
    (hs : s =ᶠ[nhds x] c * g + d * h)
    (hdet : a x * d x - b x * c x ≠ 0)
    (hgRegular : IsSMulRegular
      (RealAnalyticGermAt x ⧸
        Ideal.span ({analyticGermOfFun x y hyA} :
          Set (RealAnalyticGermAt x)))
      (analyticGermOfFun x g hgA))
    (hhRegular : IsSMulRegular
      (RealAnalyticGermAt x ⧸
        Ideal.span ({analyticGermOfFun x y hyA,
          analyticGermOfFun x g hgA} : Set (RealAnalyticGermAt x)))
      (analyticGermOfFun x h hhA)) :
    AnalyticPairColonCancellationAt s y z x := by
  let yG : RealAnalyticGermAt x := analyticGermOfFun x y hyA
  let gG : RealAnalyticGermAt x := analyticGermOfFun x g hgA
  let hG : RealAnalyticGermAt x := analyticGermOfFun x h hhA
  let zG : RealAnalyticGermAt x := analyticGermOfFun x z hzA
  let sG : RealAnalyticGermAt x := analyticGermOfFun x s hsA
  let aG : RealAnalyticGermAt x := analyticGermOfFun x a haA
  let bG : RealAnalyticGermAt x := analyticGermOfFun x b hbA
  let cG : RealAnalyticGermAt x := analyticGermOfFun x c hcA
  let dG : RealAnalyticGermAt x := analyticGermOfFun x d hdA
  let det : E → ℝ := fun p ↦ a p * d p - b p * c p
  have hdetA : AnalyticAt ℝ det x := (haA.mul hdA).sub (hbA.mul hcA)
  obtain ⟨detInv, hdetInv⟩ := exists_analytic_germ_inverse hdetA hdet
  have hzG : zG = aG * gG + bG * hG := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hz] with p hp
    change z p = a p * g p + b p * h p
    simpa using hp
  have hsG : sG = cG * gG + dG * hG := by
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hs] with p hp
    change s p = c p * g p + d p * h p
    simpa using hp
  have hdetG : detInv * (aG * dG - bG * cG) = 1 := by
    convert hdetInv using 1
    apply Subtype.ext
    rfl
  have hsRegular : IsSMulRegular
      (RealAnalyticGermAt x ⧸ Ideal.span ({yG, zG} :
        Set (RealAnalyticGermAt x))) sG :=
    isSMulRegular_quotient_span_pair_of_regularPair_generatorChange
      hzG hsG hdetG hgRegular hhRegular
  exact analyticPairColonCancellationAt_of_isSMulRegular
    hsA hyA hzA (by simpa only [yG, zG, sG] using hsRegular)

end

end ProofProject

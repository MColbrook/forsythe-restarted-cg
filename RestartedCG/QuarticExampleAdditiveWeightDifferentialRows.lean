module

public import RestartedCG.QuarticExampleActualChartAtZeroStatement
public import RestartedCG.QuarticExampleWeightNormalLinear
public import RestartedCG.PrescribedMassDifferential

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

open ProofProject

/-- The exact state differential in additive mass coordinates, including
the derivative of the normal lift along the fixed-point line. -/
theorem prescribedAdditiveWeightDifferentialRowsFromChart
    (hChart : PrescribedActualChartAtZero)
    (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ)
    (hd : IsRestartFourAlgebraicHopfCertificate (restartFourDataOf α c v qStar omega))
    (ha : α qStar ∈ Ioo restartFourAlphaLowerEndpoint restartFourAlphaUpperEndpoint) :
    let d := restartFourDataOf α c v qStar omega
    let n : Fin 4 → ℝ := ![0,restartFourCriticalB d qStar 0,restartFourCriticalB d qStar 1,
      restartFourCriticalB d qStar 2]
    let L := prescribedAdditiveWeightDifferential (prescribedRealWeightDifferential d qStar) (c qStar)
    ∀ x : Fin 7 → ℝ, L x 0 = x 0 ∧
      (∀ i : Fin 4, L x (prescribedCoreNormalChartIndex i) =
        prescribedKwt d qStar (α qStar) ![x 1,x 2,x 3,x 4] i +
          deriv (fun a ↦ prescribedKwt d qStar a n i) (α qStar) * x 0) ∧
      ∀ g : Fin 2, L x (prescribedChartExterior g) = x (prescribedChartExterior g) := by
  intro d n L x
  let E := Fin 7 → ℝ
  let z := restartFourLeadingEquilibrium d qStar
  let A := α qStar
  let F := prescribedScalarToWeightChartAtZero d qStar
  let D := prescribedRealWeightDifferential d qStar
  obtain ⟨C,hC,_,hC₀⟩ := hChart α c v qStar omega hd ha
  let j : E → PrescribedScalarTimePoint := fun w ↦ ((qStar,w),0)
  have hj : AnalyticAt ℝ j z := (analyticAt_const.prod analyticAt_id).prod analyticAt_const
  have he : C ∘ j =ᶠ[𝓝 z] F :=
    (continuousAt_const.prodMk (continuousAt_id : ContinuousAt (id : E → E) z)).eventually hC₀
  have hF : HasFDerivAt F D z :=
    ((hC.comp (f := j) hj).congr he).differentiableAt.hasFDerivAt
  have hRay (y : E) (i : Fin 7) :
      HasDerivAt (fun t : ℝ ↦ F (z + t • y) i) (D y i) 0 := by
    have hw : HasDerivAt (fun t : ℝ ↦ z + t • y) y 0 := by
      change HasDerivAt ((fun _ : ℝ ↦ z) + (fun t : ℝ ↦ t • y)) y 0
      simpa only [id,one_smul,zero_add] using
        (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const y)
    have hlin : HasFDerivAt F D (z + (0 : ℝ) • y) := by simpa only [zero_smul,add_zero] using hF
    let p : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact p.hasFDerivAt.comp_hasDerivAt 0 (hlin.comp_hasDerivAt 0 hw)
  let e : E := ![1,0,0,0,0,0,0]
  have hCore (w : E) (i : Fin 4) :
      F w (prescribedCoreNormalChartIndex i) =
        prescribedKwt d qStar (w 0) ![w 1,w 2,w 3,w 4] i := by
    fin_cases i <;> rfl
  have hExt (w : E) (g : Fin 2) :
      F w (prescribedChartExterior g) =
        c qStar g * Real.exp (w (prescribedChartExterior g)) := by
    fin_cases g <;> rfl
  have hVisible (y : E) : D y 0 = y 0 := by
    have hh : HasDerivAt (fun t : ℝ ↦ A + t * y 0) (y 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (y 0)).const_add A)
    exact (hRay y 0).unique hh
  have hOuter (y : E) (g : Fin 2) :
      D y (prescribedChartExterior g) = c qStar g * y (prescribedChartExterior g) := by
    let i := prescribedChartExterior g
    have hz : z i = 0 := by fin_cases g <;> rfl
    have heq : (fun t : ℝ ↦ F (z + t • y) i) =
        (fun t : ℝ ↦ c qStar g * Real.exp (t * y i)) := by
      funext t
      change F (z + t • y) (prescribedChartExterior g) = _
      rw [hExt]
      change c qStar g * Real.exp (z i + t * y i) = _
      rw [hz,zero_add]
    have hh : HasDerivAt (fun t : ℝ ↦ c qStar g * Real.exp (t * y i)) (c qStar g * y i) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (y i)).exp).const_mul (c qStar g))
    rw [← heq] at hh
    exact (hRay y i).unique hh
  have hTangent (i : Fin 4) :
      D e (prescribedCoreNormalChartIndex i) =
        deriv (fun a ↦ prescribedKwt d qStar a n i) A := by
    have heq : (fun t : ℝ ↦ F (z + t • e) (prescribedCoreNormalChartIndex i)) =
        (fun t : ℝ ↦ prescribedKwt d qStar (A+t) n i) := by
      funext t
      rw [hCore]
      change prescribedKwt d qStar (A+t*1)
        ![z 1+t*0,z 2+t*0,z 3+t*0,z 4+t*0] i = _
      simp only [mul_one,mul_zero,add_zero]
      rfl
    let shift := fun a : ℝ ↦ a - A
    have hShift : HasDerivAt shift 1 A := by
      exact (hasDerivAt_id A).sub_const A
    have hK : HasDerivAt (fun t : ℝ ↦ prescribedKwt d qStar (A+t) n i)
        (D e (prescribedCoreNormalChartIndex i)) (shift A) := by
      have hs : shift A = 0 := sub_self A
      rw [hs, ← heq]
      exact hRay e _
    have h := hK.comp A hShift
    have hnames : (fun t : ℝ ↦ prescribedKwt d qStar (A+t) n i) ∘ shift =
        (fun a : ℝ ↦ prescribedKwt d qStar a n i) := by
      funext a
      exact congrArg (fun b ↦ prescribedKwt d qStar b n i) (by dsimp only [shift]; ring)
    rw [hnames,mul_one] at h
    exact h.deriv.symm
  have hNormal (y : E) (hy : y 0 = 0) (i : Fin 4) :
      D y (prescribedCoreNormalChartIndex i) =
        prescribedKwt d qStar A ![y 1,y 2,y 3,y 4] i := by
    let m : Fin 4 → ℝ := ![y 1,y 2,y 3,y 4]
    have heq : (fun t : ℝ ↦ F (z + t • y) (prescribedCoreNormalChartIndex i)) =
        (fun t : ℝ ↦ prescribedKwt d qStar A n i + t * prescribedKwt d qStar A m i) := by
      funext t
      rw [hCore]
      change prescribedKwt d qStar (A+t*y 0)
        ![z 1+t*y 1,z 2+t*y 2,z 3+t*y 3,z 4+t*y 4] i = _
      rw [hy,mul_zero,add_zero]
      have hm : ![z 1+t*y 1,z 2+t*y 2,z 3+t*y 3,z 4+t*y 4] = n + t • m := by
        funext k
        fin_cases k <;> rfl
      rw [hm, prescribedKwt_affine]
    have hh : HasDerivAt
        (fun t : ℝ ↦ prescribedKwt d qStar A n i + t * prescribedKwt d qStar A m i)
        (prescribedKwt d qStar A m i) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
        (prescribedKwt d qStar A m i)).const_add (prescribedKwt d qStar A n i))
    rw [← heq] at hh
    exact (hRay y _).unique hh
  let y := prescribedMassDifferential (fun g ↦ (c qStar g)⁻¹) x
  have hy (i : Fin 7) := prescribedMassDifferential_exact.1
    (fun g ↦ (c qStar g)⁻¹) x i
  have hy₀ : y 0 = x 0 := by simpa using hy 0
  have hL : L x = D y := rfl
  have hqdata := hd.2.2.2.2.2.1 qStar hd.2.2.2.2.2.2.1
  have ham := hqdata.2.2.2.2.2.2.2.2.2.2
  have hposit (g : Fin 2) : 0 < c qStar g := by
    fin_cases g
    · exact (by positivity : (0 : ℝ) < 1 / 2 ^ 15).trans ham.1
    · exact (by norm_num : (0 : ℝ) < 1 / 4).trans ham.2.1
  constructor
  · rw [hL,hVisible,hy₀]
  constructor
  · intro i
    let y' : E := ![0,y 1,y 2,y 3,y 4,y 5,y 6]
    have hSplit : y = y' + y 0 • e := by
      funext k
      change y k = y' k + y 0 * e k
      fin_cases k <;> simp [y',e]
    have hN := hNormal y' rfl i
    have hK : ![y' 1,y' 2,y' 3,y' 4] = ![x 1,x 2,x 3,x 4] := by
      have h₁ : y 1 = x 1 := by simpa using hy 1
      have h₂ : y 2 = x 2 := by simpa using hy 2
      have h₃ : y 3 = x 3 := by simpa using hy 3
      have h₄ : y 4 = x 4 := by simpa using hy 4
      change ![y 1,y 2,y 3,y 4] = _
      rw [h₁,h₂,h₃,h₄]
    rw [hK] at hN
    rw [hL, hSplit, map_add, map_smul]
    change D y' (prescribedCoreNormalChartIndex i) + y 0 * D e (prescribedCoreNormalChartIndex i) = _
    rw [hN,hTangent,hy₀,mul_comm (x 0)]
  · intro g
    rw [hL,hOuter]
    have hm : y (prescribedChartExterior g) = (c qStar g)⁻¹ * x (prescribedChartExterior g) := by
      fin_cases g
      · simpa [prescribedChartExterior] using hy 5
      · simpa [prescribedChartExterior] using hy 6
    rw [hm, ← mul_assoc, mul_inv_cancel₀ (hposit g).ne', one_mul]

end ForsytheCG

#print axioms ForsytheCG.prescribedAdditiveWeightDifferentialRowsFromChart

module

public import ProofProject.RestartFourFixedSheetDynamics
public import ProofProject.RestartFourAffineWeightChart

@[expose] public section


/-!
# The certified fixed sheet in the explicit affine weight chart
-/

namespace ProofProject

noncomputable section

open Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)

/-- The entire core fixed sheet in the explicit affine chart. -/
def restartFourAffineFixedSheetState
    (b : Fin 3 → ℝ) (a : ℝ) : RestartFourState :=
  ![a, 0, b 0, b 1, b 2, 0, 0]

theorem restartFourAffineChartToWeight_fixedSheet
    (d : RestartFourAlgebraicData) (q : ℝ)
    (b : Fin 3 → ℝ) (a : ℝ) :
    restartFourAffineChartToWeight d q b
        (restartFourAffineFixedSheetState b a) =
      restartFourEmbeddedWeightP d q a := by
  funext i
  fin_cases i <;>
    simp [restartFourAffineChartToWeight, restartFourAffineFixedSheetState,
      restartFourEmbeddedWeightP]

theorem restartFourAffineChartToWeight_leadingEquilibrium
    (d : RestartFourAlgebraicData) (q : ℝ) :
    restartFourAffineChartToWeight d q (restartFourCriticalB d q)
        (restartFourLeadingEquilibrium d q) =
      restartFourEmbeddedWeightP d q (d.alpha q) := by
  funext i
  fin_cases i <;>
    simp [restartFourAffineChartToWeight, restartFourLeadingEquilibrium,
      restartFourEmbeddedWeightP]

theorem restartFourDelta_derivative_coreRoot_ne_zero
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (i : Fin 6) :
    (restartFourDelta d q).derivative.eval
        (restartFourCoreRoot d q i) ≠ 0 := by
  have hn := Lagrange.nodalWeight_ne_zero
    (s := (Finset.univ : Finset (Fin 6)))
    (v := restartFourCoreRoot d q) hcore.injOn (Finset.mem_univ i)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal
    (Finset.mem_univ i)] at hn
  have hn' :
      (Lagrange.nodal Finset.univ (restartFourCoreRoot d q)).derivative.eval
          (restartFourCoreRoot d q i) ≠ 0 := by
    intro hzero
    rw [hzero, inv_zero] at hn
    exact hn rfl
  simpa [restartFourDelta, Lagrange.nodal] using hn'

theorem restartFourQ_eval_coreRoot_ne_zero
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (i : Fin 6) :
    (restartFourQ q).eval (restartFourCoreRoot d q i) ≠ 0 := by
  have hprod := restartFour_coreRoot_product_eq_C hfactor i
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  intro hzero
  rw [hzero, mul_zero] at hprod
  exact hC hprod.symm

/-- The canonical two-block return fixes every regular point of the
core fixed sheet, not merely the selected critical point. -/
theorem restartFourAffineExactChartReturn_fixedSheet
    {d : RestartFourAlgebraicData} {q a : ℝ} {b : Fin 3 → ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hzeroP : restartFourP.eval 0 ≠ 0)
    (hzeroQ : (restartFourQ q).eval 0 ≠ 0) :
    restartFourExactChartReturn d q
        (restartFourAffineChartToWeight d q b)
        (restartFourAffineWeightToChart d q b)
        (restartFourAffineFixedSheetState b a) =
      restartFourAffineFixedSheetState b a := by
  have hQ := restartFourQ_eval_coreRoot_ne_zero hfactor (0 : Fin 6)
  have hDelta := restartFourDelta_derivative_coreRoot_ne_zero
    hcore (0 : Fin 6)
  unfold restartFourExactChartReturn
  rw [restartFourAffineChartToWeight_fixedSheet,
    restartFourSelectedSquaredWeightReturn_embeddedWeightP
      hfactor hcore hdetP hdetQ hzeroP hzeroQ]
  rw [← restartFourAffineChartToWeight_fixedSheet d q b a]
  exact restartFourAffineWeightToChart_toWeight hQ hDelta _

/-- The two-block canonical weight return, conjugated by the explicit
affine chart, fixes the certified leading equilibrium exactly. -/
theorem restartFourAffineExactChartReturn_leadingEquilibrium
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q (d.alpha q))).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q (d.alpha q))).det ≠ 0)
    (hzeroP : restartFourP.eval 0 ≠ 0)
    (hzeroQ : (restartFourQ q).eval 0 ≠ 0) :
    restartFourExactChartReturn d q
        (restartFourAffineChartToWeight d q (restartFourCriticalB d q))
        (restartFourAffineWeightToChart d q (restartFourCriticalB d q))
        (restartFourLeadingEquilibrium d q) =
      restartFourLeadingEquilibrium d q := by
  have hQ := restartFourQ_eval_coreRoot_ne_zero hfactor (0 : Fin 6)
  have hDelta := restartFourDelta_derivative_coreRoot_ne_zero
    hcore (0 : Fin 6)
  unfold restartFourExactChartReturn
  rw [restartFourAffineChartToWeight_leadingEquilibrium,
    restartFourSelectedSquaredWeightReturn_embeddedWeightP
      hfactor hcore hdetP hdetQ hzeroP hzeroQ]
  rw [← restartFourAffineChartToWeight_leadingEquilibrium d q]
  exact restartFourAffineWeightToChart_toWeight hQ hDelta _

end

end ProofProject

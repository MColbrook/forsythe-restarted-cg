module

public import ProofProject.RestartFourAffineFixedPoint
public import ProofProject.GeneralMomentGramInverse

@[expose] public section


/-!
# Fixed-sheet consequences of the specified restart-four certificate
-/

namespace ProofProject

noncomputable section

open Polynomial

theorem restartFour_externalRoot_product_eq_neg_C
    {d : RestartFourAlgebraicData} {q : ℝ}
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (g : Fin 2) :
    restartFourP.eval (restartFourExternalRoot d q g) *
        (restartFourQ q).eval (restartFourExternalRoot d q g) =
      -restartFourC := by
  let x := restartFourExternalRoot d q g
  have hroot : (restartFourFplus q).eval x = 0 := by
    rw [hplus.2, eval_prod]
    apply Finset.prod_eq_zero
      (Finset.mem_univ (restartFourExternalIndex g))
    simp [x, restartFourExternalRoot]
  rw [restartFourFplus, eval_add, eval_mul, eval_C] at hroot
  linarith

theorem restartFourP_eval_zero_ne : restartFourP.eval 0 ≠ 0 := by
  norm_num [restartFourP, restartFourPRoot, Fin.prod_univ_succ]

theorem restartFourQ_eval_zero_ne_of_mem
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (restartFourQ q).eval 0 ≠ 0 := by
  have hqneg : q < 0 := lt_of_le_of_lt hq.2 (by
    norm_num [restartFourQInterval])
  have hqne : q ≠ 0 := ne_of_lt hqneg
  norm_num [restartFourQ, restartFourQFixedRoot,
    Fin.prod_univ_succ, hqne]

theorem restartFourEmbeddedWeightP_nonneg_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    0 ≤ restartFourEmbeddedWeightP d q (d.alpha q) i := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨_hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hbase : 0 ≤ (1 / 2 ^ 19 : ℝ) := by positivity
  fin_cases i
  · simpa [restartFourEmbeddedWeightP] using hbase.trans (le_of_lt (hweights 0).1)
  · simpa [restartFourEmbeddedWeightP] using hbase.trans (le_of_lt (hweights 1).1)
  · simpa [restartFourEmbeddedWeightP] using hbase.trans (le_of_lt (hweights 2).1)
  · simpa [restartFourEmbeddedWeightP] using hbase.trans (le_of_lt (hweights 3).1)
  · simpa [restartFourEmbeddedWeightP] using hbase.trans (le_of_lt (hweights 4).1)
  · simpa [restartFourEmbeddedWeightP] using hbase.trans (le_of_lt (hweights 5).1)
  · simp [restartFourEmbeddedWeightP]
  · simp [restartFourEmbeddedWeightP]

theorem restartFourEmbeddedWeightQ_nonneg_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (i : Fin 8) :
    0 ≤ restartFourEmbeddedWeightQ d q (d.alpha q) i := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨_hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hbase : 0 ≤ (1 / 2 ^ 19 : ℝ) := by positivity
  fin_cases i
  · simpa [restartFourEmbeddedWeightQ] using hbase.trans (le_of_lt (hweights 0).2.1)
  · simpa [restartFourEmbeddedWeightQ] using hbase.trans (le_of_lt (hweights 1).2.1)
  · simpa [restartFourEmbeddedWeightQ] using hbase.trans (le_of_lt (hweights 2).2.1)
  · simpa [restartFourEmbeddedWeightQ] using hbase.trans (le_of_lt (hweights 3).2.1)
  · simpa [restartFourEmbeddedWeightQ] using hbase.trans (le_of_lt (hweights 4).2.1)
  · simpa [restartFourEmbeddedWeightQ] using hbase.trans (le_of_lt (hweights 5).2.1)
  · simp [restartFourEmbeddedWeightQ]
  · simp [restartFourEmbeddedWeightQ]

theorem restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q (d.alpha q))).det ≠ 0 := by
  let node : Fin 4 → Fin 8 := Fin.castAdd 4
  let coreNode : Fin 4 → Fin 6 := Fin.castAdd 2
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  have hselected :
      restartFourSelectedSpectrum d q ∘ node =
        restartFourCoreRoot d q ∘ coreNode := by
    funext j
    fin_cases j <;> rfl
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (restartFourSelectedSpectrum d q)
    (restartFourEmbeddedWeightP d q (d.alpha q)) node
  · rw [hselected]
    exact hcore.comp (Fin.castAdd_injective 4 2)
  · exact restartFourEmbeddedWeightP_nonneg_of_certificate hd hq
  · intro j
    rcases (hd.2.2.2.2.2.1 q hq) with
      ⟨_hminus, _hplus, _hfactor, _halphaMem, _hcritical,
        _hcriticalUnique, _hdenom, hweights, _hsumP, _hsumQ,
        _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
        _hderivLower, _hderivUpper⟩
    fin_cases j <;> simp [node, restartFourEmbeddedWeightP] <;>
      linarith [hweights 0, hweights 1, hweights 2, hweights 3]

theorem restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q (d.alpha q))).det ≠ 0 := by
  let node : Fin 4 → Fin 8 := Fin.castAdd 4
  let coreNode : Fin 4 → Fin 6 := Fin.castAdd 2
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  have hselected :
      restartFourSelectedSpectrum d q ∘ node =
        restartFourCoreRoot d q ∘ coreNode := by
    funext j
    fin_cases j <;> rfl
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    (restartFourSelectedSpectrum d q)
    (restartFourEmbeddedWeightQ d q (d.alpha q)) node
  · rw [hselected]
    exact hcore.comp (Fin.castAdd_injective 4 2)
  · exact restartFourEmbeddedWeightQ_nonneg_of_certificate hd hq
  · intro j
    rcases (hd.2.2.2.2.2.1 q hq) with
      ⟨_hminus, _hplus, _hfactor, _halphaMem, _hcritical,
        _hcriticalUnique, _hdenom, hweights, _hsumP, _hsumQ,
        _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
        _hderivLower, _hderivUpper⟩
    fin_cases j <;> simp [node, restartFourEmbeddedWeightQ] <;>
      linarith [hweights 0, hweights 1, hweights 2, hweights 3]

/-- The specified algebraic certificate supplies every regularity hypothesis
needed by the canonical two-block return on its fixed sheet. -/
theorem restartFourAffineExactChartReturn_leadingEquilibrium_of_certificate
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) :
    restartFourExactChartReturn d q
        (restartFourAffineChartToWeight d q (restartFourCriticalB d q))
        (restartFourAffineWeightToChart d q (restartFourCriticalB d q))
        (restartFourLeadingEquilibrium d q) =
      restartFourLeadingEquilibrium d q := by
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, _hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  exact restartFourAffineExactChartReturn_leadingEquilibrium
    hfactor hcore
    (restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq)
    (restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq)
    restartFourP_eval_zero_ne
    (restartFourQ_eval_zero_ne_of_mem hq)

end

end ProofProject

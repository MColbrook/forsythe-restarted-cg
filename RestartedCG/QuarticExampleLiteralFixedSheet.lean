module

public import RestartedCG.QuarticExampleLiteralFixedSheetStatement
public import RestartedCG.QuarticExampleRawOrthogonality
public import RestartedCG.QuarticExampleSecondPhase
public import RestartedCG.QuarticExampleSpectralDerivatives
public import ProofProject.RestartFourFixedSheetDynamics

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

private theorem nodeAlignment (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ)
    (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar ω q : ℝ) :
    (fun i ↦ prescribedParametricNode i q) =
      fun i ↦ restartFourSelectedSpectrum (restartFourDataOf α c v qStar ω) q i + 5 := by
  funext i
  fin_cases i <;> rfl

/-- Translation and normalization identify the joint residual with the centered canonical monic polynomial. -/
theorem prescribedShiftedCanonicalResidual (q : ℝ) (w centered : Fin 8 → ℝ) (p : Polynomial ℝ)
    (hcentered : (fun i ↦ prescribedParametricNode i q) = fun i ↦ centered i + 5)
    (hp : IsMonicOfDegree p 4)
    (hdetC : (finiteMomentGram 4 centered w).det ≠ 0)
    (hdetS : (finiteMomentGram 4 (fun i ↦ prescribedParametricNode i q) w).det ≠ 0)
    (hdet : (prescribedJointGram (q, w)).det ≠ 0)
    (hpC : p = canonicalMonicPolynomial 4 centered w)
    (hne : p.eval (-5) ≠ 0) :
    ∀ i, prescribedJointResidualFactor i (q, w) = (p.eval (-5))⁻¹ * p.eval (centered i) := by
  let nodes := fun i ↦ prescribedParametricNode i q
  let pS := translatePolynomial 5 p
  let s := (p.eval (-5))⁻¹
  let px := C s * pS
  have hdetS' : (finiteMomentGram 4 (fun i ↦ centered i + 5) w).det ≠ 0 := by
    rwa [← hcentered]
  have hpS : pS = canonicalMonicPolynomial 4 nodes w := by
    dsimp only [nodes, pS]
    rw [hcentered, canonicalMonicPolynomial_shift_eq_translate (by decide) 5 hdetC hdetS', ← hpC]
  have hdeg : px.natDegree ≤ 4 := by
    calc
      _ ≤ (C s).natDegree + pS.natDegree := natDegree_mul_le
      _ = _ := by simp [pS, (translatePolynomial_isMonicOfDegree hp 5).natDegree_eq]
  have hx0 : px.eval 0 = 1 := by
    simp [px, pS, translatePolynomial, s, eval_comp, hne]
  have ho (j : Fin 4) :
      ∑ i, w i * px.eval (nodes i) * nodes i ^ j.val = 0 := by
    have hdeg' : ((X : Polynomial ℝ) ^ j.val).natDegree < 4 := by simpa using j.isLt
    have hm := canonicalMonicPolynomial_orthogonal_polynomial hdetS hdeg'
    rw [← hpS] at hm
    simp only [eval_pow, eval_X] at hm
    calc
      _ = s * ∑ i, w i * pS.eval (nodes i) * nodes i ^ j.val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [px, eval_mul, eval_C]
        ring
      _ = _ := by rw [hm, mul_zero]
  have hx (i : Fin 8) := prescribedJointResidualFromMoments q w px hdet hdeg hx0 ho (nodes i)
  intro i
  change prescribedRawFactor (fun j ↦ prescribedJointCoefficient j (q, w)) (nodes i) = _
  rw [hx i]
  simp only [px, eval_mul, eval_C, nodes]
  rw [show prescribedParametricNode i q = centered i + 5 from congrFun hcentered i,
    translatePolynomial_eval_add]

set_option maxHeartbeats 1000000 in
theorem prescribedLiteralFixedSheet : PrescribedLiteralFixedSheet := by
  intro α c v qStar ω d hd q hq a ha wP wQ
  let centered := restartFourSelectedSpectrum d q
  let nodes := fun i ↦ prescribedParametricNode i q
  let emb : Fin 4 → Fin 8 := Fin.castAdd 4
  let core : Fin 4 → Fin 6 := Fin.castAdd 2
  have hs := restartFourDataOf_Fminus_eq_H_mul_Delta α c v qStar ω hq
  have hcore := (restartFourDataOf_coreRoot_strictMono α c v qStar ω hq).injective
  have hcentered : nodes = fun i ↦ centered i + 5 := nodeAlignment α c v qStar ω q
  have hco : centered ∘ emb = restartFourCoreRoot d q ∘ core := by
    funext i
    fin_cases i <;> rfl
  have hsub : Function.Injective (centered ∘ emb) := by
    rw [hco]
    exact hcore.comp (Fin.castAdd_injective 4 2)
  have hsubS : Function.Injective (nodes ∘ emb) := by
    rw [hcentered]
    intro i j hij
    exact hsub (add_right_cancel hij)
  have hn (i : Fin 8) := (prescribedSpectralDerivativeBounds q hq i).1
  have hP := prescribedCoreWeightMargin d hd q hq a ha
  have hQ := prescribedSecondCoreWeightMargin d hd q hq a ha
  have δpos : 0 < supplementDyadic (-20) := zpow_pos (by norm_num) _
  have hPpos (i : Fin 6) := δpos.trans (hP i)
  have hQpos (i : Fin 6) := δpos.trans (hQ i)
  have hwP (i : Fin 8) : 0 ≤ wP i := by
    fin_cases i <;> simp [wP, restartFourEmbeddedWeightP] <;>
      first | exact (hPpos 0).le | exact (hPpos 1).le | exact (hPpos 2).le |
        exact (hPpos 3).le | exact (hPpos 4).le | exact (hPpos 5).le
  have hwQ (i : Fin 8) : 0 ≤ wQ i := by
    fin_cases i <;> simp [wQ, restartFourEmbeddedWeightQ] <;>
      first | exact (hQpos 0).le | exact (hQpos 1).le | exact (hQpos 2).le |
        exact (hQpos 3).le | exact (hQpos 4).le | exact (hQpos 5).le
  have hPw (i : Fin 4) : 0 < wP (emb i) := by
    fin_cases i <;> simp [emb, wP, restartFourEmbeddedWeightP] <;>
      first | exact hPpos 0 | exact hPpos 1 | exact hPpos 2 | exact hPpos 3
  have hQw (i : Fin 4) : 0 < wQ (emb i) := by
    fin_cases i <;> simp [emb, wQ, restartFourEmbeddedWeightQ] <;>
      first | exact hQpos 0 | exact hQpos 1 | exact hQpos 2 | exact hQpos 3
  have detAt (w : Fin 8 → ℝ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < w (emb i)) :
      (finiteMomentGram 4 centered w).det ≠ 0 ∧ (finiteMomentGram 4 nodes w).det ≠ 0 ∧
      (prescribedJointGram (q, w)).det ≠ 0 := by
    refine ⟨finiteMomentGram_det_ne_zero_of_positive_subsystem centered w emb hsub hw hp,
      finiteMomentGram_det_ne_zero_of_positive_subsystem nodes w emb hsubS hw hp, ?_⟩
    rw [prescribedJointGram_eq_raw]
    exact finiteMomentGram_det_ne_zero_of_positive_subsystem nodes (fun i ↦ w i * nodes i) emb hsubS
      (fun i ↦ mul_nonneg (hw i) (zero_le_one.trans (hn i).1.le))
      (fun i ↦ mul_pos (hp i) (zero_lt_one.trans (hn (emb i)).1))
  obtain ⟨hdetPc, hdetPs, hdetP⟩ := detAt wP hwP hPw
  obtain ⟨hdetQc, hdetQs, hdetQ⟩ := detAt wQ hwQ hQw
  have hPzero : restartFourP.eval (-5) ≠ 0 := by
    norm_num [restartFourP, restartFourPRoot, Fin.prod_univ_succ, eval_prod]
  have hQzero : (restartFourQ q).eval (-5) ≠ 0 := by
    have hq' := hq.1
    change -1851888497035 / 1000000000000 ≤ q at hq'
    have hneq : (-5 : ℝ) - q ≠ 0 := by intro hz; linarith
    simp only [restartFourQ, eval_mul, eval_sub, eval_X, eval_C, eval_prod, ne_eq, mul_eq_zero, not_or]
    refine ⟨hneq, ?_⟩
    norm_num [restartFourQFixedRoot, Fin.prod_univ_succ]
  have hp := prescribedShiftedCanonicalResidual q wP centered restartFourP hcentered restartFourP_isMonicOfDegree
    hdetPc hdetPs hdetP (restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP hs hcore hdetPc) hPzero
  have hqf := prescribedShiftedCanonicalResidual q wQ centered (restartFourQ q) hcentered (restartFourQ_isMonicOfDegree q)
    hdetQc hdetQs hdetQ (restartFourQ_eq_canonicalMonicPolynomial_embeddedWeightQ hs hcore hdetQc) hQzero
  have scale (w : Fin 8 → ℝ) (p : Polynomial ℝ) (pzero : p.eval (-5) ≠ 0)
      (hfac : ∀ i, prescribedJointResidualFactor i (q, w) = (p.eval (-5))⁻¹ * p.eval (centered i))
      (hE : ∑ i, w i * p.eval (centered i) ^ 2 = restartFourC) :
      ∀ i, prescribedJointRawRestart (q, w) i = w i * p.eval (centered i) ^ 2 / restartFourC := by
    let k := (p.eval (-5))⁻¹
    have hk : k ≠ 0 := inv_ne_zero pzero
    have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
    have hn : prescribedJointRawNormalization (q, w) = k ^ 2 * restartFourC := by
      rw [← hE, Finset.mul_sum]
      unfold prescribedJointRawNormalization prescribedJointRawNumerator
      apply Finset.sum_congr rfl
      intro i _
      rw [hfac i]
      change w i * (k * _) ^ 2 = _
      ring
    intro i
    simp only [prescribedJointRawRestart, prescribedJointRawNumerator, hn, hfac i]
    change w i * (k * _) ^ 2 / (k ^ 2 * restartFourC) = _
    field_simp [hk, hC] <;> ring
  refine ⟨hp, hqf, ?_, ?_⟩
  · have ha' := scale wP restartFourP hPzero hp (restartFourEmbeddedWeightP_monicEnergy_eq_C hs hcore)
    funext i
    rw [ha' i]
    fin_cases i
    · exact restartFourWeightP_residualNumerator_eq_weightQ (a := a) hs 0
    · exact restartFourWeightP_residualNumerator_eq_weightQ (a := a) hs 1
    · exact restartFourWeightP_residualNumerator_eq_weightQ (a := a) hs 2
    · exact restartFourWeightP_residualNumerator_eq_weightQ (a := a) hs 3
    · exact restartFourWeightP_residualNumerator_eq_weightQ (a := a) hs 4
    · exact restartFourWeightP_residualNumerator_eq_weightQ (a := a) hs 5
    · change (0 : ℝ) * _ / _ = 0
      simp
    · change (0 : ℝ) * _ / _ = 0
      simp
  · have ha' := scale wQ (restartFourQ q) hQzero hqf (restartFourEmbeddedWeightQ_monicEnergy_eq_C hs hcore)
    funext i
    rw [ha' i]
    fin_cases i
    · exact restartFourWeightQ_residualNumerator_eq_weightP (a := a) hs 0
    · exact restartFourWeightQ_residualNumerator_eq_weightP (a := a) hs 1
    · exact restartFourWeightQ_residualNumerator_eq_weightP (a := a) hs 2
    · exact restartFourWeightQ_residualNumerator_eq_weightP (a := a) hs 3
    · exact restartFourWeightQ_residualNumerator_eq_weightP (a := a) hs 4
    · exact restartFourWeightQ_residualNumerator_eq_weightP (a := a) hs 5
    · change (0 : ℝ) * _ / _ = 0
      simp
    · change (0 : ℝ) * _ / _ = 0
      simp

end ForsytheCG
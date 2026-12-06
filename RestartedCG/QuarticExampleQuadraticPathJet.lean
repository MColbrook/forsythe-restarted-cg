module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import RestartedCG.QuarticExampleQuadraticPathJetStatement

@[expose] public section


open Filter Set
open scoped ContDiff Topology

namespace ForsytheCG

theorem prescribedQuadraticPathJet : PrescribedQuadraticPathJet := by
  intro X Y _ _ _ _ F b v e hF P
  let p' (t : ℝ) := v + (2 * t) • e
  have hP (t : ℝ) : HasDerivAt P (p' t) t := by
    have h1 := ((hasDerivAt_id t).smul_const v).const_add b
    have h2 := ((hasDerivAt_id t).pow 2).smul_const e
    change HasDerivAt ((fun s : ℝ ↦ b + s • v) + fun s ↦ s ^ 2 • e) (p' t) t
    simpa [p', id] using h1.add h2
  have hp₀ : P 0 = b := by simp [P]
  have hdp₀ : p' 0 = v := by simp [p']
  have hb := (hF.differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (hP 0) hp₀.symm
  refine ⟨?_, ?_⟩
  · have h := hb.deriv
    rwa [hdp₀] at h
  have hA := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (hP 0) hp₀.symm
  have hV : HasDerivAt p' ((2 : ℝ) • e) 0 := by
    have h := (((hasDerivAt_id (x := (0 : ℝ))).const_mul 2).smul_const e).const_add v
    simpa [p', id] using h
  have hC := hA.clm_apply hV
  obtain ⟨U, hU, hbU, hFU⟩ := hF.contDiffOn' (le_refl _) (by simp)
  have hFU' : ContDiffOn ℝ 2 F U := by simpa using hFU
  have hEvent : deriv (F ∘ P) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ F (P t) (p' t) := by
    have hIn : P ⁻¹' U ∈ 𝓝 (0 : ℝ) := (hP 0).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by rw [hp₀]; exact hbU))
    filter_upwards [hIn] with t ht
    have hh := ((hFU' _ ht).contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
    exact (hh.hasFDerivAt.comp_hasDerivAt t (hP t)).deriv
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hEvent.deriv_eq]
  have h := hC.deriv
  simp only [Function.comp_apply, hp₀, hdp₀, map_smul] at h
  exact h

end ForsytheCG

module

public import Mathlib

@[expose] public section


namespace ForsytheCG

/-- Signed powers of two for the explicit scalar constants in the supplement. -/
noncomputable def supplementDyadic (e : ℤ) : ℝ := (2 : ℝ) ^ e

/-- The scalar comparison in (S.6.12), and comparison with the declared
bound in (S.6.4). -/
def SupplementHopfInverseScalars : Prop :=
  let P₀ := supplementDyadic 18100000
  P₀ ^ 2 * supplementDyadic 3000000 * (1 + supplementDyadic 21200000) *
    supplementDyadic 400000 < supplementDyadic 60800001 ∧
  supplementDyadic 60800001 < supplementDyadic 70000000

/-- The radius in (S.6.6) and the scalar inequalities in (S.6.14). -/
def SupplementHopfContractionScalars : Prop :=
  let ε₀ := supplementDyadic (-500000000)
  let M_H := supplementDyadic 70000000
  let B_H := supplementDyadic 70000000
  let L_H := supplementDyadic 70000000
  let R₀ := 2 * M_H * B_H * ε₀
  R₀ = supplementDyadic (-359999999) ∧
  M_H * B_H * ε₀ = R₀ / 2 ∧
  R₀ < supplementDyadic (-350000000) ∧ R₀ < supplementDyadic (-41) ∧
  M_H * L_H * (2 * M_H * B_H + 1) * ε₀ < supplementDyadic (-219999998) ∧
  supplementDyadic (-219999998) < 1 / 4

/-- The scalar bounds in (S.7.14), (S.7.15), and (S.7.15b), with M,N
as in (S.1.1) and the stated convolution prefactor. N is used here as
a real scalar. -/
def SupplementShadowingContractionScalars : Prop :=
  let M := supplementDyadic 600000000
  let N := supplementDyadic 1200000000
  let δ_x := supplementDyadic (-81000000)
  let K_prod := supplementDyadic 100000000
  let L_nl := supplementDyadic 250000000
  let R_rem := supplementDyadic 410000000
  let C_conv := 44 * K_prod / 3
  N = M ^ 2 ∧ δ_x⁻¹ = supplementDyadic 81000000 ∧
  C_conv * (L_nl + R_rem) < supplementDyadic 510000005 ∧
  352 * K_prod / 3 * L_nl < supplementDyadic 350000009 ∧
  176 * K_prod / 3 * R_rem < supplementDyadic 510000008 ∧
  δ_x⁻¹ < M ∧ C_conv * (L_nl + R_rem) < M ∧
  352 * K_prod / 3 * L_nl < M ∧ 176 * K_prod / 3 * R_rem < M ^ 2 ∧
  C_conv * (L_nl + R_rem) / M < 1 ∧
  2 * C_conv * L_nl / M + C_conv * R_rem / M ^ 2 < 1 / 2

/-- Dyadic bounds for the factors in the Floquet and shadowing estimates. -/
def SupplementFloquetScalars : Prop :=
  let C₀ := supplementDyadic 18100003
  let ε_var := supplementDyadic (-300000000)
  let K_Fl := supplementDyadic 80000000
  let D_quad := supplementDyadic 3000000
  C₀ * ε_var * (8 + 8 / 7) < 10 * C₀ * ε_var ∧
  10 * C₀ * ε_var < supplementDyadic (-281899990) ∧
  supplementDyadic (-281899990) < 1 / 4 ∧
  4 * supplementDyadic 18100009 ^ 2 * ε_var < supplementDyadic (-263799978) ∧
  supplementDyadic 18100009 * supplementDyadic (-263799978) < supplementDyadic (-245000000) ∧
  supplementDyadic 20 * K_Fl ^ 3 * D_quad < supplementDyadic 250000000 ∧
  supplementDyadic 20 * K_Fl ^ 5 * D_quad < supplementDyadic 410000000

end ForsytheCG

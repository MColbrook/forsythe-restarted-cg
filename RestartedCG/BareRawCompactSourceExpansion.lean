module

public import RestartedCG.BareRawCompactSourceExpansionStatement
public import RestartedCG.BareRawLocalSourceData
public import RestartedCG.SourceWeightedExpansion

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareRawCompactSourceExpansion : BareRawCompactSourceExpansion := by
  intro s hs K ξ η c H w p iU Δ w₁ P Q cRaw hRaw F M hK hLocal g raw
  apply sourceWeightedExpansion s hs Δ η c (fun qa ↦ P (qa,0)) (fun qa ↦ Q (qa,0)) F M K hK
  intro y₀ hy₀
  obtain ⟨hξ,hη,hc,hH,hw,hInv,hGeometry⟩ := hLocal y₀ hy₀
  exact bareRawLocalSourceData s hs y₀ ξ η c H w hξ hη hc hH hw hInv hGeometry

end RestartedCG

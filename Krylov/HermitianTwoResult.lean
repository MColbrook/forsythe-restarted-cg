module
public import Krylov.HermitianTwo
public import Krylov.HermitianTwoContract

@[expose] public section
namespace ForsytheKrylov.Hermitian
theorem twoStep : HermitianTwoContract.TwoStep := by
  intro ι _ x hx hx0 y p
  dsimp only
  intro hu hm hh hs
  exact two_parity hx hx0 ⟨hu,fun k => ⟨⟨(hm k).1,(hm k).2.1⟩,fun q hq => (hm k).2.2 q hq.1 hq.2⟩,hh,hs⟩
end ForsytheKrylov.Hermitian

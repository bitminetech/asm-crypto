import Proofs.Secp256k1ModPow.X86Save

namespace Crypto.Secp256k1.ModPow.X86_64

open X86

structure CompletedSquare (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 63#64
  loop_registers : LoopRegisters s t
  live : t.ms = none
  value : accumulator t = Crypto.P256.ModMul.referenceValue (tableModulus s) (accumulator s) (accumulator s)
  retained : temporary t = accumulator t
  inputs : StableInputs s t
  ready : RoundReady t
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → ¬(squareSlot s).Contains p →
    t.mem.read p = s.mem.read p

theorem RoundProduct.completed {s u : Cpu} (product : RoundProduct .square s u) (ready : RoundReady s) :
    CompletedSquare s (savedSquare u) := by
  have saved := save_effect u (product.loop_registers.layout ready.layout) product.live
  have keep := product.loop_registers.trans saved.kept
  have val : accumulator (savedSquare u) =
      Crypto.P256.ModMul.referenceValue (tableModulus s) (accumulator s) (accumulator s) :=
    saved.value.trans product.value
  have frame (p : Val) (stack : ¬(nestedStack s).Contains p) (out : ¬(resultSlot s).Contains p)
      (tmp : ¬(squareSlot s).Contains p) : (savedSquare u).mem.read p = s.mem.read p :=
    (saved.frame p (by rwa [product.loop_registers.result])).trans (product.frame p stack tmp)
  have same := keep.preserved ready.layout frame
  refine ⟨?_, keep, saved.live, val, saved.retained.trans saved.value.symm, same, ?_, frame⟩
  · rw [saved.pc, product.pc, BitVec.add_assoc]
    rfl
  · refine ⟨keep.layout ready.layout, ?_, ?_, ?_⟩
    · rw [same.modulus, same.inverse]; exact ready.modulus
    · rw [same.base, same.modulus]; exact ready.baseReduced
    · rw [val, same.modulus]
      exact bound_reference _ _ _ ready.modulus.positive

end Crypto.Secp256k1.ModPow.X86_64

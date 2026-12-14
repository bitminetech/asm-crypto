import Proofs.Secp256k1ModPow.RISCVSave

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr)

structure CompletedSquare (s t : CPU) : Prop where
  pc : t.pc = s.pc + 28#64
  pointers : Pointers s t
  counter : t.reg 20 = s.reg 20
  value : accumulator t = Crypto.P256.ModMul.referenceValue (modulus s) (accumulator s) (accumulator s)
  retained : temporary t = accumulator t
  inputs : StableInputs s t
  ready : RoundReady t
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → ¬(squareSlot s).Contains p →
    t.mem.cells p = s.mem.cells p

theorem RoundProduct.completed {s u : CPU} (product : RoundProduct .square s u) (ready : RoundReady s) :
    CompletedSquare s (savedSquare u) := by
  have saved := save_effect u (product.pointers.layout ready.geometry)
  have keep := product.pointers.trans saved.kept
  have val : accumulator (savedSquare u) =
      Crypto.P256.ModMul.referenceValue (modulus s) (accumulator s) (accumulator s) :=
    saved.value.trans product.value
  have frame (p : Addr) (stack : ¬(nestedStack s).Contains p) (out : ¬(resultSlot s).Contains p)
      (tmp : ¬(squareSlot s).Contains p) : (savedSquare u).mem.cells p = s.mem.cells p :=
    (saved.frame p (by rwa [product.pointers.result_slot])).trans (product.frame p stack tmp)
  have same := keep.preserved ready.geometry frame
  refine ⟨?_, keep, saved.counter.trans product.counter, val, saved.retained.trans saved.value.symm, same, ?_, frame⟩
  · rw [saved.pc, product.pc, BitVec.add_assoc]
    rfl
  · refine ⟨keep.layout ready.geometry, ?_, ?_, ?_⟩
    · rw [same.modulus, same.inverse]; exact ready.modulo
    · rw [same.base, same.modulus]; exact ready.baseReduced
    · rw [val, same.modulus]
      exact ref_bound _ _ _ ready.modulo.positive

end Crypto.Secp256k1.ModPow.RISCV64

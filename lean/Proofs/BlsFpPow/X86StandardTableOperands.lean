import Proofs.BlsFpPow.X86StandardTableStart

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg (Words modulus)
open EthLib.Cryptography.Bls (Fp)

theorem prepare_operands {base : Val} (c : Invocation false base) {s : Cpu}
    (i : Fin 16) (starts : 2 ≤ i.val) (current : TableAt c s i.val) :
    ProductOperands c 0 (execute tableArgs s) (digitSlot i)
      (digitSlot ⟨i.val - 1, by have := i.isLt; omega⟩) (digitSlot 1) := by
  let prev : Fin 16 := ⟨i.val - 1, by have := i.isLt; omega⟩
  have args := prepare_table s i.val (by omega) current.frame.active current.cursor
  have active : (execute tableArgs s).ms = none := args.live.trans current.frame.active
  refine product_operands c 0 (digitSlot i) (digitSlot prev) (digitSlot 1)
    active (args.stack.trans current.frame.stack) ?_ ?_ ?_ ?_ ?_
  · rw [args.output, current.frame.stack, digit_slot]
  · rw [args.left, current.frame.stack, digit_slot]
  · rw [args.right, current.frame.stack, digit_slot]
    rfl
  · rw [args.memory]
    exact current.frame.external
  · change (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs (execute tableArgs s).mem (slot c.cpu (digitSlot 1)).base).value < _
    rw [args.memory, show (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs s.mem (slot c.cpu (digitSlot 1)).base).value =
      tableValue c 1 from current.entries 1 (by change 1 < i.val; omega)]
    exact (Fp.powNat (fpInput c) 1).lt

end Crypto.BlsFpPow.X86_64.Standard.StandardCall

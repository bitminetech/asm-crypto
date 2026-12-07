import Proofs.Ed25519PublicKey.RISCV64PointReturnABI
import Proofs.Ed25519PublicKey.RISCV64PublicKeyCallArgs
import Proofs.Ed25519PublicKey.RISCV64PointMulOutside
import Proofs.Ed25519PublicKey.RISCV64PointMulEntryView

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)

def expandReadyReturn (s : CPU) := runPrune (expandAfterHash s)

private theorem multiply_keeps_dst (s : CPU) :
    (execute publicKeyMultiplyCall s).reg 8#5 = s.reg 8#5 := by
  simp (config := {decide := true}) [execute, publicKeyMultiplyCall, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg]

attribute [local irreducible] execute runPrune mulLoop pointMulEntry

set_option maxRecDepth 8192 in
theorem expandReturned_abi (s : CPU) (stack : (expandAfterHash s).reg 2#5 = reservedStack s 64)
    (frame : SavedCallerReturn s (expandReadyReturn s)) :
    PointCoreABI s (expandReturned s) := by
  have pruned := runPrune_effect (expandAfterHash s)
  exact callReturn_abi s (expandReadyReturn s) 64 (pruned.stack.trans stack) frame



set_option maxRecDepth 8192 in
theorem publicKeyEncode_destination (s : CPU)
    (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (multiplied : PointCoreABI (publicKeyMultiplyEntry s) (publicKeyMultiplied s)) :
    (publicKeyEncodeEntry s).reg 10#5 = s.reg 11#5 := by
  have encoded := publicKeyEncode_callArgs s
  have multiplyArg := multiply_keeps_dst (publicKeyExpanded s)
  exact encoded.1.trans ((multiplied.regs ⟨1, by decide⟩).trans
    (multiplyArg.trans ((expanded.regs ⟨1, by decide⟩).trans (publicKeyExpand_callArgs s).1)))

end Crypto.Ed25519.PublicKey.RISCV64

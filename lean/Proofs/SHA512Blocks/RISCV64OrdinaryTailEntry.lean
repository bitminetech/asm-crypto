import Proofs.SHA512Blocks.RISCV64OrdinaryBlockAdmission

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.SHA512Block.RISCV64 (scalar)
open Crypto.Reference.SHA512Block (Word)

structure SubcallABI (s out : CPU) : Prop where
  pc : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

set_option maxRecDepth 8192 in
theorem Subcall.abi {s : CPU} {count : Word} (call : Subcall s count) : SubcallABI s (returned s count.toNat) := by
  let blocks := argumentBlocks (snapshot s count)
  have size : blocks.length = count.toNat := Crypto.Reference.SHA512Blocks.readBlocks_length _ _
  have fits : blocks.length < 2^64 := size ▸ count.isLt
  have ready := admitted_inputs call.operands
  have counter := admitted_count call.operands
  have pc := runCompressor_returns s blocks fits ready counter call.operands.hashApart call.returnEven
  have stack := runCompressor_stack s blocks fits ready counter
  have saved := runCompressor_saved s blocks fits ready counter call.operands.hashApart
  exact ⟨size ▸ pc, size ▸ stack, size ▸ saved⟩

namespace Caller

private theorem buffersSurvive (s : CPU) :
    let out := execute fullBuffersCode s
    out.reg 8#5 = s.reg 8#5 ∧ out.reg 18#5 = s.reg 18#5 ∧
      out.reg 9#5 = s.reg 9#5 + (s.reg 12#5 <<< 7) := by
  simp (config := {decide := true}) [fullBuffersCode, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_comm]

private theorem callSurvives (s : CPU) :
    (directEntry s).reg 8#5 = s.reg 8#5 ∧ (directEntry s).reg 18#5 = s.reg 18#5 ∧
      (directEntry s).reg 9#5 = s.reg 9#5 := by
  simp (config := {decide := true}) [directEntry, directCallCode, storeCount, pointCount,
    countDispatch, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.advance, CPU.put, CPU.write, CPU.reg]

private theorem countSizeShift (n : Addr) :
    n <<< 7 = BitVec.ofNat 64 (128 * n.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  congr 1
  omega

structure OrdinaryTailEntry (base : Addr) (c : Invocation base) : Prop where
  pc : (afterBlocks (updateEntry c.view)).pc = base + 338#64
  stack : (afterBlocks (updateEntry c.view)).reg 2#5 = c.view.reg 2#5 - 432#64
  context : (afterBlocks (updateEntry c.view)).reg 8#5 = c.view.reg 2#5 - 320#64
  length : (afterBlocks (updateEntry c.view)).reg 18#5 = BitVec.ofNat 64 c.message.bytes.size
  source : (afterBlocks (updateEntry c.view)).reg 9#5 =
    c.view.reg 10#5 + BitVec.ofNat 64 (c.message.offset + 128 * (c.message.bytes.size / 128))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ordinaryTailEntry {base : Addr} (c : Invocation base) : OrdinaryTailEntry base c := by
  let entry := updateEntry c.view
  let prep := fullPrepared entry
  let core := fullEntry entry
  let n := fullCount entry
  have gate := ordinaryUpdateGate_view c
  have count := logicalCountSize c
  by_cases empty : n = 0#64
  · have length : c.message.bytes.size / 128 = 0 := count.symm.trans (congrArg BitVec.toNat empty)
    have path : afterBlocks entry = gated entry := if_pos empty
    have src : (gated entry).reg 9#5 =
        c.view.reg 10#5 + BitVec.ofNat 64 (c.message.offset + 128 * (c.message.bytes.size / 128)) := by
      rw [length, Nat.mul_zero, Nat.add_zero]
      exact gate.source
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [show updateEntry c.view = entry from rfl, path]
    · exact gate.cursor.trans (if_pos empty)
    · exact gate.stack
    · exact gate.context
    · exact gate.length
    · exact src
  · have path : afterBlocks entry = returned core n.toNat := if_neg empty
    have dispatch := ordinaryBlockDispatch c empty
    have abi := (ordinaryBlockSubcall c empty).abi
    have buffer := buffersSurvive (gated entry)
    have call := callSurvives prep
    have ctx : (returned core n.toNat).reg 8#5 = c.view.reg 2#5 - 320#64 :=
      (abi.saved 1).trans (call.1.trans (buffer.1.trans gate.context))
    have len : (returned core n.toNat).reg 18#5 = BitVec.ofNat 64 c.message.bytes.size :=
      (abi.saved 3).trans (call.2.1.trans (buffer.2.1.trans gate.length))
    have src : (returned core n.toNat).reg 9#5 =
        c.view.reg 10#5 + BitVec.ofNat 64 (c.message.offset + 128 * (c.message.bytes.size / 128)) := by
      have flow : (returned core n.toNat).reg 9#5 = (gated entry).reg 9#5 + (n <<< 7) :=
        (abi.saved 2).trans (call.2.2.trans buffer.2.2)
      rw [flow, show (gated entry).reg 9#5 = _ from gate.source, countSizeShift _,
        show n.toNat = _ from count, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [show updateEntry c.view = entry from rfl, path]
    · exact abi.pc.trans dispatch.link
    · exact abi.stack.trans dispatch.stack
    · exact ctx
    · exact len
    · exact src

end Caller
end Crypto.SHA512Blocks.RISCV64

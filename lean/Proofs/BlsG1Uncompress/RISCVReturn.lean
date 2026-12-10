import Proofs.BlsG1Uncompress.RISCVEntry
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op run_keeps_register)
open Crypto.BlsFp2Sgn0.RISCV64 (execute execute_append lift_execute)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_stack caller_return_memory)

def statusOp (ok : Bool) : Op := insn (.addi 10 0 (if ok then 0 else 10)) 2

def finish (ok : Bool) : List Op := statusOp ok :: (callerLeave 208).map Op.core

def returned (ok : Bool) (s : CPU) : CPU := execute (finish ok) s

theorem finish_code (ok : Bool) : finish ok <:+: code := by
  cases ok <;> decide +kernel

theorem status_effect (ok : Bool) (s : CPU) :
    (statusOp ok).step s = (s.advance 2).put 10#5 (if ok then 0#64 else 10#64) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  cases ok <;> simp [statusOp, insn, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]

private theorem returned_exec (ok : Bool) (s : CPU) :
    returned ok s = Crypto.Poly1305.RISCV64.execute (callerLeave 208) ((statusOp ok).step s) := by
  unfold returned finish
  change execute ([statusOp ok] ++ (callerLeave 208).map Op.core) s = _
  rw [execute_append, lift_execute]
  rfl

theorem returned_address (ok : Bool) (s : CPU) :
    (returned ok s).pc = s.mem.read64 (s.reg 2#5 + 208#64) &&& ~~~(1#64) := by
  let t := (s.advance 2).put 10#5 (if ok then 0#64 else 10#64)
  have sp : t.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have mem : t.mem = s.mem := rfl
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_pc, status_effect]
  change t.mem.read64 (t.reg 2#5 + 208#64) &&& ~~~(1#64) = _
  rw [sp, mem]

theorem returned_saved (ok : Bool) (s : CPU) (slot : Crypto.HMACSHA256.RISCV64.FrameSlot)
    (present : slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots) :
    (returned ok s).reg slot.register =
      s.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 208 s slot) := by
  let t := (s.advance 2).put 10#5 (if ok then 0#64 else 10#64)
  have sp : t.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have mem : t.mem = s.mem := rfl
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_slot _ _ _ present, status_effect]
  change t.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 208 t slot) = _
  rw [mem, Crypto.Poly1305.RISCV64.frameSlotAddress, sp]
  rfl

theorem returned_effect (ok : Bool) (s : CPU) :
    (returned ok s).reg 10#5 = (if ok then 0#64 else 10#64) ∧
    (returned ok s).reg 2#5 = s.reg 2#5 + 320#64 ∧
    (returned ok s).mem = s.mem := by
  let mid := (statusOp ok).step s
  have exec : returned ok s = Crypto.Poly1305.RISCV64.execute (callerLeave 208) mid := by
    unfold returned finish
    change execute ([statusOp ok] ++ (callerLeave 208).map Op.core) s = _
    rw [execute_append, lift_execute]
    rfl
  have saved : ∀ op ∈ (callerLeave 208).map Op.core, op.registerTarget ≠ some 10#5 := by decide +kernel
  have midStack : mid.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [mid, status_effect, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have midMemory : mid.mem = s.mem := by simp [mid, status_effect, CPU.put, CPU.advance]
  refine ⟨?_, ?_, ?_⟩
  · rw [exec, ← lift_execute]
    change (Crypto.AES128CTR.RISCV64.runDecoded ((callerLeave 208).map Op.core) mid).reg 10#5 = _
    rw [run_keeps_register _ _ _ saved]
    simp (config := {decide := true}) [mid, status_effect, Crypto.RISCV64.reg_put]
  · rw [exec, caller_return_stack, midStack]
  · rw [exec, caller_return_memory, midMemory]

/-- Entry registers are restored from the same spill area through both epilogues. -/
structure RestoredSlots (frame : Addr) (out : CPU) : Prop where
  address : out.pc = out.mem.read64 (frame + 208#64) &&& ~~~(1#64)
  register : ∀ slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots, out.reg slot.register =
    out.mem.read64 (frame + Crypto.Poly1305.RISCV64.savedOffset 208 slot)

theorem restored_slots (ok : Bool) (s : CPU) {frame : Addr} (stack : s.reg 2#5 = frame) :
    RestoredSlots frame (returned ok s) := by
  have mem := (returned_effect ok s).2.2
  refine ⟨?_, ?_⟩
  · rw [returned_address, mem, stack]
  · intro slot hit
    rw [returned_saved ok s slot hit, mem, Crypto.Poly1305.RISCV64.frameSlotAddress, stack]

end Crypto.BlsG1Uncompress.RISCV64

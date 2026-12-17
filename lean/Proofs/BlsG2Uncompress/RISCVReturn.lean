import Proofs.BlsG2Uncompress.RISCVEntry
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op run_keeps_register)
open Crypto.BlsFp2Sgn0.RISCV64 (execute execute_append lift_execute)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_stack caller_return_memory)

def statusOp (ok : Bool) : Op := insn (.addi 10 0 (if ok then 0 else 10)) 2

open Crypto.Poly1305.RISCV64 (scalar savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

private def loads : List Crypto.Poly1305.RISCV64.Op :=
  frameSlots.map fun slot => scalar (.load .double slot.register 2#5 (savedOffset 400 slot)) 2

/-- Restoring 512 bytes requires an uncompressed ADDI. The return reads the
    restored link, so the wider ADDI does not change the final PC. -/
def leave : List Crypto.Poly1305.RISCV64.Op :=
  loads ++ [scalar (.addi 2#5 2#5 512#64) 4, scalar .ret 2]

set_option maxHeartbeats 1000000 in
theorem leave_effect (s : CPU) :
    Crypto.Poly1305.RISCV64.execute leave s = Crypto.Poly1305.RISCV64.execute (callerLeave 400) s := by
  change Crypto.Poly1305.RISCV64.execute (loads ++ _) s =
    Crypto.Poly1305.RISCV64.execute (loads ++ [scalar (.addi 2#5 2#5 512#64) 2, scalar .ret 2]) s
  rw [Crypto.Poly1305.RISCV64.execute_append, Crypto.Poly1305.RISCV64.execute_append]
  generalize Crypto.Poly1305.RISCV64.execute loads s = t
  rfl

def finish (ok : Bool) : List Op := statusOp ok :: leave.map Op.core

def returned (ok : Bool) (s : CPU) : CPU := execute (finish ok) s

theorem return_shapes :
    (code.drop 158).take 16 = finish true ∧ code.drop 174 = finish false := by
  decide +kernel

theorem finish_code (ok : Bool) : finish ok <:+: code := by
  cases ok <;> decide +kernel

theorem status_effect (ok : Bool) (s : CPU) :
    (statusOp ok).step s = (s.advance 2).put 10#5 (if ok then 0#64 else 10#64) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  cases ok <;> simp [statusOp, insn, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]

private theorem returned_exec (ok : Bool) (s : CPU) :
    returned ok s = Crypto.Poly1305.RISCV64.execute (callerLeave 400) ((statusOp ok).step s) := by
  unfold returned finish
  change execute ([statusOp ok] ++ leave.map Op.core) s = _
  rw [execute_append, lift_execute, leave_effect]
  rfl

theorem returned_address (ok : Bool) (s : CPU) :
    (returned ok s).pc = s.mem.read64 (s.reg 2#5 + 400#64) &&& ~~~(1#64) := by
  let t := (s.advance 2).put 10#5 (if ok then 0#64 else 10#64)
  have sp : t.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have mem : t.mem = s.mem := rfl
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_pc, status_effect]
  change t.mem.read64 (t.reg 2#5 + 400#64) &&& ~~~(1#64) = _
  rw [sp, mem]

theorem returned_saved (ok : Bool) (s : CPU) (slot : Crypto.HMACSHA256.RISCV64.FrameSlot)
    (present : slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots) :
    (returned ok s).reg slot.register =
      s.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 400 s slot) := by
  let t := (s.advance 2).put 10#5 (if ok then 0#64 else 10#64)
  have sp : t.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [t, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have mem : t.mem = s.mem := rfl
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_slot _ _ _ present, status_effect]
  change t.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 400 t slot) = _
  rw [mem, Crypto.Poly1305.RISCV64.frameSlotAddress, sp]
  rfl

theorem returned_effect (ok : Bool) (s : CPU) :
    (returned ok s).reg 10#5 = (if ok then 0#64 else 10#64) ∧
    (returned ok s).reg 2#5 = s.reg 2#5 + 512#64 ∧
    (returned ok s).mem = s.mem := by
  let mid := (statusOp ok).step s
  have exec : returned ok s = Crypto.Poly1305.RISCV64.execute (callerLeave 400) mid := by
    exact returned_exec ok s
  have saved : ∀ op ∈ (callerLeave 400).map Op.core, op.registerTarget ≠ some 10#5 := by decide +kernel
  have midStack : mid.reg 2#5 = s.reg 2#5 := by
    simp (config := {decide := true}) [mid, status_effect, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have midMemory : mid.mem = s.mem := by simp [mid, status_effect, CPU.put, CPU.advance]
  refine ⟨?_, ?_, ?_⟩
  · rw [exec, ← lift_execute]
    change (Crypto.AES128CTR.RISCV64.runDecoded ((callerLeave 400).map Op.core) mid).reg 10#5 = _
    rw [run_keeps_register _ _ _ saved]
    simp (config := {decide := true}) [mid, status_effect, Crypto.RISCV64.reg_put]
  · rw [exec, caller_return_stack, midStack]
  · rw [exec, caller_return_memory, midMemory]

/-- Entry registers are restored from the same spill area through both epilogues. -/
structure RestoredSlots (frame : Addr) (out : CPU) : Prop where
  address : out.pc = out.mem.read64 (frame + 400#64) &&& ~~~(1#64)
  register : ∀ slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots, out.reg slot.register =
    out.mem.read64 (frame + Crypto.Poly1305.RISCV64.savedOffset 400 slot)

theorem restored_slots (ok : Bool) (s : CPU) {frame : Addr} (stack : s.reg 2#5 = frame) :
    RestoredSlots frame (returned ok s) := by
  have mem := (returned_effect ok s).2.2
  refine ⟨?_, ?_⟩
  · rw [returned_address, mem, stack]
  · intro slot hit
    rw [returned_saved ok s slot hit, mem, Crypto.Poly1305.RISCV64.frameSlotAddress, stack]

#print axioms leave_effect
#print axioms return_shapes
#print axioms finish_code
#print axioms status_effect
#print axioms returned_address
#print axioms returned_saved
#print axioms returned_effect
#print axioms restored_slots

end Crypto.BlsG2Uncompress.RISCV64

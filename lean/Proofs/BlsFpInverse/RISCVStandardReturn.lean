import Proofs.BlsFpInverse.RISCVStandardPowered
import Proofs.BlsFpSqrt.RISCVReturn
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64
open Crypto.BlsFpSqrt.RISCV64 (setStatus reported report)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.AES128CTR.RISCV64 (run_core run_keeps_register)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def finish : List Op := setStatus 0 :: callerLeave 0

theorem finish_checked : checkFragment tailImage 0 finish = true := by decide +kernel

def finished (s : CPU) : CPU := execute finish s

theorem finish_execution (s : CPU) : finished s = execute (callerLeave 0) (reported s 0) := by
  simp only [finished, finish, execute, List.foldl_cons, report]

theorem restored_slot {base : Addr} {c : Invocation base} {s : CPU} (atTail : Powered c s)
    (slot : FrameSlot) (member : slot ∈ frameSlots) :
    s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * slot.index)) =
      c.cpu.reg slot.register := by
  have within := slot_index slot member
  have agree : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * slot.index)) =
      (powerEntry c.cpu).mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * slot.index)) := by
    apply read64_eq_of_cells
    intro (j : Fin 8)
    apply atTail.saved
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (saved_valid c) _ (by
      change 8 * slot.index + j.val < 104
      have := j.isLt
      omega)
  rw [agree, power_memory, (prepare c.cpu).memory, ← saved_base]
  have restore := writeWords_word c.cpu.mem (savedArea c.cpu).base
    (fun i => c.cpu.reg (frameSlot i).register) 13 slot.index within (by decide)
  have checked : ∀ place ∈ frameSlots, frameSlot place.index = place := by decide +kernel
  have exactSlot := checked slot member
  simpa only [exactSlot] using restore

theorem reported_stack (s : CPU) : (reported s 0).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) only [reported, Crypto.RISCV64.reg_put, if_false,
    Crypto.RISCV64.reg_advance]

theorem slot_address {base : Addr} {c : Invocation base} {s : CPU} (atTail : Powered c s)
    (slot : FrameSlot) :
    frameSlotAddress 0 (reported s 0) slot = (savedArea c.cpu).base + BitVec.ofNat 64 (8 * slot.index) := by
  unfold frameSlotAddress savedOffset
  rw [reported_stack, atTail.stack, saved_base, Nat.zero_add]

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : (readLimbs out.mem (outputArea c.cpu).base).value = inverseValue c.cpu
  code : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem serial_result {base : Addr} {c : Invocation base} {s : CPU} (atTail : Powered c s) :
    SerialResult c (finished s) := by
  have mem : (finished s).mem = s.mem := by
    rw [finish_execution, caller_return_memory]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, fun p stack output => ?_⟩
  · rw [mem]
    exact atTail.value
  · rw [finish_execution, ← run_core (callerLeave 0)]
    have keep := run_keeps_register ((callerLeave 0).map .core) (reported s 0) 10#5 (by
      intro op member
      have checked : (((callerLeave 0).map Crypto.AES128CTR.RISCV64.Op.core).all
        (fun op => decide (op.registerTarget ≠ some 10#5))) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp checked op member))
    rw [keep]
    simp (config := {decide := true}) only [reported, Crypto.RISCV64.reg_put, if_true, if_false]
  · rw [finish_execution, caller_return_pc, reported_stack]
    have sp := atTail.stack
    rw [sp, ← saved_base]
    have incoming := restored_slot atTail (frameSlot 0) (by decide)
    change s.mem.read64 ((savedArea c.cpu).base + 0#64) = c.cpu.reg 1#5 at incoming
    rw [show (reported s 0).mem = s.mem from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, incoming]
    exact aligned_link _ c.returnAligned
  · rw [finish_execution, caller_return_stack, reported_stack, atTail.stack]
    change c.cpu.reg 2#5 - 112#64 + 112#64 = _
    rw [BitVec.sub_add_cancel]
  · intro i
    have member : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
    rw [finish_execution, caller_return_slot _ _ _ (member i), slot_address atTail]
    exact restored_slot atTail _ (member i)
  · rw [mem]
    exact atTail.frame p stack output

end Crypto.BlsFpInverse.RISCV64.Standard

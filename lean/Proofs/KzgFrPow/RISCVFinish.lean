import Proofs.KzgFrPow.RISCVResultFrame

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

private theorem saved_slot_inside (s : CPU) (offset : Nat) (r : Region) (valid : r.Valid)
    (baseEq : r.base = s.reg 2#5 + BitVec.ofNat 64 offset) (size : r.bytes = 104) (i : Fin 104) :
    r.Contains (s.reg 2#5 + BitVec.ofNat 64 (offset + i.val)) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← baseEq]
  exact caller_region_contains_offset r valid i.val (size.symm ▸ i.isLt)

private theorem frame_reads {base : Addr} (c : Invocation base) (s : CPU)
    {events : List (List Access)} (path : LinkedReplay base c.cpu events s)
    (offset : Nat) (r : Region) (valid : r.Valid) (size : r.bytes = 104)
    (baseEq : r.base = s.reg 2#5 + BitVec.ofNat 64 offset)
    (aligned : r.base.toNat % 8 = 0) (inside : ∀ p, r.Contains p → (totalStack c.cpu).Contains p)
    (i : Fin 13) :
    (Access.read (s.reg 2#5 + BitVec.ofNat 64 (offset + 8 * i.val)) .double).permitted s.mem = true := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← baseEq]
  exact path.keeps_access _ (read_access c.cpu.mem r valid aligned
    (fun p h => c.stackRead p (inside p h)) (8 * i.val) (by omega) (by rw [size]; have := i.isLt; omega))


def statusWritten (s : CPU) := statusZero.step (callerOutput s)
def serial (s : CPU) := afterFrame 96 (statusWritten s)

attribute [local irreducible] callerOutput readyScan powerFrame afterBody Arm64.Memory.read64

theorem status_effect (s : CPU) :
    statusZero.step s = {(s.put 10#5 0) with pc := s.pc + 2#64} := rfl

private theorem status_memory (s : CPU) : (statusZero.step s).mem = s.mem := by
  rw [status_effect]
  rfl

theorem Invocation.power_return_slot {base : Addr} (c : Invocation base) :
    (powerSaved c.cpu).base = (callerOutput c.cpu).reg 2#5 + 96#64 := by
  rw [power_saved_base, c.output_pointer.2, c.body.stack, c.scan_registers.2.2.1, power_frame_sp]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def beforePowerReturnEvents (s : CPU) := (enterScanEvents s ++ callerBodyEvents s) ++ callerOutputEvents s

theorem Invocation.before_power_return {base : Addr} (c : Invocation base) :
    LinkedReplay base c.cpu (beforePowerReturnEvents c.cpu) (callerOutput c.cpu) :=
  (c.initialize.append c.body.trace).append c.copy_out

private theorem Invocation.status_path {base : Addr} (c : Invocation base) :
    LinkedReplay base (callerOutput c.cpu) (observations [statusZero] (callerOutput c.cpu)) (statusWritten c.cpu) := by
  have ran := c.before_power_return
  exact fragment_replay frame_checked.2.1 c.output_pointer.1 (ran.keeps_code c.code)
    (ran.keeps_exec (c.code_grants .power)) ⟨rfl, trivial⟩

theorem Invocation.status_sp {base : Addr} (c : Invocation base) :
    (statusWritten c.cpu).reg 2#5 = (callerOutput c.cpu).reg 2#5 := by
  change (statusZero.step (callerOutput c.cpu)).reg 2#5 = _
  rw [status_effect]
  change ((callerOutput c.cpu).put 10#5 0).reg 2#5 = _
  rw [Crypto.RISCV64.reg_put]; rfl

theorem Invocation.after_status {base : Addr} (c : Invocation base) :
    (statusWritten c.cpu).pc = base + 0xe8#64 := by
  change (statusZero.step (callerOutput c.cpu)).pc = _
  rw [status_effect]
  change (callerOutput c.cpu).pc + 2#64 = _
  rw [c.output_pointer.1, BitVec.add_assoc]; rfl

def finishEvents (s : CPU) := observations [statusZero] (callerOutput s) ++ observations (epilogue 96) (statusWritten s)

private theorem Invocation.power_return_replay {base : Addr} (c : Invocation base) :
    LinkedReplay base (callerOutput c.cpu) (finishEvents c.cpu) (serial c.cpu) := by
  let m := statusWritten c.cpu
  have baseEq : (powerSaved c.cpu).base = m.reg 2#5 + BitVec.ofNat 64 96 := by
    rw [show m.reg 2#5 = _ from c.status_sp]; exact c.power_return_slot
  have baseAlign : (powerSaved c.cpu).base.toNat % 8 = 0 := by
    rw [c.power_return_slot]
    exact Crypto.Poly1305.RISCV64.aligned_add _ 96#64
      (by rw [c.output_pointer.2, c.body.stack, c.scan_registers.2.2.1]; exact c.local_stack_aligned) (by decide)
  have before := c.before_power_return.append c.status_path
  have readable := frame_reads c m before 96 (powerSaved c.cpu) (power_save_valid c) rfl baseEq
    baseAlign (power_save_contains c)
  exact c.status_path.append (exit_path c.after_status (before.keeps_code c.code)
    (before.keeps_exec (c.code_grants .power)) readable)

private theorem Invocation.saved_word {base : Addr} (c : Invocation base) (i : Fin 13) :
    (statusWritten c.cpu).mem.read64 ((statusWritten c.cpu).reg 2#5 + BitVec.ofNat 64 (96 + 8 * i.val)) =
      saveValue c.cpu i.val := by
  rw [c.status_sp, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 96 = 96#64 from rfl, ← c.power_return_slot]
  have status_same : (statusWritten c.cpu).mem = (callerOutput c.cpu).mem :=
    status_memory (callerOutput c.cpu)
  rw [status_same]
  have same : (callerOutput c.cpu).mem.read64 ((powerSaved c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (powerFrame c.cpu).mem.read64 ((powerSaved c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.power_saved_cell _ (caller_region_contains_offset _ (power_save_valid c) _
      (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega))
  rw [same, saved_words]
  exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ _ _ i.isLt (by decide)

private theorem restore_reg (s : CPU) (i : Fin 13) :
    (afterFrame 96 s).reg (saved[i.val]?.getD 0) =
      s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (96 + 8 * i.val)) := by
  fin_cases i <;>
    simp (config := {decide := true}) [afterFrame, restoredWords, saved, loadWord, CPU.reg, CPU.put]

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  status : out.reg 10#5 = 0
  saved : ∀ i : Fin 13, out.reg (RISCV64.saved[i.val]?.getD 0) = c.cpu.reg (RISCV64.saved[i.val]?.getD 0)
  result : (readLimbs out.mem (resultArea c.cpu).base).value = answer c.cpu
  frame : ∀ p, ¬(totalStack c.cpu).Contains p → ¬(resultArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def serialEvents (s : CPU) := beforePowerReturnEvents s ++ finishEvents s

theorem Invocation.serial_result {base : Addr} (c : Invocation base) :
    LinkedReplay base c.cpu (serialEvents c.cpu) (serial c.cpu) ∧ SerialResult c (serial c.cpu) := by
  have position : (serial c.cpu).pc = c.cpu.reg 1#5 := by
    change ((statusWritten c.cpu).mem.read64 ((statusWritten c.cpu).reg 2#5 + 96#64) &&& (-2#64)) = _
    have link : (statusWritten c.cpu).mem.read64 ((statusWritten c.cpu).reg 2#5 + 96#64) = c.cpu.reg 1#5 := c.saved_word 0
    rw [link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAligned
  have stack : (serial c.cpu).reg 2#5 = c.cpu.reg 2#5 := by
    change ((restoredWords 96 (statusWritten c.cpu)).put 2#5 ((statusWritten c.cpu).reg 2#5 + 208#64)).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put, if_pos rfl, c.status_sp, c.output_pointer.2, c.body.stack, c.scan_registers.2.2.1,
      power_frame_sp, BitVec.sub_add_cancel, if_neg (by decide : (2#5 : Reg) ≠ 0)]
  have status : (serial c.cpu).reg 10#5 = 0 := by
    have keep (s : CPU) : (afterFrame 96 s).reg 10#5 = s.reg 10#5 := by
      simp (config := {decide := true}) [afterFrame, restoredWords, saved, loadWord, CPU.reg, CPU.put]
    change (afterFrame 96 (statusWritten c.cpu)).reg 10#5 = _
    rw [keep]
    change ((callerOutput c.cpu).put 10#5 0).reg 10#5 = _
    rw [Crypto.RISCV64.reg_put]; rfl
  have mem : (serial c.cpu).mem = (callerOutput c.cpu).mem := by
    have stable (s : CPU) : (afterFrame 96 s).mem = s.mem := rfl
    exact (stable (statusWritten c.cpu)).trans (status_memory (callerOutput c.cpu))
  refine ⟨c.before_power_return.append c.power_return_replay, ⟨position, stack, status, ?_, ?_, ?_⟩⟩
  · intro i
    exact (restore_reg (statusWritten c.cpu) i).trans (c.saved_word i)
  · rw [mem]; exact c.copied_value
  · intro p stack result
    rw [mem]
    exact (c.power_cell p (fun h => stack (c.operand_contains p h)) result).trans (c.entry_cell p stack)

end Crypto.Kzg.FrPow.RISCV64

import Proofs.BlsFp2Mul.RISCVCopyPath
import Proofs.BlsFp2Mul.ScalarCopy
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core observations run_keeps_register)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_pc caller_return_stack caller_return_slot
  caller_return_memory frameSlotAddress savedOffset savedBase align_link)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlots)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (copied_outside)

def copiedState (s : CPU) := afterCopy (bodyState s 8)

def complete (s : CPU) := runDecoded ((callerLeave 192).map .core) (copiedState s)

def trace (s : CPU) : List (List Access) :=
  (bodyEvents s 8 ++ copyTrace (bodyState s 8)) ++ observations ((callerLeave 192).map .core) (copiedState s)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : (coeffs out.mem (layout c.cpu).destination).values =
    reference (coeffs c.cpu.mem (layout c.cpu).left).bytes (coeffs c.cpu.mem (layout c.cpu).right).bytes
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4
  memory : ∀ p, (parameters c.cpu).protected p → ¬ (parameters c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem keeps_site (site : CallSite) (s : CPU) (r : Reg) (held : r = 3 ∨ r = 4) :
    (executeSite site s).reg r = s.reg r := by
  have args : (actualArgs site s).reg r = s.reg r := by
    change (runDecoded (operationArgs site) s).reg r = _
    apply run_keeps_register
    rcases held with rfl | rfl <;> cases site <;> decide +kernel
  have inside : (actualEntry site s).reg r = (actualArgs site s).reg r := by
    apply call_register
    rcases held with rfl | rfl <;> decide
  have leaves : (executeSite site s).reg r = (actualEntry site s).reg r := by
    unfold executeSite
    apply run_keeps_register
    rcases held with rfl | rfl <;> cases site <;> decide +kernel
  exact leaves.trans (inside.trans args)

private theorem keeps_body (s : CPU) (n : Nat) (r : Reg) (held : r = 3 ∨ r = 4) :
    (bodyState s n).reg r = s.reg r := by
  induction n with
  | zero =>
    change (runDecoded savePointers s).reg r = _
    apply run_keeps_register
    rcases held with rfl | rfl <;> decide +kernel
  | succ n ih =>
    rw [bodyState]
    split
    · exact (keeps_site _ _ _ held).trans ih
    · exact ih

private theorem keeps_copy (s : CPU) (r : Reg) (held : r = 3 ∨ r = 4) :
    (afterCopy s).reg r = s.reg r := by
  have setup : (prepareCopy s).reg r = s.reg r := by
    unfold prepareCopy
    apply run_keeps_register
    rcases held with rfl | rfl <;> decide +kernel
  have step (p : CPU) :
      (runDecoded Crypto.BlsFp12Conjugate.RISCV64.copyLoop p).reg r = p.reg r := by
    apply run_keeps_register
    rcases held with rfl | rfl <;> decide +kernel
  have copyPrefix (i : Nat) :
      (Crypto.BlsFp12Conjugate.RISCV64.runCopy (prepareCopy s) i).reg r = s.reg r := by
    induction i with
    | zero => exact setup
    | succ k ih =>
      rw [Crypto.BlsFp12Conjugate.RISCV64.runCopy, step]
      exact ih
  exact copyPrefix 6

theorem complete_platform (s : CPU) (r : Reg) (held : r = 3 ∨ r = 4) :
    (complete s).reg r = s.reg r := by
  have epilogue : (complete s).reg r = (copiedState s).reg r := by
    unfold complete
    apply run_keeps_register
    rcases held with rfl | rfl <;> decide +kernel
  exact epilogue.trans ((keeps_copy (bodyState s 8) r held).trans (keeps_body s 8 r held))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem full_execution {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (trace c.cpu) (complete c.cpu) ∧ NativeResult c (complete c.cpu) := by
  let body := bodyState c.cpu 8
  let copied := copiedState c.cpu
  obtain ⟨before, facts⟩ := body_run c 8 (by decide)
  obtain ⟨tail, returns⟩ := copy_result c body facts.pointers facts.pc (before.keeps_placed c.placed)
    (before.keeps_permissions c.grants)
  have through := before.append tail
  have finishPath := leave_wrapper (through.keeps_placed c.placed)
    (through.keeps_permissions c.grants) returns.pc returns.sp
  have path : Path c.cpu c.cpu (trace c.cpu) (complete c.cpu) := through.append finishPath
  have exit : complete c.cpu = Crypto.Poly1305.RISCV64.execute (callerLeave 192) copied := run_core _ _
  have eqBase : (layout c.cpu).work + 192#64 = savedBase c.cpu := by
    change (c.cpu.reg 2 - 304#64) + 192#64 = c.cpu.reg 2 - 112#64
    bv_omega
  have copiedMem : copied.mem = _ := returns.memory
  have copiedSP : copied.reg 2#5 = (layout c.cpu).work := returns.sp
  have regWord (i : Fin 13) :
      copied.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        c.cpu.reg (frameSlot i.val).register := by
    have valid : (fieldRegion ((layout c.cpu).destination + 48#64)).Valid :=
      coeff_valid (layout c.cpu).destination (layout_valid c).output (1 : Fin 2)
    have frame : copied.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        (spillMemory c.cpu).read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells _
      intro j
      have belongs : (parentSpill c.cpu).Contains
          (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
        rw [← frame_base c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ (parent_valid c) _ (by
          change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
      rw [copiedMem]
      apply Eq.trans (copied_outside body.mem ((layout c.cpu).destination + 48#64)
      ((layout c.cpu).work + 96#64) 6 valid _ ?_) (facts.saved _ belongs)
      intro touched
      exact c.stackSepResult _ ⟨inside_parent c belongs, coeff_inside _ c.resultValid 1 _ touched⟩
    exact frame.trans (writeWords_word c.cpu.mem (savedBase c.cpu)
      (fun j => c.cpu.reg (frameSlot j).register) 13 i.val i.isLt (by decide))
  have finalMemory : (complete c.cpu).mem = copied.mem := by
    rw [exit, caller_return_memory]
  refine ⟨path, ⟨?_, ?_, ?_, ?_, ⟨complete_platform _ 3 (Or.inl rfl), complete_platform _ 4 (Or.inr rfl)⟩, ?_⟩⟩
  · rw [finalMemory, copiedMem, copy_values (layout_valid c)]
    have value : currentSlots body.mem (layout c.cpu) = _ := facts.values
    rw [value]
    exact slots_finish _ _ _
  · rw [exit, caller_return_pc, copiedSP, eqBase]
    have link : copied.mem.read64 (savedBase c.cpu) = c.cpu.reg 1 := by
      have stated : copied.mem.read64 (savedBase c.cpu + 0#64) = c.cpu.reg 1 := regWord 0
      simpa only [BitVec.add_zero] using stated
    rw [link]
    exact align_link _ c.alignedReturn
  · rw [exit, caller_return_stack, copiedSP]
    change (c.cpu.reg 2#5 - 304#64) + 304#64 = c.cpu.reg 2#5
    exact BitVec.sub_add_cancel _ _
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr i.isLt, rfl⟩
    rw [exit, caller_return_slot _ _ _ member, frameSlotAddress, savedOffset, copiedSP, frameSlot_index i]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, eqBase]
    exact regWord i
  · intro p _ outside
    exact (path.outer_frame c.authority).2 p outside

end Crypto.BlsFp2Mul.RISCV64

import Proofs.BlsFp2MulFp.RISCVBody
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFp2MulFp.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core observations run_keeps_register)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_pc caller_return_stack caller_return_slot
  caller_return_memory frameSlotAddress savedOffset savedBase align_link)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlots)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slices_disjoint slice)
open Crypto.BlsFp2Mul (fieldRegion coeff_inside coeffs)
open Crypto.BlsFp2MulFp.ARM64 (Destination)

def complete (s : CPU) := runDecoded ((callerLeave 0).map .core) (afterBody s)

def trace (s : CPU) : List (List Access) := bodyEvents s ++ observations ((callerLeave 0).map .core) (afterBody s)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : (coeffs out.mem (layout c.cpu).output).values =
    reference (coeffs c.cpu.mem (layout c.cpu).input).bytes
      (BlsFpNeg.ARM64.readWords c.cpu.mem (layout c.cpu).scalar).bytes
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4
  memory : ∀ p, (parameters c.cpu).protected p → ¬ (parameters c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem keeps_site (site : Site) (s : CPU) (r : Reg) (held : r = 3 ∨ r = 4) :
    (resultState site s).reg r = s.reg r := by
  have args : (actualArgs site s).reg r = s.reg r := by
    change (runDecoded (arguments site) s).reg r = _
    apply run_keeps_register
    rcases held with rfl | rfl <;> cases site <;> decide +kernel
  have inside : (actualEntry site s).reg r = (actualArgs site s).reg r := by
    apply call_register
    rcases held with rfl | rfl <;> decide
  have leaves : (resultState site s).reg r = (actualEntry site s).reg r := by
    unfold resultState
    apply run_keeps_register
    rcases held with rfl | rfl <;> cases site <;> decide +kernel
  exact leaves.trans (inside.trans args)

private theorem keeps_capture (s : CPU) (r : Reg) (held : r = 3 ∨ r = 4) :
    (capturedState s).reg r = s.reg r := by
  unfold capturedState
  apply run_keeps_register
  rcases held with rfl | rfl <;> decide +kernel

theorem complete_platform (s : CPU) (r : Reg) (held : r = 3 ∨ r = 4) :
    (complete s).reg r = s.reg r := by
  have epilogue : (complete s).reg r = (afterBody s).reg r := by
    unfold complete
    apply run_keeps_register
    rcases held with rfl | rfl <;> decide +kernel
  exact ((epilogue.trans (keeps_site .high _ r held)).trans (keeps_site .low _ r held)).trans (keeps_capture _ r held)

private theorem destination_away {base : Addr} (c : Invocation base) (site : Site) (p : Addr)
    (frame : (parentSpill c.cpu).Contains p) :
    ¬(fieldRegion ((Destination site).base (layout c.cpu))).Contains p :=
  fun h => c.stackSepResult p ⟨inside_parent c frame, coeff_inside _ c.resultValid site.index p h⟩

private theorem body_frame {base : Addr} (c : Invocation base) (body : Body c) (p : Addr)
    (frame : (parentSpill c.cpu).Contains p) :
    (afterBody c.cpu).mem.cells p = (spillMemory c.cpu).cells p := by
  have away := child_does_not_touch_parent c p frame
  have step (site : Site) {s t : Arm64.Memory} (run : ScalarStep (layout c.cpu) site.index s t) :
      t.cells p = s.cells p := (run.writes.outside p (destination_away c site p frame)).trans (run.spill p away)
  have head : (capturedState c.cpu).mem.cells p = (spillMemory c.cpu).cells p :=
    congrArg (fun mem : Arm64.Memory => mem.cells p) (captured c.cpu).memory
  exact ((step .high body.high.scalar).trans (step .low body.low.scalar)).trans head

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private theorem kept_word {base : Addr} (c : Invocation base) (body : Body c) (i : Fin 13) :
    (afterBody c.cpu).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
  have unchanged : (afterBody c.cpu).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      (spillMemory c.cpu).read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells _
    intro j
    apply body_frame c body
    rw [← frame_base c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (parent_valid c) _ (by
      change 8 * i.val + j.val < 104
      have := i.isLt
      have := j.isLt
      omega)
  exact unchanged.trans (writeWords_word c.cpu.mem (savedBase c.cpu)
    (fun j => c.cpu.reg (frameSlot j).register) 13 i.val i.isLt (by decide))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem full_execution {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (trace c.cpu) (complete c.cpu) ∧ NativeResult c (complete c.cpu) := by
  let body := afterBody c.cpu
  obtain ⟨head, ⟨facts⟩⟩ := run_body c
  have pc : body.pc = c.cpu.pc + 58#64 := facts.high.pc
  have sp : body.reg 2#5 = (c.cpu.reg 2 - 112#64) := facts.high.pointers.stack
  have endPath := leave_wrapper (head.keeps_placed c.placed) (head.keeps_permissions c.grants) pc sp
  have whole : Path c.cpu c.cpu (trace c.cpu) (complete c.cpu) := head.append endPath
  have exit : complete c.cpu = Crypto.Poly1305.RISCV64.execute (callerLeave 0) body := run_core _ _
  have baseSave : (c.cpu.reg 2 - 112#64) + 0#64 = savedBase c.cpu := by
    change (c.cpu.reg 2 - 112#64) + 0#64 = c.cpu.reg 2 - 112#64
    bv_omega
  have outMem : (complete c.cpu).mem = body.mem := by rw [exit, caller_return_memory]
  refine ⟨whole, ⟨?_, ?_, ?_, ?_, ⟨complete_platform _ 3 (Or.inl rfl), complete_platform _ 4 (Or.inr rfl)⟩, ?_⟩⟩
  · rw [outMem]; exact body_value c facts
  · rw [exit, caller_return_pc, sp, baseSave]
    have link : body.mem.read64 (savedBase c.cpu) = c.cpu.reg 1 := by
      have eq : body.mem.read64 (savedBase c.cpu + 0#64) = c.cpu.reg 1 := kept_word c facts 0
      simpa only [BitVec.add_zero] using eq
    rw [link]
    exact align_link _ c.alignedReturn
  · rw [exit, caller_return_stack, sp]
    change c.cpu.reg 2#5 - 112#64 + 112#64 = c.cpu.reg 2#5
    exact BitVec.sub_add_cancel _ _
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr i.isLt, rfl⟩
    rw [exit, caller_return_slot _ _ _ member, frameSlotAddress, savedOffset, sp, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, baseSave]
    exact kept_word c facts i
  · intro p _ outside
    exact (whole.outer_frame c.authority).2 p outside

end Crypto.BlsFp2MulFp.RISCV64

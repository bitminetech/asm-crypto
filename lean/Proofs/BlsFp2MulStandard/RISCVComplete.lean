import Proofs.BlsFp2MulStandard.RISCVBody
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core observations run_keeps_register)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_pc caller_return_stack caller_return_slot
  caller_return_memory frameSlotAddress savedOffset align_link scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlots)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slices_disjoint slice)
open Crypto.BlsFp2Mul (fieldRegion coeff_inside coeffs slot_inside)


def complete (s : CPU) := runDecoded finish (afterBody s)

def trace (s : CPU) : List (List Access) := bodyEvents s ++ observations finish (afterBody s)

structure NativeResult {base : Addr} (c : Resources base) (out : CPU) : Prop where
  value : (coeffs out.mem (layout c.cpu).destination).values =
    ethlibReference (coeffs c.cpu.mem (layout c.cpu).left).bytes
      (coeffs c.cpu.mem (layout c.cpu).right).bytes
  status : out.reg 10 = 0
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4
  memory : ∀ p, (parameters c.cpu).protected p → ¬ (parameters c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem finish_untouched (s : CPU) (r : Reg) (h : Untouched r) :
    (runDecoded finish s).reg r = s.reg r := by
  simp [Untouched] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply run_keeps_register <;> decide +kernel

private theorem capture_untouched (s : CPU) (r : Reg) (h : Untouched r) :
    (capturedState s).reg r = s.reg r := by
  unfold capturedState
  simp [Untouched] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply run_keeps_register <;> decide +kernel

private theorem destination_away {base : Addr} (c : Invocation base) (site : Site) (p : Addr)
    (frame : (parentSpill c.cpu).Contains p) :
    ¬(fieldAt c.cpu site.arguments.result).Contains p := by
  intro hit
  have noScratch : ¬(wrapperSlot c.cpu).Contains p := by
    intro touched
    rw [scratch_region] at touched
    exact slices_disjoint (stack c.cpu) 80 192 272 32 c.stackValid (by decide)
      (by change _ ≤ 304; decide) (by decide) (by decide) p ⟨touched, frame⟩
  have v := (layout_storage c).valid
  cases site
  · exact noScratch (slot_inside v 0 p hit)
  · exact noScratch (slot_inside v 1 p hit)
  · exact noScratch (slot_inside v 2 p hit)
  · exact noScratch (slot_inside v 0 p hit)
  · exact noScratch (slot_inside v 1 p hit)
  · exact noScratch (slot_inside v 3 p hit)
  · exact c.stackSepResult p ⟨inside_parent c frame, coeff_inside _ c.resultValid 1 p hit⟩
  · exact c.stackSepResult p ⟨inside_parent c frame, coeff_inside _ c.resultValid 0 p hit⟩
private theorem body_frame {base : Addr} (c : Invocation base) (body : Body c) (p : Addr)
    (frame : (parentSpill c.cpu).Contains p) :
    (afterBody c.cpu).mem.cells p = (spillMemory c.cpu).cells p := by
  have away := child_does_not_touch_parent c p frame
  have step (site : Site) {s t : Arm64.Memory} (run : ScalarStep site (layout c.cpu) (childSpill c.cpu) s t) :
      t.cells p = s.cells p := (run.store.outside p (destination_away c site p frame)).trans (run.spillFrame p away)
  have head : (capturedState c.cpu).mem.cells p = (spillMemory c.cpu).cells p :=
    congrArg (fun mem : Arm64.Memory => mem.cells p) (captured c.cpu).memory
  exact (step .real body.real.scalar).trans ((step .imaginary body.imaginary.scalar).trans ((step .crossMinusLow body.crossMinusLow.scalar).trans ((step .high body.high.scalar).trans ((step .low body.low.scalar).trans ((step .cross body.cross.scalar).trans ((step .rightSum body.rightSum.scalar).trans ((step .leftSum body.leftSum.scalar).trans (head))))))))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private theorem kept_word {base : Addr} (c : Invocation base) (body : Body c) (i : Fin 4) :
    (afterBody c.cpu).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (savedRegister i.val) := by
  have unchanged : (afterBody c.cpu).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      (spillMemory c.cpu).read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells _
    intro j
    apply body_frame c body
    rw [← frame_base c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (parent_valid c) _ (by
      change 8 * i.val + j.val < 32
      have := i.isLt
      have := j.isLt
      omega)
  exact unchanged.trans (writeWords_word c.cpu.mem (savedBase c.cpu)
    (fun j => c.cpu.reg (savedRegister j)) 4 i.val i.isLt (by decide))

private def readSaved (s : CPU) (i : Nat) : Addr :=
  s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (192 + 8 * i))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
private theorem finish_effect (s : CPU) :
    (runDecoded finish s).reg 10 = 0 ∧
    (runDecoded finish s).pc = readSaved s 0 &&& ~~~(1 : Addr) ∧
    (runDecoded finish s).reg 2 = s.reg 2 + 224#64 ∧
    (runDecoded finish s).mem = s.mem ∧
    (∀ i : Fin 4, (runDecoded finish s).reg (savedRegister i.val) = readSaved s i.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try (intro i; fin_cases i)
  all_goals simp (config := {decide := true}) [finish, offset, scalar, readSaved, savedRegister, runDecoded, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, Crypto.RISCV64.Width.load,
    Arm64.Memory.readSized, Arm64.Memory.read64]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem full_execution {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (trace c.cpu) (complete c.cpu) ∧ NativeResult c.toResources (complete c.cpu) := by
  let body := afterBody c.cpu
  obtain ⟨head, ⟨facts⟩⟩ := run_body c
  have pc : body.pc = c.cpu.pc + 106#64 := facts.real.pc
  have sp : body.reg 2#5 = (layout c.cpu).work := facts.real.pointers.scratch
  have endPath := leave_wrapper (head.keeps_placed c.placed) (head.keeps_permissions c.grants) pc sp
  have whole : Path c.cpu c.cpu (trace c.cpu) (complete c.cpu) := head.append endPath
  obtain ⟨status, target, stackOut, outMem, restore⟩ := finish_effect body
  have baseSave : (layout c.cpu).work + 192#64 = savedBase c.cpu := by
    change (c.cpu.reg 2 - 224#64) + 192#64 = c.cpu.reg 2 - 32#64
    bv_omega
  have word (i : Fin 4) : readSaved body i.val = c.cpu.reg (savedRegister i.val) := by
    unfold readSaved
    rw [show body.reg 2 = (layout c.cpu).work from sp, BitVec.ofNat_add, ← BitVec.add_assoc, baseSave]
    exact kept_word c facts i
  have restored (i : Fin 4) : (complete c.cpu).reg (savedRegister i.val) = c.cpu.reg (savedRegister i.val) :=
    (restore i).trans (word i)
  have held (r : Reg) (h : Untouched r) : (complete c.cpu).reg r = c.cpu.reg r := by
    exact (finish_untouched _ r h).trans ((facts.real.untouched r h).trans ((facts.imaginary.untouched r h).trans ((facts.crossMinusLow.untouched r h).trans ((facts.high.untouched r h).trans ((facts.low.untouched r h).trans ((facts.cross.untouched r h).trans ((facts.rightSum.untouched r h).trans ((facts.leftSum.untouched r h).trans (capture_untouched _ r h)))))))))
  refine ⟨whole, ⟨?_, status, ?_, ?_, ?_, ⟨held 3 (by simp [Untouched]), held 4 (by simp [Untouched])⟩, ?_⟩⟩
  · change (coeffs (runDecoded finish body).mem _).values = _
    rw [outMem]
    exact body_value c facts
  · change (runDecoded finish body).pc = _
    rw [target, show readSaved body 0 = c.cpu.reg 1 from word 0]
    exact align_link _ c.alignedReturn
  · change (runDecoded finish body).reg 2 = _
    rw [stackOut, show body.reg 2 = (layout c.cpu).work from sp]
    exact BitVec.sub_add_cancel _ _
  · intro i
    fin_cases i
    · exact restored 0
    · exact held 8 (by simp [Untouched])
    · exact restored 1
    · exact restored 2
    · exact restored 3
    · exact held 20 (by simp [Untouched])
    · exact held 21 (by simp [Untouched])
    · exact held 22 (by simp [Untouched])
    · exact held 23 (by simp [Untouched])
    · exact held 24 (by simp [Untouched])
    · exact held 25 (by simp [Untouched])
    · exact held 26 (by simp [Untouched])
    · exact held 27 (by simp [Untouched])
  · intro p _ outside
    exact (whole.outer_frame c.authority).2 p outside

end Crypto.BlsFp2MulStandard.RISCV64

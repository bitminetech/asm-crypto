import Proofs.BlsFpSqrt.RISCVStandardTailReplay

namespace Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpSqrt.RISCV64 (copied reported)

set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot enteredFrame enteredFrame_sp enter_frame entered_decoded runRange
  enterCode returnCode return_frame returned_decoded runOps epilogue_restores restoredFrame_memory)
open Crypto.Poly1305.RISCV64 (execute Op)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsG1Neg (written_cells_outside)

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : ∀ n, reference (inputValue c.cpu) = some n →
    (readLimbs out.mem (outputArea c.cpu).base).value = n
  failure : reference (inputValue c.cpu) = none →
    ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  code : out.reg 10#5 = BitVec.ofNat 64 (status (reference (inputValue c.cpu)))
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem entered_memory (s : CPU) : (entered s).mem = (enteredFrame .hkdfExpand s).mem := by
  have frame := enter_frame .hkdfExpand s
  unfold runRange at frame
  rw [entered_decoded] at frame
  have step : Crypto.HMACSHA256.RISCV64.runOps (enterCode .hkdfExpand) s = enteredFrame .hkdfExpand s :=
    Option.some.inj frame
  have plain (u : CPU) : (execute arguments u).mem = u.mem := rfl
  rw [entered, entry, execute_append, wrapped_code, step, plain]

private theorem final_memory (s : CPU) (ok : Bool) :
    (finalState s ok).mem = (finalSource s ok).mem :=
  restoredFrame_memory _ _

theorem copied_outside {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s)
    (p : Addr) (outside : ¬(outputArea c.cpu).Contains p) : (copied s).mem.cells p = s.mem.cells p := by
  rw [copy_memory ready]
  exact written_cells_outside _ c.output.extent outside

private theorem source_stack {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s) (ok : Bool) :
    (finalSource s ok).reg 2#5 = (candidateArea c.cpu).base := by
  cases ok
  · exact ready.stack
  · exact (copied_stack s).trans ready.stack

private theorem saved_source {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s) (ok : Bool)
    (p : Addr) (inside : (savedArea c.cpu).Contains p) :
    (finalSource s ok).mem.cells p = (enteredFrame .hkdfExpand c.cpu).mem.cells p := by
  have old := ready.saved p inside
  rw [power_mem c, entered_memory] at old
  cases ok
  · exact old
  · have no : ¬(outputArea c.cpu).Contains p := fun h =>
      c.stackOutput p ⟨regionSlice_inside _ _ _ c.frame_valid (by change 1104 + 104 ≤ 1216; decide) p inside, h⟩
    simp only [finalSource, if_true]
    have cell : (copied s).mem.cells p = s.mem.cells p := copied_outside (c := c) (s := s) ready p no
    exact cell.trans old

private theorem reported_stack (s : CPU) (n : Addr) : (reported s n).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [reported]

private theorem final_restored {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s) (ok : Bool) :
    (finalState s ok).reg 2#5 = c.cpu.reg 2#5 ∧ (finalState s ok).pc = c.cpu.reg 1#5 ∧
      ∀ i : Fin 13, (finalState s ok).reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register := by
  let body := reported (finalSource s ok) (if ok then 0 else 10)
  have stack : body.reg 2#5 = (candidateArea c.cpu).base :=
    (reported_stack _ _).trans (source_stack ready ok)
  have prior : body.reg 2#5 = (enteredFrame .hkdfExpand c.cpu).reg 2#5 := by
    rw [stack, enteredFrame_sp, candidate_address]
    rfl
  apply epilogue_restores .hkdfExpand c.cpu body prior c.returnAligned
  intro i
  have p : body.reg 2#5 + BitVec.ofNat 64 (96 + i.val) =
      (savedArea c.cpu).base + BitVec.ofNat 64 i.val := by
    rw [stack, BitVec.ofNat_add]
    change (frame c.cpu).base + 1008#64 + (96#64 + BitVec.ofNat 64 i.val) =
      (frame c.cpu).base + 1104#64 + BitVec.ofNat 64 i.val
    simp only [BitVec.add_assoc]
    rw [← BitVec.add_assoc 1008#64 96#64]
    rfl
  have valid := Crypto.HMACSHA256.regionSlice_valid (frame c.cpu) 1104 104 c.frame_valid
    (by change 1104 + 104 ≤ 1216; decide)
  have fit : i.val < (savedArea c.cpu).bytes := i.isLt
  have inside := caller_region_contains_offset (savedArea c.cpu) valid i.val fit
  change (finalSource s ok).mem.cells (body.reg 2#5 + BitVec.ofNat 64 (96 + i.val)) =
    (enteredFrame .hkdfExpand c.cpu).mem.cells (body.reg 2#5 + BitVec.ofNat 64 (96 + i.val))
  rw [p]
  exact saved_source ready ok _ inside

private theorem return_keeps_status (s : CPU) :
    (execute ((returnCode .hkdfExpand).map wrapped) s).reg 10#5 = s.reg 10#5 := by
  apply untouched_reg
  decide +kernel

private theorem finish_keeps_status (s : CPU) (n : Addr) :
    (Crypto.HMACSHA256.RISCV64.restoredFrame .hkdfExpand (reported s n)).reg 10#5 = n := by
  have core : execute ((returnCode .hkdfExpand).map wrapped) (reported s n) =
      Crypto.HMACSHA256.RISCV64.restoredFrame .hkdfExpand (reported s n) := by
    rw [wrapped_code]
    have whole := return_frame .hkdfExpand (reported s n)
    unfold runRange at whole
    rw [returned_decoded] at whole
    exact Option.some.inj whole
  rw [← core, return_keeps_status]
  have report_reg (s : CPU) : ((s.advance 2).put 10#5 n).reg 10#5 = n := by
    rw [Crypto.RISCV64.reg_put, if_neg (by decide : (10#5 : Crypto.RISCV64.Reg) ≠ 0), if_pos rfl]
  exact report_reg s

private theorem result_status (s : CPU) (ok : Bool) :
    (finalState s ok).reg 10#5 = if ok then 0#64 else 10#64 := by
  exact finish_keeps_status (finalSource s ok) (if ok then 0 else 10)

private theorem copied_word {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s) (i : Fin 6) :
    (copied s).mem.read64 ((outputArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 ((candidateArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
  rw [copy_memory ready]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

private theorem copied_limbs {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s) :
    readLimbs (copied s).mem (outputArea c.cpu).base = readLimbs s.mem (candidateArea c.cpu).base := by
  have a := copied_word ready 0
  have b := copied_word ready 1
  have d := copied_word ready 2
  have e := copied_word ready 3
  have f := copied_word ready 4
  have g := copied_word ready 5
  simp [readLimbs] at *
  exact ⟨a, b, d, e, f, g⟩

private theorem serial_success {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s)
    (n : Nat) (answer : reference (inputValue c.cpu) = some n) :
    (readLimbs (finalState s (accepted c.cpu)).mem (outputArea c.cpu).base).value = n := by
  have condition : accepted c.cpu = true := by simp [accepted, answer]
  rw [condition, final_memory]
  change (readLimbs (copied s).mem (outputArea c.cpu).base).value = n
  rw [copied_limbs ready, ready.value]
  rw [reference_of_candidate _ c.inputReduced] at answer
  change (if squareValue c.cpu = inputValue c.cpu then some (candidateValue c.cpu) else none) = some n at answer
  split at answer
  · exact Option.some.inj answer
  · cases answer

private theorem serial_failure {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s)
    (fail : reference (inputValue c.cpu) = none) (p : Addr) (inside : (outputArea c.cpu).Contains p) :
    (finalState s (accepted c.cpu)).mem.cells p = c.cpu.mem.cells p := by
  have condition : accepted c.cpu = false := by simp [accepted, fail]
  rw [condition, final_memory]
  exact ready.frame p (fun h => c.stackOutput p ⟨h, inside⟩)

private theorem serial_frame {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s) (ok : Bool)
    (p : Addr) (stack : ¬(frame c.cpu).Contains p) (output : ¬(outputArea c.cpu).Contains p) :
    (finalState s ok).mem.cells p = c.cpu.mem.cells p := by
  rw [final_memory]
  cases ok
  · exact ready.frame p stack
  · simp only [finalSource, if_true]
    have cell : (copied s).mem.cells p = s.mem.cells p := copied_outside (c := c) (s := s) ready p output
    exact cell.trans (ready.frame p stack)

private theorem status_word (answer : Option Nat) :
    (if answer.isSome then 0#64 else 10#64) = BitVec.ofNat 64 (status answer) := by
  cases answer <;> rfl

theorem serial_result {base : Addr} {c : Invocation base} {s : CPU} (ready : AtTail c s) :
    SerialResult c (finalState s (accepted c.cpu)) := by
  have abi := final_restored ready (accepted c.cpu)
  exact ⟨serial_success ready, serial_failure ready, (result_status _ _).trans (status_word _),
    abi.2.1, abi.1, abi.2.2, serial_frame ready _⟩

end Crypto.BlsFpSqrt.RISCV64.Standard

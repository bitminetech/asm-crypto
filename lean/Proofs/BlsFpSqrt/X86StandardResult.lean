import Proofs.BlsFpSqrt.X86StandardTail
namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_word restoredState restored_stack_and_link restored_register restored_live savedOffset savedBase returnSlots restoreSlot releaseFrame readyReturn)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.X86_64 (Event platformState savedReg byteView byteView_read64)
open Crypto.BlsFpSqrt.X86_64 (copied reported copy_result)
structure SerialResult {fast : Bool} {base : Val} (c : Invocation fast base) (out : Cpu) : Prop where
  value : ∀ n, reference (inputValue c.cpu) = some n →
    (readLimbs out.mem (outputArea c.cpu).base).value = n
  failure : reference (inputValue c.cpu) = none →
    ∀ p, (outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  code : out.regs.get .rax = BitVec.ofNat 64 (status (reference (inputValue c.cpu)))
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  preserved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

private theorem produced_word {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu}
    (ready : AtTail c s) (i : Fin 6) :
    (copied s).mem.readSize .q ((outputArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
    s.mem.readSize .q ((candidateArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
  rw [byteView_read64 (copied s).mem, copied_memory ready, writeWords_word _ _ _ _ _ i.isLt (by decide),
    byteView_read64]

private theorem produced_limbs {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) :
    readLimbs (copied s).mem (outputArea c.cpu).base = readLimbs s.mem (candidateArea c.cpu).base := by
  have a := produced_word ready 0
  have b := produced_word ready 1
  have d := produced_word ready 2
  have e := produced_word ready 3
  have f := produced_word ready 4
  have g := produced_word ready 5
  simp [readLimbs] at *
  exact ⟨a, b, d, e, f, g⟩

private theorem result_memory (s : Cpu) (ok : Bool) : (finalState s ok).mem = (finalSource s ok).mem :=
  (restored_stack_and_link (reported _ _) 104#64 4).2.2

private theorem result_status (s : Cpu) (ok : Bool) :
    (finalState s ok).regs.get .rax = if ok then 0#64 else 10#64 := by
  have restored_rax (s : Cpu) : (restoredState s 104#64 4).regs.get .rax = s.regs.get .rax := by
    simp (config := {decide := true}) [restoredState, readyReturn, returnSlots, restoreSlot, releaseFrame,
      Regs.get_set_ne]
  rw [finalState, restored_rax, reported, Regs.get_set_same]
  cases ok <;> simp [Value.writeView, Value.trunc, Size.mask]

private theorem result_saved {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu}
    (ready : AtTail c s) (ok : Bool) (i : Fin 6) :
    (finalState s ok).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  let q := finalSource s ok
  let code : Val := if ok then 0 else 10
  have stack : (reported q code).regs.get .rsp = (candidateArea c.cpu).base := by
    rw [reported, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact final_input_stack ready ok
  have ptr : (reported q code).regs.get .rsp + 104#64 = (savedArea c.cpu).base := by
    rw [stack, candidate_address, saved_address]
    change c.cpu.regs.get .rsp - 152#64 + 104#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  have bytes : ∀ p, (savedArea c.cpu).Contains p → q.mem.read p = (pushedMemory c.cpu 6).read p := by
    intro p inside
    have noOutput := fun h => c.stackOutput p ⟨regionSlice_inside _ _ _ c.frame_valid
      (by change 1048 + 48 ≤ 1096; decide) _ inside, h⟩
    cases ok
    · exact ready.saved p inside
    · exact (copy_outside ready p noOutput).trans (ready.saved p inside)
  have valid := regionSlice_valid (frame c.cpu) 1048 48 c.frame_valid (by change 1048 + 48 ≤ 1096; decide)
  have same := read_word_of_agreement _ _ _ valid bytes (savedOffset i)
    (by change 8 * (5 - i.val) + 8 ≤ 48; have := i.isLt; omega)
  have old := frame_saved_word .entry c.cpu i
  rw [frame_saved_memory] at old
  change (restoredState (reported q code) 104#64 4).regs.get (savedReg i) = _
  rw [restored_register, ptr]
  change q.mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = _
  change q.mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = _ at same
  rw [same]
  change (pushedMemory c.cpu 6).readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = _
  rw [saved_address]
  exact old

private theorem serial_success {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) (n : Nat)
    (wanted : reference (inputValue c.cpu) = some n) :
    (readLimbs (finalState s (accepted c.cpu)).mem (outputArea c.cpu).base).value = n := by
  have condition : accepted c.cpu = true := by simp [accepted, wanted]
  rw [condition, result_memory]
  change (readLimbs (copied s).mem (outputArea c.cpu).base).value = n
  rw [produced_limbs ready, ready.value]
  rw [reference_of_candidate _ c.inputReduced] at wanted
  change (if squareValue c.cpu = inputValue c.cpu then some (candidateValue c.cpu) else none) = some n at wanted
  split at wanted
  · exact Option.some.inj wanted
  · cases wanted

private theorem serial_failure {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) (fail : reference (inputValue c.cpu) = none)
    (p : Val) (inside : (outputArea c.cpu).Contains p) :
    (finalState s (accepted c.cpu)).mem.read p = c.cpu.mem.read p := by
  have condition : accepted c.cpu = false := by simp [accepted, fail]
  rw [condition, result_memory]
  exact ready.frame p (fun h => c.stackOutput p ⟨h, inside⟩)

private theorem result_pc {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) (ok : Bool) :
    (finalState s ok).rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  let src := finalSource s ok
  let n : Val := if ok then 0 else 10
  have returns := restored_stack_and_link (reported src n) 104#64 4
  change (restoredState (reported src n) 104#64 4).rip = _
  rw [returns.2.1, BitVec.add_assoc]
  have sameRegs : (reported src n).regs.get .rsp = src.regs.get .rsp := by
    rw [reported, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
  rw [sameRegs]
  exact return_input ready ok

private theorem result_stack {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) (ok : Bool) :
    (finalState s ok).regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := by
  let src := finalSource s ok
  let n : Val := if ok then 0 else 10
  have stack : (reported src n).regs.get .rsp = (candidateArea c.cpu).base := by
    rw [reported, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact final_input_stack ready ok
  have returns := restored_stack_and_link (reported src n) 104#64 4
  change (restoredState (reported src n) 104#64 4).regs.get .rsp = _
  rw [returns.1, stack, candidate_address]
  bv_omega

private theorem result_frame {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) (ok : Bool)
    (p : Val) (stack : ¬(frame c.cpu).Contains p) (out : ¬(outputArea c.cpu).Contains p) :
    (finalState s ok).mem.read p = c.cpu.mem.read p := by
  rw [result_memory]
  cases ok
  · exact ready.frame p stack
  · exact (copy_outside ready p out).trans (ready.frame p stack)

private theorem result_live {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) (ok : Bool) :
    (finalState s ok).ms = none := by
  unfold finalState
  rw [restored_live]
  exact final_input_live ready ok

private theorem status_word (answer : Option Nat) :
    (if answer.isSome then 0#64 else 10#64) = BitVec.ofNat 64 (status answer) := by
  cases answer <;> rfl

theorem serial_result {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) :
    SerialResult c (finalState s (accepted c.cpu)) :=
  ⟨serial_success ready, serial_failure ready,
    (result_status s _).trans (status_word _), result_pc ready _, result_stack ready _,
    result_saved ready _, result_frame ready _, result_live ready _⟩

end Crypto.BlsFpSqrt.X86_64.Standard

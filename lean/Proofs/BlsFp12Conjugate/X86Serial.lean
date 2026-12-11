import Proofs.BlsFp12Conjugate.X86Callee

namespace Crypto.BlsFp12Conjugate.X86_64

open X86
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside)
open Crypto.X86_64 (byteView byteView_read byteView_read64 savedReg)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_word savedOffset savedBase
  restored_stack_and_link restored_register restored_live returnCode)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.ChaCha20.X86_64 (execute)

def afterNeg (s : Cpu) := Crypto.BlsFp6NegStandard.X86_64.fullRun (child s)
def complete (s : Cpu) := execute (returnCode 8#64 4) (afterNeg s)

abbrev Fp6Outcome := Crypto.BlsFp6NegStandard.X86_64.Outcome

theorem after_neg (s : Cpu) (ready : CalleeReady s) : Fp6Outcome (child s) (afterNeg s) :=
  Crypto.BlsFp6NegStandard.X86_64.serial _ ready.boundary

attribute [local irreducible] afterNeg complete child prepared

private theorem frame_to_cells {m n : Mem} (p : Val) (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p :=
  congrArg (fun value => some (none, value)) same

theorem keeps_byte (s : Cpu) (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s))
    (p : Val) (noHigh : ¬(high (output s)).Contains p) (noNested : ¬(nestedStack s).Contains p) :
    (byteView (afterNeg s).mem).cells p = (byteView (child s).mem).cells p := by
  apply frame_to_cells
  apply done.frame p
  · change ¬(Crypto.BlsFp6Neg.fullRegion (Crypto.BlsFp6NegStandard.X86_64.destination (child s)).base).Contains p
    rw [ready.target]
    exact noHigh
  · rw [ready.stack]
    exact noNested

theorem after_stack (s : Cpu) (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) :
    (afterNeg s).regs.get .rsp = s.regs.get .rsp - 56#64 := by
  have link := congrArg (fun r : Crypto.Baseline.Region => r.base) ready.link
  change (child s).regs.get .rsp = (nestedLink s).base at link
  rw [done.sp, link, nested_link_addr]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -64#64 + 8#64 = -56#64 by decide]

private theorem outer_saved_word (s : Cpu) (b : Boundary s) (head : Prepared s (prepared s))
    (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) (i : Fin 6) :
    (afterNeg s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  have savedValid := slice_valid (stack s) 144 48 b.stackValid (by change 144 + 48 ≤ 192; decide) (by decide)
  have linkValid := slice_valid (stack s) 128 8 b.stackValid (by change 128 + 8 ≤ 192; decide) (by decide)
  have apart := slices_disjoint (stack s) 0 128 144 48 b.stackValid (by decide)
    (by change 144 + 48 ≤ 192; decide) (by decide) (by decide)
  have linkApart := slices_disjoint (stack s) 128 8 144 48 b.stackValid (by decide)
    (by change 144 + 48 ≤ 192; decide) (by decide) (by decide)
  have same : (afterNeg s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    let addr := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
    have held : (saved s).Contains addr := by
      have baseEq : (saved s).base = savedBase s := saved_addr s
      change (saved s).Contains (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val)
      rw [← baseEq, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ savedValid
      have bound : savedOffset i ≤ 40 := by fin_cases i <;> decide
      have := j.isLt
      change savedOffset i + j.val < 48
      omega
    have stackHeld := saved_in_stack s b addr held
    have noHigh : ¬(high (output s)).Contains addr := fun hit => b.stackOutput addr ⟨stackHeld, held_high b.outputValid hit⟩
    have noLow : ¬(low (output s)).Contains addr := fun hit => b.stackOutput addr ⟨stackHeld, held_low hit⟩
    have noNested : ¬(nestedStack s).Contains addr := fun hit => apart addr ⟨hit, held⟩
    have noLink : ¬(nestedLink s).Contains addr := fun hit => linkApart addr ⟨hit, held⟩
    apply (keeps_byte s ready done addr noHigh noNested).trans
    have away : 8 ≤ (addr - (nestedLink s).base).toNat :=
      caller_outside_delta _ linkValid _ noLink
    rw [child_mem s head, write64_cells_outside _ _ _ _ away]
    exact copied_outside _ _ _ _ (low_valid b.outputValid) addr noLow
  rw [same, ← frame_saved_memory .entry]
  exact frame_saved_word .entry s i

private theorem outer_return_word (s : Cpu) (b : Boundary s) (head : Prepared s (prepared s))
    (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) :
    (afterNeg s).mem.readSize .q (outerLink s).base = s.mem.readSize .q (outerLink s).base := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  let addr := (outerLink s).base + BitVec.ofNat 64 j.val
  have held := caller_region_contains_offset _ b.linkValid j.val j.isLt
  have notStack : ¬(stack s).Contains addr := fun hit => b.stackLink addr ⟨hit, held⟩
  have notOutput : ¬(whole (output s)).Contains addr := fun hit => b.outputLink addr ⟨hit, held⟩
  exact (keeps_byte s ready done addr (fun h => notOutput (held_high b.outputValid h))
    (fun h => notStack (nested_stack_in_stack s b addr h))).trans
    (child_cells s b head addr notStack (fun h => notOutput (held_low h)))

structure SerialABI (s : Cpu) : Prop where
  statusCode : (complete s).regs.get .rax = 0#64
  pc : (complete s).rip = s.mem.readSize .q (outerLink s).base
  stack : (complete s).regs.get .rsp = s.regs.get .rsp + 8#64
  live : (complete s).ms = none
  memory : (complete s).mem = (afterNeg s).mem
  saved : ∀ i : Fin 6, (complete s).regs.get (savedReg i) = s.regs.get (savedReg i)

set_option maxRecDepth 12000 in
theorem serial_abi (s : Cpu) (b : Boundary s) (head : Prepared s (prepared s))
    (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s)) : SerialABI s := by
  have bodyStack := after_stack s ready done
  have link : (afterNeg s).regs.get .rsp + 8#64 + 48#64 = (outerLink s).base := by
    rw [bodyStack]
    simp [outerLink, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have same := outer_return_word s b head ready done
  have can : canonical ((afterNeg s).mem.readSize .q ((afterNeg s).regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [link, same]
    exact b.returnCanonical
  have endRun : complete s = Crypto.HMACSHA256.X86_64.restoredState (afterNeg s) 8#64 4 := by
    unfold complete
    exact caller_leave_execution _ _ _ done.live can
  obtain ⟨sp, pc, mem⟩ := restored_stack_and_link (afterNeg s) 8#64 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [endRun, Crypto.HMACSHA256.X86_64.restored_status]
    exact done.statusCode
  · rw [endRun, pc, link, same]
  · rw [endRun, sp, bodyStack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rw [endRun, restored_live]
    exact done.live
  · rw [endRun, mem]
  · intro i
    rw [endRun, restored_register, bodyStack]
    have address : s.regs.get .rsp - 56#64 + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      simp only [savedBase, savedOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-56#64) 8#64, show -56#64 + 8#64 = -48#64 by decide]
    rw [address]
    exact outer_saved_word s b head ready done i

end Crypto.BlsFp12Conjugate.X86_64

import Proofs.BlsFpPow.RISCVStandardAccumulatorValue

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute runCopy Copied)

open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

private theorem skip_mem (s : CPU) : (skipRounds.step s).mem = s.mem := rfl
private theorem skip_reg (s : CPU) (r : Crypto.RISCV64.Reg) : (skipRounds.step s).reg r = s.reg r := rfl

def copySetupEvents (args : List Op) (s : CPU) : List (List Crypto.RISCV64.Access) :=
  let first := execute args s
  observations args s ++ repeatedCopyEvents first.pc (source first) (target first) 6

structure CopyAddresses (s : CPU) (pc src dst : Addr) : Prop where
  position : s.pc = pc
  input : source s = src
  output : target s = dst

def zeroEvents (s : CPU) : List (List Crypto.RISCV64.Access) :=
  copySetupEvents OneSite.zero.prepare s ++ [skipRounds.accesses (runCopy (execute OneSite.zero.prepare s) 6)]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5500000 in
theorem zero_accumulator_exact {base : Addr} (c : Invocation base) {s : CPU} (frame : CallerFrame c s)
    (pc : s.pc = base + BitVec.ofNat 64 190) (images : Images base s) :
    let first := execute OneSite.zero.prepare s
    let middle := runCopy first 6
    let out := skipRounds.step middle
    Serial base s (zeroEvents s) out ∧
      CallerFrame c out ∧ out.pc = base + 396#64 ∧ (slotWords c.cpu out 0).value = montgomeryOne ∧
      CopyAddresses first (base + 206#64) (oneAddress base) (slot c.cpu 0).base ∧ middle.pc = base + 224#64 := by
  obtain ⟨setup, pointers⟩ := OneSite.zero.prepare_serial c pc images.wrapper images.wrapPlacement
  let first := execute OneSite.zero.prepare s
  have prepared := frame.pure pointers.stack pointers.destination pointers.exponent pointers.memory
  have atCopy : first.pc = base + BitVec.ofNat 64 CopySite.zeroPower.offset := by
    rw [pointers.pc, pc, BitVec.add_assoc]
    rfl
  have target : Crypto.BlsFp12Conjugate.RISCV64.target first = (slot c.cpu 0).base := by
    rw [pointers.dst, frame.work.stack, slot_address,
      show BitVec.ofNat 64 (48 * (0 : Slot).val) = 0#64 from rfl, OneSite.destination]
    rfl
  have current := images.wrapper_run setup
  obtain ⟨run, copiedFrame, copied, value⟩ := seed_slot_exact c .zeroPower 0 prepared c.one rfl c.stackOne c.readableOne
    pointers.src target pointers.count atCopy current.wrapper current.wrapPlacement
  let middle := runCopy first 6
  have atSkip : middle.pc = base + BitVec.ofNat 64 224 := by
    rw [copied.pc, if_pos rfl, atCopy, BitVec.add_assoc]
    rfl
  have jump := skip_path c atSkip (current.wrapper_run run)
  have step := skip_effect middle
  have finish : (skipRounds.step middle).pc = base + 396#64 := by
    rw [step]
    change middle.pc + 172#64 = _
    rw [atSkip, BitVec.add_assoc]
    rfl
  have held := skip_mem middle
  have result : (slotWords c.cpu (skipRounds.step middle) 0).value = montgomeryOne := by
    unfold slotWords
    rw [held, ← slotWords, value]
    exact c.matchingOne
  have endFrame := copiedFrame.pure (skip_reg middle _) (skip_reg middle _) (skip_reg middle _) held
  exact ⟨(setup.append run).append jump, endFrame, finish, result, ⟨atCopy, pointers.src, target⟩, atSkip⟩

theorem zero_accumulator {base : Addr} (c : Invocation base) {s : CPU} (frame : CallerFrame c s)
    (pc : s.pc = base + BitVec.ofNat 64 190) (images : Images base s) :
    ∃ out events, events.length = 42 ∧ Serial base s events out ∧
      CallerFrame c out ∧ out.pc = base + 396#64 ∧ (slotWords c.cpu out 0).value = montgomeryOne := by
  obtain ⟨path, frame', finish, value, _⟩ := zero_accumulator_exact c frame pc images
  exact ⟨_, _, rfl, path, frame', finish, value⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5300000 in
theorem lead_accumulator_exact {base : Addr} (c : Invocation base) {s : CPU} (i : Fin 16)
    (frame : CallerFrame c s) (digit : s.reg 21#5 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + BitVec.ofNat 64 226) (images : Images base s)
    (table : ∀ j : Fin 16, (slotWords c.cpu s (digitSlot j)).value = tableValue c j.val) :
    let first := execute leadingArgs s
    let out := runCopy first 6
    Serial base s (copySetupEvents leadingArgs s) out ∧
      Accumulator c out i.val ∧ out.pc = base + 266#64 ∧ out.reg 19#5 = s.reg 19#5 ∧
      CopyAddresses first (base + 248#64) (slot c.cpu (digitSlot i)).base (slot c.cpu 0).base := by
  let first := execute leadingArgs s
  have setup := lead_path c pc images
  have pointers := leading_pointers s i digit
  have next := frame.pure pointers.stack pointers.destination pointers.exponent pointers.memory
  have atCopy : first.pc = base + BitVec.ofNat 64 CopySite.topDigit.offset := by
    rw [pointers.pc, pc, BitVec.add_assoc]
    rfl
  have src : source first = (slot c.cpu (digitSlot i)).base := by
    rw [pointers.src, tableAddress, frame.work.stack, slot_address]
    rfl
  have dst : target first = (slot c.cpu 0).base := by
    rw [pointers.dst, frame.work.stack, slot_address,
      show BitVec.ofNat 64 (48 * (0 : Slot).val) = 0#64 from rfl, BitVec.add_zero]
  have apart (j : Fin 16) : (slot c.cpu 0).Disjoint (slot c.cpu (digitSlot j)) :=
    slot_separate c 0 (digitSlot j) (by change 0 < j.val + 1; omega)
  have windows := CopyWindows.intro_regions (slot c.cpu (digitSlot i)) (slot c.cpu 0) rfl rfl src dst
    (c.slotWindow (digitSlot i)) (c.slotWindow 0)
    (fun p h => next.work.readable_stack p (slot_in_stack c (digitSlot i) h))
    (fun p h => next.work.writable_stack p (slot_in_stack c 0 h)) (.inr (apart i))
  have current := images.wrapper_run setup
  obtain ⟨copied, effect⟩ := run_copy_exact c .topDigit first atCopy pointers.count current.wrapper
    current.wrapPlacement windows 6 (by decide)
  let out := runCopy first 6
  have after := next.copied copied effect 0 dst
  refine ⟨setup.append copied, ⟨after, ?_, ?_⟩, ?_, ?_, ⟨atCopy, src, dst⟩⟩
  · unfold slotWords
    rw [← dst, Copied.words effect, src, pointers.memory, ← slotWords]
    exact table i
  · intro j
    rw [Copied.keeps_slot c effect dst (apart j), slotWords, pointers.memory, ← slotWords]
    exact table j
  · rw [effect.pc, if_pos rfl, atCopy, BitVec.add_assoc]
    rfl
  · exact (copy_keeps_counter first 6).trans (leading_keeps_counter s)

theorem lead_accumulator {base : Addr} (c : Invocation base) {s : CPU} (i : Fin 16)
    (frame : CallerFrame c s) (digit : s.reg 21#5 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + BitVec.ofNat 64 226) (images : Images base s)
    (table : ∀ j : Fin 16, (slotWords c.cpu s (digitSlot j)).value = tableValue c j.val) :
    ∃ out events, events.length = 43 ∧ Serial base s events out ∧
      Accumulator c out i.val ∧ out.pc = base + 266#64 ∧ out.reg 19#5 = s.reg 19#5 := by
  obtain ⟨path, after, position, kept, _⟩ := lead_accumulator_exact c i frame digit pc images table
  exact ⟨_, _, rfl, path, after, position, kept⟩

end Crypto.BlsFpPow.RISCV64.Standard

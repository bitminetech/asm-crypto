import Proofs.BlsG1Neg.X86Callee
import Proofs.BlsG1Neg.X86Prepared
import Proofs.BlsG1Neg.WordOutput

namespace Crypto.BlsG1Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFpNeg (modulus modulusWords ofLE_words)
open Crypto.BlsFpNeg.X86_64 (memoryWords Grants)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Neg.ARM64 (pointAt coordinate coordinateRegion coordinate_valid coordinate_inside words_from_cells)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64 read64_write64)
open Crypto.HMACSHA256.X86_64 (savedBase enteredFrame pushedMemory frame_saved_outside frame_saved_memory store64_outside)
open Crypto.Keccak256 (byteLength)

theorem memoryWords_view (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp only [memoryWords, readWords, byteView_read64]

theorem saved_base (s : Cpu) : savedBase s = (frameRegion s).base + 16#64 := by
  simp only [savedBase, frameRegion, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.savedExtent {base : Val} (c : Invocation base) :
    (⟨savedBase c.cpu, 48⟩ : Region).Valid := by
  have h := c.frameExtent
  let start := (frameRegion c.cpu).base
  change start.toNat + 64 ≤ 2^64 at h
  rw [saved_base]
  change (start + 16#64).toNat + 48 ≤ 2^64
  rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Invocation.savedInside {base p : Val} (c : Invocation base)
    (inside : (⟨savedBase c.cpu, 48⟩ : Region).Contains p) :
    (frameRegion c.cpu).Contains p := by
  let start := (frameRegion c.cpu).base
  have extent := c.frameExtent
  change start.toNat + 64 ≤ 2^64 at extent
  change start.toNat ≤ p.toNat ∧ p.toNat < start.toNat + 64
  rw [saved_base] at inside
  change (start + 16#64).toNat ≤ p.toNat ∧ p.toNat < (start + 16#64).toNat + 48 at inside
  rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)] at inside
  omega

theorem Invocation.call_slot {base : Val} (c : Invocation base) :
    (⟨stack c.cpu - 64#64, 8⟩ : Region).Valid := by
  have h := c.frameExtent
  change (stack c.cpu - 64#64).toNat + 64 ≤ 2^64 at h
  change (stack c.cpu - 64#64).toNat + 8 ≤ 2^64
  omega

theorem call_slot_inside {s : Cpu} {p : Val} (inside : (⟨stack s - 64#64, 8⟩ : Region).Contains p) :
    (frameRegion s).Contains p := by
  change (stack s - 64#64).toNat ≤ p.toNat ∧ p.toNat < (stack s - 64#64).toNat + 8 at inside
  change (stack s - 64#64).toNat ≤ p.toNat ∧ p.toNat < (stack s - 64#64).toNat + 64
  omega

theorem byte_view_cell (m n : Mem) (p : Val) (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by simp [byteView, Arm64.Memory.ofFn, same]

set_option maxRecDepth 8192 in
private theorem prepared_shared {base p : Val} {c : Invocation base} (ready : Prepared c)
    (owned : (scope base c.cpu).shared p) :
    (byteView (prepared c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have outside := c.separation p owned
  have disjoint (i : Fin 3) : ¬(coordinateRegion (destination c.cpu) i).Contains p :=
    fun h => outside (.inl (coordinate_inside c.destinationExtent i h))
  have zero : coordinate (destination c.cpu) 0 = destination c.cpu := BitVec.add_zero _
  rw [ready.memory, writeCoordinate, written_cells_outside (n := 6) _ (coordinate_valid c.destinationExtent 2) (disjoint 2),
    writeCoordinate, written_cells_outside (n := 6) _
      (by simpa only [coordinateRegion, zero] using coordinate_valid c.destinationExtent 0)
      (by simpa only [coordinateRegion, zero] using disjoint 0),
    ← frame_saved_memory .key c.cpu]
  apply byte_view_cell
  exact frame_saved_outside .key c.cpu p
    (caller_outside_delta _ c.savedExtent p (fun h => outside (.inr (c.savedInside h))))

structure Ready {base : Val} (c : Invocation base) : Prop where
  live : (called c.cpu).ms = none
  pc : (called c.cpu).rip = calleeBase base
  stack : (called c.cpu).regs.get .rsp = stack c.cpu - 64#64
  link : (called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp) = resume base
  source : (called c.cpu).regs.get .rsi = coordinate (X86_64.source c.cpu) 1
  destination : (called c.cpu).regs.get .rdi = coordinate (X86_64.destination c.cpu) 1
  input : memoryWords (called c.cpu) ((called c.cpu).regs.get .rsi) = memoryWords c.cpu (coordinate (X86_64.source c.cpu) 1)
  pool : memoryWords (called c.cpu) (fpModulus base).base = modulusWords
  canonical : (memoryWords (called c.cpu) ((called c.cpu).regs.get .rsi)).value < modulus
  memory : byteView (called c.cpu).mem =
    (byteView (prepared c.cpu).mem).write64 (X86_64.stack c.cpu - 64#64) (resume base)

theorem Invocation.callee_canonical {base : Val} (c : Invocation base) : canonical (calleeBase base) = true := by
  have width : 0 < byteLength Crypto.BlsFpNeg.x86Instructions := by decide +kernel
  have grant := (c.calleeRights.code 0 width).1
  simpa only [BitVec.add_zero] using grant

theorem Invocation.resume_canonical {base : Val} (c : Invocation base) : canonical (resume base) = true :=
  (c.wrapperRights.code (x86CallOffset + 5) (by decide +kernel)).1

private structure Jumped (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = calleeBase base
  source : t.regs.get .rsi = s.regs.get .rsi
  destination : t.regs.get .rdi = s.regs.get .rdi
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  link : t.mem.readSize .q (t.regs.get .rsp) = resume base
  memory : byteView t.mem = (byteView s.mem).write64 (s.regs.get .rsp - 8#64) (resume base)
  live : t.ms = none

private theorem serial_jump (base : Val) (s : Cpu) (site : s.rip = callPC base) (live : s.ms = none)
    (target : canonical (calleeBase base) = true) : Jumped base s (step call s) := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (x86FpNegDelta - (x86CallOffset + 5)) = calleeBase base :=
    (congrArg (· + 5#64 + BitVec.ofInt 64 (x86FpNegDelta - (x86CallOffset + 5))) site).trans (callee_address base)
  have effect : step call s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := calleeBase base} := by
    unfold call
    rw [step_call_rel _ live (by rw [address]; exact target), address, site, resume_pc]
    rfl
  rw [effect]
  refine ⟨rfl, ?_, ?_, ?_, ?_, byteView_write64 _ _ _, live⟩
  · exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)
  · exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)
  · exact Regs.get_set_same s.regs .rsp _
  · rw [Regs.get_set_same]
    exact read64_write64 _ _ _

private theorem stack_pointer (s : Val) : s - 56#64 - 8#64 = s - 64#64 := by
  rw [BitVec.sub_sub]
  rfl

private theorem call_shared {base p : Val} {c : Invocation base} (r : Prepared c)
    (cells : byteView (called c.cpu).mem =
      (byteView (prepared c.cpu).mem).write64 (stack c.cpu - 64#64) (resume base))
    (inside : (scope base c.cpu).shared p) :
    (byteView (called c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have out := c.separation p inside
  have delta := caller_outside_delta _ c.call_slot p (fun h => out (.inr (call_slot_inside h)))
  exact (congrArg (fun m : Arm64.Memory => m.cells p) cells).trans
    ((Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ delta).trans (prepared_shared r inside))

set_option maxRecDepth 8192 in
theorem ready_call {base : Val} (c : Invocation base) (p : Prepared c) : Ready c := by
  have jump : Jumped base (prepared c.cpu) (called c.cpu) :=
    serial_jump base (prepared c.cpu) p.pc p.live c.callee_canonical
  have sp := (jump.stack.trans (congrArg (· - 8#64) p.stack)).trans (stack_pointer _)
  have src := jump.source.trans p.source
  have dst := jump.destination.trans p.destination
  have cells : byteView (called c.cpu).mem =
      (byteView (prepared c.cpu).mem).write64 (stack c.cpu - 64#64) (resume base) :=
    jump.memory.trans (congrArg (fun address => (byteView (prepared c.cpu).mem).write64 address (resume base))
      ((congrArg (· - 8#64) p.stack).trans (stack_pointer _)))
  have sameInput : memoryWords (called c.cpu) ((called c.cpu).regs.get .rsi) =
      memoryWords c.cpu (coordinate (source c.cpu) 1) := by
    rw [src, memoryWords_view, memoryWords_view]
    apply words_from_cells (coordinate_valid c.sourceExtent 1)
    intro address owned
    exact call_shared p cells (.inr (.inr (.inr (.inl (coordinate_inside c.sourceExtent 1 owned)))))
  refine ⟨jump.live, jump.pc, sp, jump.link, src, dst, sameInput, ?_, ?_, cells⟩
  · rw [← c.constants, memoryWords_view, memoryWords_view]
    apply words_from_cells c.fpModulusExtent
    exact fun address held => call_shared p cells (.inr (.inr (.inl held)))
  · rw [sameInput, memoryWords_view]
    have canonicalInput := c.point.2.1
    unfold Crypto.BlsFpNeg.Valid at canonicalInput
    rw [pointAt, ofLE_words] at canonicalInput
    exact canonicalInput

end Crypto.BlsG1Neg.X86_64

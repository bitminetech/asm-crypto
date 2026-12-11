import Proofs.BlsG2Neg.X86Prepared
import Proofs.BlsG2Neg.ARM64Result

namespace Crypto.BlsG2Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFpNeg (modulusWords ofLE_words)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.BlsG1Neg (written_cells_outside)
open Crypto.BlsG1Neg.ARM64 (words_from_cells)
open Crypto.BlsG2Neg.ARM64 (coefficients_from_cells)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64 read64_write64)
open Crypto.HMACSHA256.X86_64 (savedBase enteredFrame pushedMemory frame_saved_outside frame_saved_memory store64_outside)
open Crypto.Keccak256 (byteLength)

theorem memoryWords_view (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp only [memoryWords, readWords, byteView_read64]

theorem saved_base (s : Cpu) : savedBase s = (frameRegion s).base + 80#64 := by
  simp only [savedBase, frameRegion, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.savedExtent {base : Val} (c : Invocation base) :
    (⟨savedBase c.cpu, 48⟩ : Region).Valid := by
  have h := c.frameExtent
  let start := (frameRegion c.cpu).base
  change start.toNat + 128 ≤ 2^64 at h
  rw [saved_base]
  change (start + 80#64).toNat + 48 ≤ 2^64
  rw [BitVec.toNat_add, show (80#64).toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Invocation.savedInside {base p : Val} (c : Invocation base)
    (inside : (⟨savedBase c.cpu, 48⟩ : Region).Contains p) :
    (frameRegion c.cpu).Contains p := by
  let start := (frameRegion c.cpu).base
  have extent := c.frameExtent
  change start.toNat + 128 ≤ 2^64 at extent
  change start.toNat ≤ p.toNat ∧ p.toNat < start.toNat + 128
  rw [saved_base] at inside
  change (start + 80#64).toNat ≤ p.toNat ∧ p.toNat < (start + 80#64).toNat + 48 at inside
  rw [BitVec.toNat_add, show (80#64).toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)] at inside
  omega

def called (s : Cpu) : Cpu := step call (prepared s)

private theorem toNat_sub_of_room (cap : Nat) (v : Val) (enough : cap ≤ v.toNat) :
    (v - BitVec.ofNat 64 cap).toNat = v.toNat - cap := by
  have limit := v.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
  omega

theorem Invocation.frameAddress {base : Val} (c : Invocation base) :
    (frameRegion c.cpu).base.toNat = (stack c.cpu).toNat - 128 :=
  toNat_sub_of_room 128 _ c.stackRoom

theorem Invocation.callAddress {base : Val} (c : Invocation base) :
    (stack c.cpu - 64#64).toNat = (stack c.cpu).toNat - 64 :=
  toNat_sub_of_room 64 _ (by have := c.stackRoom; omega)

theorem Invocation.call_slot {base : Val} (c : Invocation base) :
    (⟨stack c.cpu - 64#64, 8⟩ : Region).Valid := by
  change (stack c.cpu - 64#64).toNat + 8 ≤ 2 ^ 64
  rw [c.callAddress]
  have := (stack c.cpu).isLt
  omega

theorem Invocation.call_slot_inside {base p : Val} (c : Invocation base)
    (inside : (⟨stack c.cpu - 64#64, 8⟩ : Region).Contains p) :
    (frameRegion c.cpu).Contains p := by
  change (stack c.cpu - 64#64).toNat ≤ p.toNat ∧ p.toNat < (stack c.cpu - 64#64).toNat + 8 at inside
  change (frameRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (frameRegion c.cpu).base.toNat + 128
  rw [c.callAddress] at inside
  rw [c.frameAddress]
  omega

theorem byte_view_cell (m n : Mem) (p : Val) (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by simp [byteView, Arm64.Memory.ofFn, same]

set_option maxRecDepth 8192 in
theorem prepared_preserves {base p : Val} {c : Invocation base} (ready : Prepared c)
    (frame : ¬(frameRegion c.cpu).Contains p)
    (outsideX : ¬(coordinateRegion (destination c.cpu) 0).Contains p)
    (outsideZ : ¬(coordinateRegion (destination c.cpu) 2).Contains p) :
    (byteView (prepared c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have zero : coordinate (destination c.cpu) 0 = destination c.cpu := BitVec.add_zero _
  rw [ready.memory, writeCoordinate, written_cells_outside (n := 12) _ (coordinate_valid c.destinationExtent 2) outsideZ,
    writeCoordinate, written_cells_outside (n := 12) _
      (by simpa only [coordinateRegion, zero] using coordinate_valid c.destinationExtent 0)
      (by simpa only [coordinateRegion, zero] using outsideX),
    ← frame_saved_memory .key c.cpu]
  apply byte_view_cell
  exact frame_saved_outside .key c.cpu p
    (caller_outside_delta _ c.savedExtent p (fun h => frame (c.savedInside h)))

structure Ready {base : Val} (c : Invocation base) : Prop where
  live : (called c.cpu).ms = none
  pc : (called c.cpu).rip = calleeBase base
  stack : (called c.cpu).regs.get .rsp = stack c.cpu - 64#64
  link : (called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp) = resume base
  source : (called c.cpu).regs.get .rdi = coordinate (X86_64.source c.cpu) 1
  destination : (called c.cpu).regs.get .rsi = coordinate (X86_64.destination c.cpu) 1
  input : readCoefficients (byteView (called c.cpu).mem) ((called c.cpu).regs.get .rdi) =
    readCoefficients (byteView c.cpu.mem) (coordinate (X86_64.source c.cpu) 1)
  pool : memoryWords (called c.cpu) (fpModulus base).base = modulusWords
  canonical : (readCoefficients (byteView (called c.cpu).mem) ((called c.cpu).regs.get .rdi)).canonical
  memory : byteView (called c.cpu).mem =
    (byteView (prepared c.cpu).mem).write64 (X86_64.stack c.cpu - 64#64) (resume base)

theorem Invocation.callee_canonical {base : Val} (c : Invocation base) : canonical (calleeBase base) = true := by
  have width : 0 < byteLength Crypto.BlsFp2NegStandard.x86Instructions := by decide +kernel
  have grant := ((c.codeRights .callee).code 0 width).1
  simpa only [BitVec.add_zero] using grant

theorem Invocation.resume_canonical {base : Val} (c : Invocation base) : canonical (resume base) = true :=
  ((c.codeRights .wrapper).code (x86CallOffset + 5) (by decide +kernel)).1

private structure Jumped (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = calleeBase base
  source : t.regs.get .rdi = s.regs.get .rdi
  destination : t.regs.get .rsi = s.regs.get .rsi
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  link : t.mem.readSize .q (t.regs.get .rsp) = resume base
  memory : byteView t.mem = (byteView s.mem).write64 (s.regs.get .rsp - 8#64) (resume base)
  live : t.ms = none

private theorem serial_jump (base : Val) (s : Cpu) (site : s.rip = callPC base) (live : s.ms = none)
    (target : canonical (calleeBase base) = true) : Jumped base s (step call s) := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (x86Fp2NegDelta - (x86CallOffset + 5)) = calleeBase base :=
    (congrArg (· + 5#64 + BitVec.ofInt 64 (x86Fp2NegDelta - (x86CallOffset + 5))) site).trans (callee_address base)
  have effect : step call s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := calleeBase base} := by
    unfold call
    rw [step_call_rel _ live (by rw [address]; exact target), address, site, resume_pc]
    rfl
  rw [effect]
  refine ⟨rfl, ?_, ?_, ?_, ?_, byteView_write64 _ _ _, live⟩
  · exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)
  · exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)
  · exact Regs.get_set_same s.regs .rsp _
  · rw [Regs.get_set_same]
    exact read64_write64 _ _ _

private theorem stack_pointer (s : Val) : s - 56#64 - 8#64 = s - 64#64 := by
  rw [BitVec.sub_sub]
  rfl

theorem call_preserves {base p : Val} {c : Invocation base} (r : Prepared c)
    (cells : byteView (called c.cpu).mem =
      (byteView (prepared c.cpu).mem).write64 (stack c.cpu - 64#64) (resume base))
    (frame : ¬(frameRegion c.cpu).Contains p)
    (outsideX : ¬(coordinateRegion (destination c.cpu) 0).Contains p)
    (outsideZ : ¬(coordinateRegion (destination c.cpu) 2).Contains p) :
    (byteView (called c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have delta := caller_outside_delta _ c.call_slot p (fun h => frame (c.call_slot_inside h))
  exact (congrArg (fun m : Arm64.Memory => m.cells p) cells).trans
    ((Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ delta).trans (prepared_preserves r frame outsideX outsideZ))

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
  have sameInput : readCoefficients (byteView (called c.cpu).mem) ((called c.cpu).regs.get .rdi) =
      readCoefficients (byteView c.cpu.mem) (coordinate (source c.cpu) 1) := by
    rw [src]
    apply coefficients_from_cells (coordinate_valid c.sourceExtent 1)
    intro address owned
    exact call_preserves p cells
      (fun overlap => c.frameSource address ⟨overlap, coordinate_inside c.sourceExtent 1 owned⟩)
      (fun overlap => coordinate_disjoint c.sourceExtent c.destinationExtent c.sameOrDisjoint
        (i := 1) (j := 0) (by decide) address ⟨owned, overlap⟩)
      (fun overlap => coordinate_disjoint c.sourceExtent c.destinationExtent c.sameOrDisjoint
        (i := 1) (j := 2) (by decide) address ⟨owned, overlap⟩)
  refine ⟨jump.live, jump.pc, sp, jump.link, src, dst, sameInput, ?_, ?_, cells⟩
  · rw [← c.constants, memoryWords_view, memoryWords_view]
    apply words_from_cells c.fpModulusExtent
    intro address inPool
    have outside := c.separation address (.inr (.inl inPool))
    exact call_preserves p cells (fun member => outside (.inr member))
      (fun member => outside (.inl (coordinate_inside c.destinationExtent 0 member)))
      (fun member => outside (.inl (coordinate_inside c.destinationExtent 2 member)))
  · rw [sameInput]
    have canonicalInput := c.point.2.1
    simpa only [pointAt, ValidCoordinate, Coefficients.bytes, Coefficients.canonical,
      Crypto.BlsFpNeg.Valid, ofLE_words] using canonicalInput

end Crypto.BlsG2Neg.X86_64

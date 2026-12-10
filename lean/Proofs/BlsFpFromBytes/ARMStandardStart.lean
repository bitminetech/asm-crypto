import Proofs.BlsFpFromBytes.ARMStandardCall

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.BlsFpCanonical.ARM64 (allocate locals argumentAddress)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem read64_eq_of_cells writeWords_canRead writeWords_outside)
open Crypto.Poly1305.ARM64 (run_append)

def allocated (s : State) : State :=
  let frame := enteredState s 96#64
  (frame.writeReg64 .sp (locals s)).setPC (s.pc + 32#64)

def savedDestination (s : State) : State :=
  ((allocated s).writeReg64 .x19 (s.readReg64 .x1)).setPC (s.pc + 36#64)

def prefixState (s : State) : State := loadedWords (savedDestination s)

theorem copied_reg (s : State) (target source : Reg) :
    runDecoded [.logicalShift .W64 .ORR target .xzr source .LSL 0] s =
      (s.writeReg64 target (s.readReg64 source)).setPC (s.pc + 4#64) := by
  simp [runDecoded, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.setPC, State.advancePC]

theorem saved_source (s : State) : (savedDestination s).readReg64 .x0 = s.readReg64 .x0 := by
  simp [savedDestination, allocated, enteredState, State.setPC, State.setMem, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, Reg.x1, Reg.x0, Reg.x29, Reg.x19]

theorem saved_memory (s : State) : (savedDestination s).mem = frameMem s 96#64 := rfl

private theorem allocated_dest (s : State) : (allocated s).readReg64 .x1 = s.readReg64 .x1 := by
  simp [allocated, enteredState, State.setPC, State.setMem, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, Reg.x1, Reg.x29]

theorem prefix_effect {base : Word} (c : Invocation base) : runDecoded loadPrefix c.cpu = prefixState c.cpu := by
  let s := c.cpu
  have grants := c.entryGrants
  have frame := enter_code s 96#64 grants.stackAligned grants.savedAligned grants.saved
  have room : argumentAddress (enteredState s 96#64) = locals s := by
    change s.sp - 96#64 - 48#64 = s.sp - 144#64
    rw [BitVec.sub_sub]
    rfl
  have alloc : runDecoded [.addSubImm .W64 .SUB .sp .sp 48 false] (enteredState s 96#64) = allocated s := by
    rw [allocate, room]
    simp only [allocated, show (enteredState s 96#64).pc = s.pc + 28#64 from rfl, BitVec.add_assoc]
    rfl
  have copy : runDecoded [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0] (allocated s) = savedDestination s := by
    rw [copied_reg, allocated_dest]
    simp only [savedDestination, allocated, State.setPC, BitVec.add_assoc]
    rfl
  have read : Reads (savedDestination s).mem ((savedDestination s).readReg64 .x0) := by
    intro i
    rw [saved_source, saved_memory]
    unfold frameMem
    exact writeWords_canRead _ _ _ _ _ _ (c.reads i)
  have split : loadPrefix = (Crypto.HMACSHA256.ARM64.saveCode 96#64 ++
      [.addSubImm .W64 .SUB .sp .sp 48 false]) ++ [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0] ++
      loadAndSwap := by simp only [loadPrefix, List.append_assoc, List.singleton_append]; rfl
  rw [split, run_append, run_append, run_append, frame, alloc, copy, load_effect _ read]
  rfl

theorem prefix_pc (s : State) : (prefixState s).pc = s.pc + 72#64 := by
  change s.pc + 36#64 + 36#64 = _
  rw [BitVec.add_assoc]
  rfl

theorem prefix_stack (s : State) : (prefixState s).sp = locals s := rfl
theorem prefix_memory (s : State) : (prefixState s).mem = frameMem s 96#64 := rfl
theorem prefix_status (s : State) : (prefixState s).status = s.status := rfl

theorem prefix_number (s : State) :
    numberRegs (prefixState s) = reverseWords (readWords (frameMem s 96#64) (s.readReg64 .x0)) := by
  have src : (savedDestination s).regs.regs 0#5 = s.regs.regs 0#5 := saved_source s
  unfold prefixState loadedWords numberRegs
  simp [src, saved_memory, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14]

theorem prefix_reg (s : State) : (prefixState s).readReg64 .x19 = s.readReg64 .x1 := by
  simp [prefixState, loadedWords, savedDestination, State.readReg64, State.writeReg64, State.setPC,
    RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x19]

private theorem after_saved (s : State) (p : Word) (past : 176 ≤ (p - (stackRegion s).base).toNat) :
    96 ≤ (p - (s.sp - 96#64)).toNat := by
  rw [saved_address, ← BitVec.sub_sub, BitVec.toNat_sub]
  have width := (p - (stackRegion s).base).isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ← BitVec.sub_sub]
  omega

theorem frame_keeps {base : Word} (c : Invocation base) (p : Word)
    (outside : ¬(stackRegion c.cpu).Contains p) :
    (frameMem c.cpu 96#64).cells p = c.cpu.mem.cells p := by
  have past : 176 ≤ (p - (stackRegion c.cpu).base).toNat := caller_outside_delta _ c.stackValid p outside
  exact writeWords_outside _ _ _ _ _ (after_saved _ _ past)

theorem frame_word {base : Word} (c : Invocation base) (r : Region) (valid : r.Valid)
    (apart : (stackRegion c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (frameMem c.cpu 96#64).read64 (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  apply frame_keeps c
  intro member
  apply apart _ ⟨member, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by have := i.isLt; omega)

theorem frame_words {base : Word} (c : Invocation base) (r : Region) (valid : r.Valid)
    (apart : (stackRegion c.cpu).Disjoint r) (fits : 48 ≤ r.bytes) :
    readWords (frameMem c.cpu 96#64) r.base = readWords c.cpu.mem r.base := by
  have limb (off : Nat) (room : off + 8 ≤ 48) := frame_word c r valid apart off (room.trans fits)
  have low := limb 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at low
  have w8 : (frameMem c.cpu 96#64).read64 (r.base + (8 : Word)) =
      c.cpu.mem.read64 (r.base + (8 : Word)) := limb 8 (by decide)
  have w16 : (frameMem c.cpu 96#64).read64 (r.base + (16 : Word)) =
      c.cpu.mem.read64 (r.base + (16 : Word)) := limb 16 (by decide)
  have w24 : (frameMem c.cpu 96#64).read64 (r.base + (24 : Word)) =
      c.cpu.mem.read64 (r.base + (24 : Word)) := limb 24 (by decide)
  have w32 : (frameMem c.cpu 96#64).read64 (r.base + (32 : Word)) =
      c.cpu.mem.read64 (r.base + (32 : Word)) := limb 32 (by decide)
  have w40 : (frameMem c.cpu 96#64).read64 (r.base + (40 : Word)) =
      c.cpu.mem.read64 (r.base + (40 : Word)) := limb 40 (by decide)
  unfold readWords
  rw [low, w8, w16, w24, w32, w40]

attribute [local irreducible] prefixState

theorem frame_input {base : Word} (c : Invocation base) :
    readWords (frameMem c.cpu 96#64) (inputRegion c.cpu).base =
      readWords c.cpu.mem (inputRegion c.cpu).base := by
  apply frame_words c (inputRegion c.cpu) c.inputValid
  · exact fun p hit => c.separated p (.inl hit.1) (.inr (.inr (.inr (.inr (.inr hit.2)))))
  · exact Nat.le_refl 48

theorem prefix_source {base : Word} (c : Invocation base) :
    numberRegs (prefixState c.cpu) = reverseWords (readWords c.cpu.mem (inputRegion c.cpu).base) := by
  have atInput : (inputRegion c.cpu).base = c.cpu.readReg64 .x0 := rfl
  exact (prefix_number c.cpu).trans
    ((congrArg (fun p => reverseWords (readWords (frameMem c.cpu 96#64) p)) atInput.symm).trans
      (congrArg reverseWords (frame_input c)))

end Crypto.BlsFpFromBytes.StandardARM64

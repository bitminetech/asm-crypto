import Proofs.KzgFrFromBytes.ARMCall

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Kzg.FrFromDigest (digestAt decodeWord reverse_load_word)
open Crypto.Kzg.FrFromDigest.ARM64 (DigestGrant load_digest loadedWords loadAndSwap allocate locals argumentAddress)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem read64_eq_of_cells writeWords_canRead writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.Poly1305.ARM64 (run_append)

abbrev pword := BitVec 64

def allocated (s : State) : State :=
  let frame := enteredState s 96#64
  (frame.writeReg64 .sp (locals s)).setPC (s.pc + 32#64)

def savedDestination (s : State) : State :=
  ((allocated s).writeReg64 .x19 (s.readReg64 .x0)).setPC (s.pc + 36#64)

def prefixState (s : State) : State := loadedWords (savedDestination s)

theorem copied_reg (s : State) (target source : Reg) :
    runDecoded [.logicalShift .W64 .ORR target .xzr source .LSL 0] s =
      (s.writeReg64 target (s.readReg64 source)).setPC (s.pc + 4#64) := by
  simp [runDecoded, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.setPC, State.advancePC]

theorem saved_source (s : State) : (savedDestination s).readReg64 .x1 = s.readReg64 .x1 := by
  simp [savedDestination, allocated, enteredState, State.setPC, State.setMem, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x29, Reg.x19]

theorem saved_memory (s : State) : (savedDestination s).mem = frameMem s 96#64 := rfl

private theorem allocated_dest (s : State) : (allocated s).readReg64 .x0 = s.readReg64 .x0 := by
  simp [allocated, enteredState, State.setPC, State.setMem, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, Reg.x0, Reg.x29]

theorem prefix_effect {base : pword} (c : Invocation base) : runDecoded loadPrefix c.cpu = prefixState c.cpu := by
  let s := c.cpu
  have grants := c.entryGrants
  have frame := enter_code s 96#64 grants.stackAligned grants.savedAligned grants.saved
  have room : argumentAddress (enteredState s 96#64) = locals s := by
    change s.sp - 96#64 - 32#64 = s.sp - 128#64
    rw [BitVec.sub_sub]
    rfl
  have alloc : runDecoded [.addSubImm .W64 .SUB .sp .sp 32 false] (enteredState s 96#64) = allocated s := by
    rw [allocate, room]
    simp only [allocated, show (enteredState s 96#64).pc = s.pc + 28#64 from rfl, BitVec.add_assoc]
    rfl
  have copy : runDecoded [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0] (allocated s) = savedDestination s := by
    rw [copied_reg, allocated_dest]
    simp only [savedDestination, allocated, State.setPC, BitVec.add_assoc]
    rfl
  have read : DigestGrant (savedDestination s) := by
    rcases grants.sourceRead with ⟨a,b,d,e⟩
    constructor <;> rw [saved_source, saved_memory] <;> unfold frameMem <;> apply writeWords_canRead
    · exact a
    · exact b
    · exact d
    · exact e
  have split : loadPrefix = (Crypto.HMACSHA256.ARM64.saveCode 96#64 ++
      [.addSubImm .W64 .SUB .sp .sp 32 false]) ++ [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0] ++
      loadAndSwap := by simp only [loadPrefix, List.append_assoc, List.singleton_append]; rfl
  rw [split, run_append, run_append, run_append, frame, alloc, copy, load_digest _ read]
  rfl

theorem prefix_pc (s : State) : (prefixState s).pc = s.pc + 60#64 := by
  change s.pc + 36#64 + 24#64 = _
  rw [BitVec.add_assoc]
  rfl

theorem prefix_stack (s : State) : (prefixState s).sp = locals s := rfl
theorem prefix_memory (s : State) : (prefixState s).mem = frameMem s 96#64 := rfl
theorem prefix_status (s : State) : (prefixState s).status = s.status := rfl

theorem prefix_number (s : State) :
    numberRegs (prefixState s) = FrFromDigest.digestWords (frameMem s 96#64) (s.readReg64 .x1) := by
  have src : (savedDestination s).regs.regs 1#5 = s.regs.regs 1#5 := saved_source s
  unfold prefixState loadedWords numberRegs
  simp [src, saved_memory, State.setPC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12]

theorem prefix_reg (s : State) :
    (prefixState s).readReg64 .x19 = s.readReg64 .x0 := by
  simp [prefixState, loadedWords, savedDestination, State.readReg64, State.writeReg64, State.setPC,
    RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x19]

private theorem after_saved (s : State) (p : pword) (past : 128 ≤ (p - locals s).toNat) :
    96 ≤ (p - (s.sp - 96#64)).toNat := by
  have address : s.sp - 96#64 = locals s + 32#64 := by
    simp only [locals, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [address, ← BitVec.sub_sub, BitVec.toNat_sub]
  have width := (p - locals s).isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ← BitVec.sub_sub]
  omega

theorem frame_keeps {base : pword} (c : Invocation base) (p : pword)
    (outside : ¬(stackRegion c.cpu).Contains p) :
    (frameMem c.cpu 96#64).cells p = c.cpu.mem.cells p := by
  have past : 128 ≤ (p - locals c.cpu).toNat := caller_outside_delta _ c.stackValid p outside
  exact writeWords_outside _ _ _ _ _ (after_saved _ _ past)

theorem frame_word {base : pword} (c : Invocation base) (r : Region) (valid : r.Valid)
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

theorem digest_preserved {base : pword} (c : Invocation base) :
    FrFromDigest.digestWords (frameMem c.cpu 96#64) (c.cpu.readReg64 .x1) =
       FrFromDigest.digestWords c.cpu.mem (c.cpu.readReg64 .x1) := by
  have addr : (inputRegion c.cpu).base = c.cpu.readReg64 .x1 := rfl
  have low := frame_word c _ c.inputValid c.stackInput 0 (by change 8 ≤ 32; decide)
  simp only [BitVec.add_zero, addr] at low
  simp only [FrFromDigest.digestWords, ← reverse_load_word]
  rw [low, ← addr, frame_word c _ c.inputValid c.stackInput 8 (by change 16 ≤ 32; decide),
    frame_word c _ c.inputValid c.stackInput 16 (by change 24 ≤ 32; decide),
    frame_word c _ c.inputValid c.stackInput 24 (by change 32 ≤ 32; decide)]

end Crypto.Kzg.FrFromBytes.ARM64

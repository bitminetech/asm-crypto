import Proofs.KzgBlobToPoly.ARMInvocation
import Proofs.HMACSHA256.ARM64Entry

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded caller_region_write caller_region_read caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code saveCode frameMem savedRegister writeWords_canRead writeWords_outside read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)

def entered (s : State) : State :=
  let saved := enteredState s 96
  ((((saved.writeReg64 .x19 (s.readReg64 .x2)).writeReg64 .x20
    (s.readReg64 .x0)).writeReg64 .x21 (countWord s)).writeReg64 .x22 0).setPC (s.pc + 44#64)

private theorem load_count (s : State) (read : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    execute countLoad s = (s.writeReg64 .x21 (countWord s)).advancePC := by
  have grant : s.mem.canRead (s.regs.read 1#5) 8 = true := read
  simp [countLoad, execute, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.setPC, State.advancePC, MemWidth.bytes, Memory.readSized,
    countWord, countArea, grant]

structure Entered (s t : State) : Prop where
  pc : t.pc = s.pc + 44#64
  stack : t.sp = s.sp - 96#64
  output : t.readReg64 .x19 = s.readReg64 .x2
  input : t.readReg64 .x20 = s.readReg64 .x0
  count : t.readReg64 .x21 = countWord s
  index : t.readReg64 .x22 = 0
  memory : t.mem = frameMem s 96
  live : t.status = s.status

private theorem stack_bits (sp : Word) (r : Nat) (aligned : sp.toNat % 16 = 0)
    (available : r ≤ sp.toNat) (size : r % 16 = 0) :
    (sp - BitVec.ofNat 64 r) &&& 15#64 = 0#64 := by
  have addr := Crypto.HMACSHA256.stackRegion_aligned sp r aligned size available
  apply BitVec.eq_of_toNat_eq
  change ((sp - BitVec.ofNat 64 r) &&& 15#64).toNat = 0
  rw [BitVec.toNat_and]
  change (sp - BitVec.ofNat 64 r).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact addr

structure SaveGrants (s : State) : Prop where
  aligned : s.spAligned = true
  saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem save_grants {base : Word} (c : Invocation base) : SaveGrants c.cpu := by
  have aligned : c.cpu.spAligned = true := by
    have sp := stack_bits c.cpu.sp 0 c.stackAligned (Nat.zero_le _) (by decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, State.spAligned, beq_iff_eq] using sp
  have savedAligned := stack_bits c.cpu.sp 96 c.stackAligned (by have := c.stackSpace; omega) (by decide)
  have writes (i : Fin 12) : c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have atOffset := caller_region_write c.cpu.mem (frameArea c.cpu) c.frame_valid c.stackWritable
      (128 + 8 * i.val) 8 (by change 128 + 8 * i.val + 8 ≤ 224; omega)
    have address : (frameArea c.cpu).base + BitVec.ofNat 64 (128 + 8 * i.val) =
        c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) := by
      change c.cpu.sp - 224#64 + BitVec.ofNat 64 (128 + 8 * i.val) = _
      have adjust (sp : Word) : sp - 224#64 + 128#64 = sp - 96#64 := by
        have size : 96#64 + 128#64 = 224#64 := by decide +kernel
        have parts := (BitVec.sub_sub sp 96#64 128#64).trans (congrArg (sp - ·) size)
        exact (congrArg (· + 128#64) parts.symm).trans (BitVec.sub_add_cancel _ _)
      calc
        _ = (c.cpu.sp - 224#64 + 128#64) + BitVec.ofNat 64 (8 * i.val) := by
          rw [BitVec.ofNat_add, BitVec.add_assoc]
        _ = _ := congrArg (fun p : Word => p + BitVec.ofNat 64 (8 * i.val)) (adjust c.cpu.sp)
    exact (congrArg (fun p => c.cpu.mem.canWrite p 8) address |>.symm).trans atOffset
  exact ⟨aligned, savedAligned, writes⟩

theorem enter_effect {base : Word} (c : Invocation base) :
    runDecoded enter c.cpu = entered c.cpu := by
  let s := c.cpu
  have grants := save_grants c
  have prologue := enter_code s 96 grants.aligned grants.saveAligned grants.writes
  have member : countArea s ∈ fixedRegions base s := by simp [fixedRegions]
  have valid := c.fixedValid _ member
  have read : s.mem.canRead (s.readReg64 .x1) 8 = true := by
    simpa [countArea] using caller_region_read s.mem (countArea s) valid (c.fixedReadable _ member)
      0 8 (by decide : 0 + 8 ≤ 8)
  have slot : regionSlice (frameArea s) 128 96 = stackRegion s.sp 96 := by
    rw [frameArea, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have stable : (frameMem s 96).read64 (s.readReg64 .x1) = countWord s := by
    apply read64_eq_of_cells
    intro i
    have inside := caller_region_contains_offset (countArea s) valid i.val i.isLt
    have away : ¬(regionSlice (frameArea s) 128 96).Contains (s.readReg64 .x1 + BitVec.ofNat 64 i.val) := by
      intro hit
      exact c.stackFixed _ member _ ⟨regionSlice_inside _ _ _ c.frame_valid (by change 128 + 96 ≤ 224; decide) _ hit, inside⟩
    have validSave := regionSlice_valid (frameArea s) 128 96 c.frame_valid (by change 128 + 96 ≤ 224; decide)
    rw [slot] at away validSave
    exact writeWords_outside _ _ _ 12 _ (caller_outside_delta _ validSave _ away)
  let saved := enteredState s 96
  let pre := ((saved.writeReg64 .x19 (s.readReg64 .x2)).writeReg64 .x20
    (s.readReg64 .x0)).setPC (s.pc + 36#64)
  have head : runDecoded [move .x19 .x2, move .x20 .x0] saved = pre := by
    simp (config := {decide := true}) [runDecoded, pre, saved, enteredState, move,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, State.setPC, State.advancePC,
      State.setMem, State.writeReg, State.writeReg64, State.readReg, State.readReg64,
      RegFile.read, RegFile.write, Reg.x0, Reg.x2, Reg.x19, Reg.x20, Reg.x29, Reg.xzr, BitVec.add_assoc]
  have reg : pre.readReg64 .x1 = s.readReg64 .x1 := by
    simp (config := {decide := true}) [pre, saved, enteredState, State.setPC, State.setMem,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write,
      Reg.x1, Reg.x19, Reg.x20, Reg.x29]
  have mem : pre.mem = frameMem s 96 := rfl
  have ready : pre.mem.canRead (pre.readReg64 .x1) 8 = true := by
    rw [mem, reg]
    exact writeWords_canRead _ _ _ _ _ _ read
  have value : countWord pre = countWord s := by
    rw [countWord, countArea, mem, reg]
    exact stable
  change runDecoded (saveCode 96 ++ ([move .x19 .x2, move .x20 .x0] ++
    [countLoad, .moveWide .W64 .MOVZ .x22 0 0])) s = _
  rw [run_append, prologue, run_append, head]
  change execute (.moveWide .W64 .MOVZ .x22 0 0) (execute countLoad pre) = _
  rw [load_count _ ready, value]
  simp [pre, entered, execute, execInstWithSvc, execMoveWide,
    State.advancePC, State.setPC, State.writeReg64, State.writeReg, BitVec.add_assoc, saved, s]

theorem enter_fields {base : Word} (c : Invocation base) : Entered c.cpu (entered c.cpu) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;>
    simp (config := {decide := true}) [entered, enteredState, State.writeReg64, State.readReg64, State.setPC,
      State.writeReg, State.readReg, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x2,
      Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x29]

end Crypto.Kzg.BlobToPoly.ARM64

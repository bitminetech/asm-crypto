import Proofs.KzgShiftVals.ARMLinked
import Proofs.HMACSHA256.ARM64Entry
import Proofs.KzgFrFromU64.ARMEntry

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_write)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code saveCode frameMem savedRegister read64_eq_of_cells writeWords_outside)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)

def entered (s : State) : State := runDecoded enter s

private theorem operands_effect (s : State)
    (reads : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    runDecoded [move .x19 .x0, countLoad, move .x21 .x2] s =
      (((s.writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20 (s.mem.read64 (s.readReg64 .x1))).writeReg64 .x21
        (s.readReg64 .x2)).setPC (s.pc + 12#64) := by
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at reads
  simp (config := {decide := true}) [runDecoded, move, countLoad, reads, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.readSized, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x19, Reg.x20, Reg.x21, BitVec.add_assoc]

private theorem allocate (s : State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 64 false] s =
      (s.writeReg64 .sp (s.sp - 64#64)).setPC (s.pc + 4#64) := by
  have subtract : (AddWithCarry64 s.sp 18446744073709551551#64 true).1 = s.sp - 64#64 :=
    Crypto.ARM64.Imported.addWithCarry64_sub s.sp 64#64
  simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, subtract]

private theorem entered_effect (s : State) (aligned : s.spAligned = true)
    (savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (reads : (frameMem s 96).canRead (s.readReg64 .x1) 8 = true)
    (countSame : (frameMem s 96).read64 (s.readReg64 .x1) = s.mem.read64 (s.readReg64 .x1))
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    entered s =
      (((((enteredState s 96).writeReg64 .sp (s.sp - 160#64)).writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20
        (s.mem.read64 (s.readReg64 .x1))).writeReg64 .x21 (s.readReg64 .x2)).setPC (s.pc + 44#64) := by
  have saved := enter_code s 96 aligned savedAligned writes
  have shape : enter = saveCode 96 ++ ([.addSubImm .W64 .SUB .sp .sp 64 false] ++
      [move .x19 .x0, countLoad, move .x21 .x2]) := rfl
  rw [entered, shape, run_append, run_append, saved, allocate]
  let savedState := enteredState s 96
  have readAllocated : ((savedState.writeReg64 .sp (savedState.sp - 64#64)).setPC
      (savedState.pc + 4#64)).mem.canRead
      (((savedState.writeReg64 .sp (savedState.sp - 64#64)).setPC
      (savedState.pc + 4#64)).readReg64 .x1) 8 = true := by
    simpa [savedState, enteredState, State.writeReg64, State.readReg64, State.setPC, State.writeReg, State.readReg, State.setMem,
      RegFile.read, RegFile.write, Reg.x1, Reg.x29] using reads
  rw [operands_effect _ readAllocated]
  have sp : savedState.sp - 64#64 = s.sp - 160#64 := by
    change s.sp - 96#64 - 64#64 = _
    rw [BitVec.sub_sub]
    rfl
  rw [sp]
  change (frameMem s 96).read64 (s.regs.regs 1#5) = s.mem.read64 (s.regs.regs 1#5) at countSame
  dsimp only [savedState]
  simp (config := {decide := true}) [enteredState, State.writeReg64, State.readReg64, State.setPC, State.writeReg,
    State.readReg, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x29, BitVec.add_assoc]
  funext i
  exact congrArg (fun count => if i = 21#5 then s.regs.regs 2#5 else
    if i = 20#5 then count else if i = 19#5 then s.regs.regs 0#5 else
    if i = 29#5 then s.sp - 96#64 else s.regs.regs i) countSame

structure Entered (s t : State) : Prop where
  pc : t.pc = s.pc + 44#64
  stack : t.sp = (frameArea s).base
  values : t.readReg64 .x19 = s.readReg64 .x0
  count : t.readReg64 .x20 = s.mem.read64 (s.readReg64 .x1)
  factor : t.readReg64 .x21 = s.readReg64 .x2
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
      (64 + 8 * i.val) 8 (by change 64 + 8 * i.val + 8 ≤ 160; omega)
    have address : (frameArea c.cpu).base + BitVec.ofNat 64 (64 + 8 * i.val) =
        c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) := by
      change c.cpu.sp - 160#64 + BitVec.ofNat 64 (64 + 8 * i.val) = _
      have adjust (sp : Word) : sp - 160#64 + 64#64 = sp - 96#64 := by
        have size : 96#64 + 64#64 = 160#64 := by decide +kernel
        have parts := (BitVec.sub_sub sp 96#64 64#64).trans (congrArg (sp - ·) size)
        exact (congrArg (· + 64#64) parts.symm).trans (BitVec.sub_add_cancel _ _)
      calc
        _ = (c.cpu.sp - 160#64 + 64#64) + BitVec.ofNat 64 (8 * i.val) := by
          rw [BitVec.ofNat_add, BitVec.add_assoc]
        _ = _ := congrArg (fun p : Word => p + BitVec.ofNat 64 (8 * i.val)) (adjust c.cpu.sp)
    exact (congrArg (fun p => c.cpu.mem.canWrite p 8) address |>.symm).trans atOffset
  exact ⟨aligned, savedAligned, writes⟩

theorem count_grant_after_save {base : Word} (c : Invocation base) :
    (enteredState c.cpu 96).mem.canRead ((enteredState c.cpu 96).readReg64 .x1) 8 = true := by
  have allowed := Crypto.ARM64.Imported.caller_region_read c.cpu.mem (countArea c.cpu) c.countValid
    c.countReadable 0 8 (by change 0 + 8 ≤ 8; decide)
  simp only [countArea, BitVec.add_zero] at allowed
  have frameReads : (frameMem c.cpu 96).canRead (c.cpu.readReg64 .x1) 8 = true := by
    rw [frameMem, Crypto.HMACSHA256.ARM64.writeWords_canRead]
    exact allowed
  simpa [enteredState, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
    State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x1, Reg.x29] using frameReads

theorem enter_fields {base : Word} (c : Invocation base) : Entered c.cpu (entered c.cpu) := by
  obtain ⟨aligned, savedAligned, writes⟩ := save_grants c
  have frameReads : (frameMem c.cpu 96).canRead (c.cpu.readReg64 .x1) 8 = true := by
    simpa [enteredState, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x1, Reg.x29] using count_grant_after_save c
  have same : (frameMem c.cpu 96).read64 (c.cpu.readReg64 .x1) = c.cpu.mem.read64 (c.cpu.readReg64 .x1) := by
    apply read64_eq_of_cells
    intro i
    have here := Crypto.ARM64.Imported.caller_region_contains_offset _ c.countValid i.val i.isLt
    have saved : (⟨c.cpu.sp - 96#64, 96⟩ : Crypto.Baseline.Region).Valid :=
      Crypto.HMACSHA256.stackRegion_valid _ _ (show 96 ≤ c.cpu.sp.toNat from by have := c.stackSpace; omega)
    have outside : ¬(⟨c.cpu.sp - 96#64, 96⟩ : Crypto.Baseline.Region).Contains
        (c.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) := by
      intro hit
      apply c.stackCount _ ⟨?_, here⟩
      have eq : Crypto.HMACSHA256.regionSlice (frameArea c.cpu) 64 96 =
          (⟨c.cpu.sp - 96#64, 96⟩ : Crypto.Baseline.Region) :=
        Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)
      rw [← eq] at hit
      exact Crypto.HMACSHA256.regionSlice_inside _ _ _ c.frame_valid (by change 64 + 96 ≤ 160; decide) _ hit
    rw [frameMem]
    exact writeWords_outside _ _ _ _ _ (by
      have h := Crypto.ARM64.Imported.caller_outside_delta _ saved _ outside
      change 96 ≤ _ at h
      omega)
  rw [entered_effect _ aligned savedAligned frameReads same writes]
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩ <;>
    simp [State.writeReg64, State.readReg64, State.setPC, State.writeReg, State.readReg,
      RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21]

end Crypto.Kzg.ShiftVals.ARM64

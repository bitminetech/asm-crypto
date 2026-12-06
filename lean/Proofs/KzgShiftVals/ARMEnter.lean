import Proofs.KzgShiftVals.ARMLinked
import Proofs.HMACSHA256.ARM64Entry
import Proofs.KzgFrFromU64.ARMEntry

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_write)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code saveCode frameMem savedRegister)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)

def entered (s : State) : State := runDecoded enter s

private theorem operands_effect (s : State) :
    runDecoded [move .x19 .x0, move .x20 .x1, move .x21 .x2] s =
      (((s.writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20 (s.readReg64 .x1)).writeReg64 .x21
        (s.readReg64 .x2)).setPC (s.pc + 12#64) := by
  simp (config := {decide := true}) [runDecoded, move, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x19, Reg.x20, Reg.x21, BitVec.add_assoc]

private theorem entered_effect (s : State) (aligned : s.spAligned = true)
    (savedAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    entered s =
      (((((enteredState s 96).writeReg64 .sp (s.sp - 128#64)).writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20
        (s.readReg64 .x1)).writeReg64 .x21 (s.readReg64 .x2)).setPC (s.pc + 44#64) := by
  have saved := enter_code s 96 aligned savedAligned writes
  have shape : enter = saveCode 96 ++ ([.addSubImm .W64 .SUB .sp .sp 32 false] ++
      [move .x19 .x0, move .x20 .x1, move .x21 .x2]) := rfl
  rw [entered, shape, run_append, run_append, saved, Crypto.Kzg.FrFromU64.ARM64.allocate, operands_effect]
  have sp : Crypto.Kzg.FrFromU64.ARM64.argumentAddress (enteredState s 96) = s.sp - 128#64 := by
    change s.sp - 96#64 - 32#64 = _
    rw [BitVec.sub_sub]
    rfl
  rw [sp]
  simp (config := {decide := true}) [enteredState, State.writeReg64, State.readReg64, State.setPC, State.writeReg,
    State.readReg, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x29, BitVec.add_assoc]

structure Entered (s t : State) : Prop where
  pc : t.pc = s.pc + 44#64
  stack : t.sp = (frameArea s).base
  values : t.readReg64 .x19 = s.readReg64 .x0
  count : t.readReg64 .x20 = s.readReg64 .x1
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
      (32 + 8 * i.val) 8 (by change 32 + 8 * i.val + 8 ≤ 128; omega)
    have address : (frameArea c.cpu).base + BitVec.ofNat 64 (32 + 8 * i.val) =
        c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) := by
      change c.cpu.sp - 128#64 + BitVec.ofNat 64 (32 + 8 * i.val) = _
      have adjust (sp : Word) : sp - 128#64 + 32#64 = sp - 96#64 := by
        have size : 96#64 + 32#64 = 128#64 := by decide +kernel
        have parts := (BitVec.sub_sub sp 96#64 32#64).trans (congrArg (sp - ·) size)
        exact (congrArg (· + 32#64) parts.symm).trans (BitVec.sub_add_cancel _ _)
      calc
        _ = (c.cpu.sp - 128#64 + 32#64) + BitVec.ofNat 64 (8 * i.val) := by
          rw [BitVec.ofNat_add, BitVec.add_assoc]
        _ = _ := congrArg (fun p : Word => p + BitVec.ofNat 64 (8 * i.val)) (adjust c.cpu.sp)
    exact (congrArg (fun p => c.cpu.mem.canWrite p 8) address |>.symm).trans atOffset
  exact ⟨aligned, savedAligned, writes⟩

theorem enter_fields {base : Word} (c : Invocation base) : Entered c.cpu (entered c.cpu) := by
  obtain ⟨aligned, savedAligned, writes⟩ := save_grants c
  rw [entered_effect _ aligned savedAligned writes]
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩ <;>
    simp [State.writeReg64, State.readReg64, State.setPC, State.writeReg, State.readReg,
      RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x21]

end Crypto.Kzg.ShiftVals.ARM64

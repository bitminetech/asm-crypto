import Proofs.AES128CTR.ARM64Code
import Proofs.AES128CTR.Capacity
import Proofs.HMACSHA256.ARM64Guard
import Proofs.Poly1305.ARM64Replay

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub carry64_sub_ge)
open Crypto.HMACSHA256.ARM64 (branch_step)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

def capacityCheck : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .x9 .x9 24#12 false, .bCond .CC 0x48#64]

def countCheck : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x23 .LSL 0, .bCond .CC 0x40#64]

theorem guard_bound :
    checkStraightLine (routineImage ctrInstructions) 0x3c capacityCheck = true ∧
      checkStraightLine (routineImage ctrInstructions) 0x44 countCheck = true := by
  decide +kernel

private theorem sub_step (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUBS .x9 .x9 24#12 false) s =
      let arithmetic := Arm64.AddWithCarry64 (s.readReg64 .x9) (~~~24#64) true
      ((s.writeReg64 .x9 (s.readReg64 .x9 - 24#64)).setPState arithmetic.2).advancePC := by
  let arithmetic := Arm64.AddWithCarry64 (s.readReg64 .x9) (~~~24#64) true
  change ((s.writeReg64 .x9 arithmetic.1).setPState arithmetic.2).advancePC = _
  rw [show arithmetic.1 = s.readReg64 .x9 - 24#64 from addWithCarry64_sub _ _]

private theorem cmp_step (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubShift .W64 .SUBS .xzr .x9 .x23 .LSL 0) s =
      let arithmetic := Arm64.AddWithCarry64 (s.readReg64 .x9) (~~~s.readReg64 .x23) true
      (s.setPState arithmetic.2).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal,
    Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]

private theorem branch_pc (s : Arm64.State) (a b : BitVec 64) (width taken : BitVec 64) :
    let flags := (Arm64.AddWithCarry64 a (~~~b) true).2
    (Arm64.execInstWithSvc Arm64.noSyscalls (.bCond .CC taken)
      ((s.setPC (s.pc + width)).setPState flags)).pc =
      if a.toNat < b.toNat then s.pc + width + taken else s.pc + width + 4#64 := by
  dsimp only
  rw [branch_step]
  simp only [Arm64.State.setPC, Arm64.State.setPState, carry64_sub_ge]
  by_cases h : a.toNat < b.toNat <;> simp [h, Nat.not_le.mpr, Nat.le_of_not_gt]

theorem capacity_result (s : Arm64.State) :
    let out := runDecoded capacityCheck s
    out.pc = (if (s.readReg64 .x9).toNat < 24 then s.pc + 0x4c#64 else s.pc + 8#64) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x23 = s.readReg64 .x23 ∧
      out.readReg64 .x9 = s.readReg64 .x9 - 24#64 := by
  simp only [capacityCheck, runDecoded, sub_step]
  have result := branch_pc (s.writeReg64 .x9 (s.readReg64 .x9 - 24#64)) (s.readReg64 .x9) 24#64 4#64 0x48#64
  constructor
  · simpa [Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState, BitVec.add_assoc] using result
  · simp (config := {decide := true}) [branch_step, Arm64.State.setPC, Arm64.State.setPState,
      Arm64.State.advancePC, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem count_result (s : Arm64.State) :
    let out := runDecoded countCheck s
    out.pc = (if (s.readReg64 .x9).toNat < (s.readReg64 .x23).toNat then s.pc + 0x44#64 else s.pc + 8#64) ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.readReg64 .x0 = s.readReg64 .x0 := by
  simp only [countCheck, runDecoded, cmp_step]
  have result := branch_pc s (s.readReg64 .x9) (s.readReg64 .x23) 4#64 0x40#64
  constructor
  · simpa [Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState, BitVec.add_assoc] using result
  · simp [branch_step, Arm64.State.setPC, Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.readReg64]

def runGuard (s : Arm64.State) : Arm64.State :=
  let checked := runDecoded capacityCheck s
  if checked.pc = s.pc + 8#64 then runDecoded countCheck checked else checked

theorem guard_effect (s : Arm64.State) :
    let out := runGuard s
    out.pc = (if (s.readReg64 .x9).toNat < 24 + (s.readReg64 .x23).toNat then
      s.pc + 0x4c#64 else s.pc + 16#64) ∧ out.mem = s.mem ∧ out.sp = s.sp ∧
      out.status = s.status ∧ out.readReg64 .x0 = s.readReg64 .x0 := by
  let checked := runDecoded capacityCheck s
  obtain ⟨pc, mem, sp, live, status, count, capacity⟩ := capacity_result s
  change checked.pc = _ at pc
  have capacitySpec := capacity_guard (s.readReg64 .x9) (s.readReg64 .x23)
  have branches : s.pc + 0x4c#64 ≠ s.pc + 8#64 :=
    fun eq => (by decide : 0x4c#64 ≠ 8#64) ((BitVec.add_right_inj s.pc).mp eq)
  change let out := if checked.pc = s.pc + 8#64 then runDecoded countCheck checked else checked
    out.pc = _ ∧ out.mem = s.mem ∧ out.sp = s.sp ∧
      out.status = s.status ∧ out.readReg64 .x0 = s.readReg64 .x0
  dsimp only
  by_cases under : (s.readReg64 .x9).toNat < 24
  · have below := capacitySpec.mp (.inl under)
    have jump : checked.pc = s.pc + 0x4c#64 := by rw [pc, if_pos under]
    rw [if_neg (fun eq => branches (jump.symm.trans eq)), jump, if_pos below]
    exact ⟨rfl, mem, sp, live, status⟩
  · have next : checked.pc = s.pc + 8#64 := by rw [pc, if_neg under]
    have condition : (checked.readReg64 .x9).toNat < (checked.readReg64 .x23).toNat ↔
        (s.readReg64 .x9).toNat < 24 + (s.readReg64 .x23).toNat := by
      rw [count, capacity]
      simpa only [under, false_or] using capacitySpec
    obtain ⟨branch, mem', sp', live', status'⟩ := count_result checked
    rw [if_pos next]
    refine ⟨?_, mem'.trans mem, sp'.trans sp, live'.trans live, status'.trans status⟩
    rw [branch, next]
    by_cases h : (checked.readReg64 .x9).toNat < (checked.readReg64 .x23).toNat
    · simp only [if_pos h, if_pos (condition.mp h), BitVec.add_assoc]
      rfl
    · simp only [if_neg h, if_neg (fun below => h (condition.mpr below)), BitVec.add_assoc]
      rfl

end Crypto.AES128CTR.ARM64

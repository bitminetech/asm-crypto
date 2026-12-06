import Proofs.BlsG2Add.ARMCompare
import Proofs.BlsG2Add.Selection
import Proofs.BlsG2Double.ARMZero
import Proofs.BlsFp6Mul.ARMAddSub

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ChaCha20.ARM64 (execute)


theorem flag_mask_step (r : Reg) (s : State) :
    execute (flagMask r) s = (s.writeReg64 r (mask s.pstate.z)).advancePC := by
  cases z : s.pstate.z <;>
    simp [execute,flagMask,Arm64.execInstWithSvc,Arm64.execCondSelect,Arm64.ConditionHolds,
      State.readReg,State.readReg64,State.writeReg64,State.writeReg,Arm64.Reg.xzr,Arm64.RegFile.read,mask,BlsG1Add.mask,z]

theorem flag_mask_reg (r : Reg) (s : State) (known : r ∈ ([.x22,.x23,.x24,.x25] : List Reg)) :
    (execute (flagMask r) s).readReg64 r = mask s.pstate.z := by
  rw [flag_mask_step]
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at known
  rcases known with rfl | rfl | rfl | rfl <;>
    simp [State.advancePC,State.readReg64,State.writeReg64,State.writeReg,State.readReg,State.setPC,
    Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.x22,Arm64.Reg.x23,Arm64.Reg.x24,Arm64.Reg.x25]

private theorem compare_phase (s : State) (left right : BitVec 12) (dest : Reg) :
    runDecoded (comparison left right dest) s = execute (flagMask dest) (compared left right s) := by
  change runDecoded (compareFlags left right ++ [flagMask dest]) s = _
  rw [run_append]
  rfl

attribute [local irreducible] compared runDecoded

theorem compare_mask (s : State) (left right : BitVec 12) (dest : Reg)
    (good : dest ∈ ([.x22,.x23,.x24,.x25] : List Reg))
    (leftReads : PairReads s.mem (leftAddress s left)) (rightReads : PairReads s.mem (rightAddress s right)) :
    let t := runDecoded (comparison left right dest) s
    t.readReg64 dest = mask (pairEqual (readFp2 s.mem (leftAddress s left)).values
      (readFp2 s.mem (rightAddress s right)).values) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc+164#64 := by
  let mid := compared left right s
  have scan := compare_effect s left right leftReads rightReads
  dsimp only
  rw [compare_phase]
  refine ⟨(flag_mask_reg dest mid good).trans (congrArg mask scan.zero),?_,?_,?_,?_⟩
  all_goals rw [flag_mask_step]
  · exact scan.mem
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at good
    rcases good with rfl | rfl | rfl | rfl <;> exact scan.stack
  · exact scan.live
  · change mid.pc+4#64 = _
    rw [scan.pc,BitVec.add_assoc]
    rfl

end Crypto.BlsG2Add.ARM64

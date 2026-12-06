import Proofs.BlsFpSqrt.ARMCompareSeries
import Proofs.HMACSHA256.ARM64Guard

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (run_append)

def comparisonStart (s : State) : State := runDecoded compareHead s
def comparisonBody (s : State) : State := runDecoded (pairInstructions 3) (comparisonStart s)
def chosen (s : State) : State := runDecoded (compareEnd ++ statusBranch) (comparisonBody s)

structure CompareStart (s out : State) : Prop where
  left : out.readReg64 .x13 = s.sp + 48#64
  right : out.readReg64 .x14 = s.readReg64 .x20
  zero : out.readReg64 .x15 = 0#64
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  destination : out.readReg64 .x19 = s.readReg64 .x19
  source : out.readReg64 .x20 = s.readReg64 .x20
  link : out.readReg64 .lr = s.readReg64 .lr
  live : out.status = s.status
  pc : out.pc = s.pc + 12#64

private theorem compare_head : compareHead =
    [.addSubImm .W64 .ADD .x13 .sp 48 false, .addSubImm .W64 .ADD .x14 .x20 0 false,
      .moveWide .W64 .MOVZ .x15 0 0] := by
  decide +kernel

private theorem comparison_effect (s : State) (aligned : s.spAligned = true) :
    comparisonStart s =
      (((s.writeReg64 .x13 (s.sp + 48#64)).writeReg64 .x14 (s.readReg64 .x20)).writeReg64 .x15 0#64).setPC
        (s.pc + 12#64) := by
  simp (config := {decide := true}) [comparisonStart, compare_head, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, execMoveWide, checkRegSPAligned, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setPC, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc, aligned]

theorem comparison_start (s : State) (aligned : s.spAligned = true) :
    CompareStart s (comparisonStart s) := by
  rw [comparison_effect s aligned]
  constructor <;>
    simp (config := {decide := true}) only [reg_set_pc, reg_write_gpr, mem_set_pc, mem_write_gpr,
      sp_set_pc, sp_write_gpr, status_set_pc, status_write_reg64, pc_set_pc]
  all_goals try rfl

private theorem end_shape : compareEnd ++ statusBranch =
    [.addSubImm .W64 .SUBS .xzr .x15 0 false, .bCond .NE 72#64] := by
  decide +kernel

private theorem zero_after_compare (x : Word) :
    (AddWithCarry64 x 18446744073709551615#64 true).2.z = (x == 0#64) := by
  change ((AddWithCarry64 x (~~~0#64) true).1 == 0#64) = _
  rw [addWithCarry64_sub, BitVec.sub_zero]

private theorem route (s : State) :
    let flags := (AddWithCarry64 (s.readReg64 .x15) (~~~0#64) true).2
    runDecoded (compareEnd ++ statusBranch) s =
      (s.setPState flags).setPC (s.pc + if s.readReg64 .x15 = 0#64 then 8#64 else 76#64) := by
  rw [end_shape]
  by_cases zero : s.readReg64 .x15 = 0#64 <;>
    simp [runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
      State.writeReg64, ConditionHolds, State.advancePC, State.setPState, State.setPC,
      zero_after_compare, zero, BitVec.add_assoc]

def squareMatches (s : State) : Prop :=
  (readWords s.mem (s.sp + 48#64)).value = (readWords s.mem (s.readReg64 .x20)).value

instance (s : State) : Decidable (squareMatches s) := by
  unfold squareMatches
  infer_instance

structure StatusChosen (s out : State) : Prop where
  pc : out.pc = s.pc + (if squareMatches s then 92#64 else 160#64)
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  destination : out.readReg64 .x19 = s.readReg64 .x19
  source : out.readReg64 .x20 = s.readReg64 .x20
  link : out.readReg64 .lr = s.readReg64 .lr
  live : out.status = s.status

private theorem comparison_code (s : State) :
    runDecoded (compare ++ statusBranch) s = chosen s := by
  have bodyCode : compare ++ statusBranch =
      compareHead ++ (pairInstructions 3 ++ (compareEnd ++ statusBranch)) := by
    decide +kernel
  rw [bodyCode, run_append, run_append]
  rfl

private theorem route_frame (s : State) :
    let r := runDecoded (compareEnd ++ statusBranch) s
    r.mem = s.mem ∧ r.sp = s.sp ∧ r.readReg64 .x19 = s.readReg64 .x19 ∧
      r.readReg64 .x20 = s.readReg64 .x20 ∧ r.readReg64 .lr = s.readReg64 .lr ∧ r.status = s.status := by
  dsimp only
  rw [route]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem route_pc (s : State) :
    (runDecoded (compareEnd ++ statusBranch) s).pc =
      s.pc + (if s.readReg64 .x15 = 0#64 then 8#64 else 76#64) := by
  rw [route]
  rfl

attribute [local irreducible] comparisonStart comparisonBody

private theorem body_facts (s : State) (head : CompareStart s (comparisonStart s))
    (left : ReadPairs s.mem (s.sp + 48#64) 3) (right : ReadPairs s.mem (s.readReg64 .x20) 3) :
    Scanned (comparisonStart s) (comparisonBody s) 3 := by
  unfold comparisonBody
  exact scan 3 (comparisonStart s)
    (by rw [head.memory, head.left]; exact left)
    (by rw [head.memory, head.right]; exact right)

private theorem decides_at (s t : State) (pc : t.pc = s.pc + 84#64)
    (decision : t.readReg64 .x15 = 0#64 ↔ squareMatches s) :
    (runDecoded (compareEnd ++ statusBranch) t).pc =
      s.pc + (if squareMatches s then 92#64 else 160#64) := by
  rw [route_pc, pc]
  by_cases success : squareMatches s
  · rw [if_pos success, if_pos (decision.mpr success), BitVec.add_assoc]
    rfl
  · rw [if_neg success, if_neg (fun zero => success (decision.mp zero)), BitVec.add_assoc]
    rfl

set_option maxRecDepth 12000 in
theorem comparison (s : State) (aligned : s.spAligned = true)
    (left : ReadPairs s.mem (s.sp + 48#64) 3)
    (right : ReadPairs s.mem (s.readReg64 .x20) 3) :
    runDecoded (compare ++ statusBranch) s = chosen s ∧ StatusChosen s (chosen s) := by
  have head := comparison_start s aligned
  have middle := body_facts s head left right
  have value : (comparisonBody s).readReg64 .x15 =
      differences (readWords s.mem (s.sp + 48#64)) (readWords s.mem (s.readReg64 .x20)) := by
    rw [middle.difference, head.memory, head.left, head.right, head.zero, accumulate_three]
  have test : (comparisonBody s).readReg64 .x15 = 0#64 ↔ squareMatches s := by
    rw [value, differences_zero]
    rfl
  have pc : (comparisonBody s).pc = s.pc + 84#64 := by
    rw [middle.pc, head.pc, BitVec.add_assoc]
    rfl
  obtain ⟨mem, stack, destination, source, link, live⟩ := route_frame (comparisonBody s)
  exact ⟨comparison_code s, ⟨decides_at s _ pc test, mem.trans (middle.memory.trans head.memory),
    stack.trans (middle.stack.trans head.stack), destination.trans (middle.destination.trans head.destination),
    source.trans (middle.source.trans head.source), link.trans (middle.link.trans head.link),
    live.trans (middle.live.trans head.live)⟩⟩

end Crypto.BlsFpSqrt.ARM64

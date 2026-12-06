import Proofs.BlsG1AddAffine.ARMDecisions
import Proofs.BlsG1AddAffine.ARMLocalPath
import Proofs.BlsG1AddAffine.ARMStageTrace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted run_append)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame preservesRegisters PublicRegisters
  checkPublicFragment needsFlags replay_public)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem table_reads {m : Arm64.Memory} {p : Word} (h : Reads m p) : TableReads m p := by
  have first : m.canRead (p + 0#64) 8 = true := h 0
  rw [BitVec.add_zero] at first
  exact ⟨first, h 1, h 2, h 3, h 4, h 5⟩

private theorem branch_regs (s : State) (d : Word) :
    let t := execute (.bCond .NE d) s
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  change let t := if Arm64.ConditionHolds .NE s.pstate then s.setPC (s.pc+d) else s.advancePC
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status
  split <;> exact ⟨rfl,rfl,rfl⟩

def zeroChecked (s : State) := runDecoded (scanZero ++ [.bCond .NE 100]) s

theorem zero_path {base : Word} (c : Invocation base) {s : State} (before : AtWrapper base c.cpu s 44) :
    ∃ trace,
      Replay (Image.wrapper.program base) s (scanZero ++ [.bCond .NE 100]) trace (zeroChecked s) ∧
      LinkedExecution base s trace (zeroChecked s) ∧
      AtWrapper base c.cpu (zeroChecked s) (if inputValue (layout c.cpu) s.mem false (2 : Fin 3) == 0 then 96 else 192) ∧
      (zeroChecked s).mem = s.mem := by
  have reads := read_operand c before.context (.first 2)
  change Reads s.mem ((layout c.cpu).first + 96#64) at reads
  have source : Reads s.mem (s.readReg64 .x20 + 96#64) := by rwa [before.pointers.first]
  have scan := BlsG1Double.ARM64.zero_effect s (table_reads source)
  have codeForm : scanZero = BlsG1Double.ARM64.zeroTest := rfl
  rw [← codeForm] at scan
  let state := runDecoded scanZero s
  let branch := execute (.bCond .NE 100) state
  have splitPath : zeroChecked s = branch := by unfold zeroChecked; rw [run_append]; rfl
  have pc := follows_branch state 100
  have zero : state.pstate.z = (inputValue (layout c.cpu) s.mem false (2 : Fin 3) == 0) := by
    rw [scan.zero, before.pointers.first]; rfl
  have branchPC : branch.pc =
      base + BitVec.ofNat 64 (if inputValue (layout c.cpu) s.mem false (2 : Fin 3) == 0 then 96 else 192) := by
    change (execute (.bCond .NE 100) state).pc = _
    rw [pc, zero, scan.pc, before.pc]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  have effect := branch_regs state 100
  have memory : branch.mem = s.mem := effect.1.trans scan.memory
  have stack : branch.sp = s.sp := effect.2.1.trans scan.stack
  have live : branch.status = s.status := effect.2.2.trans scan.status
  have frame := decoded_register_frame keepsPointers (scanZero ++ [.bCond .NE 100]) s (by decide +kernel)
  change RegisterFrame keepsPointers s (zeroChecked s) at frame
  have next := placed_of_scan before frame (splitPath.symm ▸ memory) (splitPath.symm ▸ stack)
    (splitPath.symm ▸ live) (splitPath.symm ▸ branchPC)
  obtain ⟨trace, walked, exactPath⟩ := replay_local local_sites.2.1 before.pc before.code next.live
  exact ⟨trace, walked, exactPath, next, splitPath.symm ▸ memory⟩

def coordinateCode (affineY : Bool) :=
  if affineY then compareField 48 96 ++ [.bCond .NE 20]
  else compareField 0 48 ++ [.bCond .NE 204]

def coordinateChecked (affineY : Bool) (s : State) := runDecoded (coordinateCode affineY) s

def checkedCoordinate (affineY : Bool) : Fin 3 := if affineY then 1 else 0
def projectedSlot (affineY : Bool) : Fin 13 := if affineY then 2 else 1
def testOffset (affineY : Bool) : Nat := if affineY then 348 else 256
def matchOffset (affineY : Bool) : Nat := if affineY then 440 else 348
def mismatchOffset (affineY : Bool) : Nat := if affineY then 456 else 548

theorem comparison_path {base : Word} (c : Invocation base) {s : State} (y : Bool)
    (before : AtWrapper base c.cpu s (testOffset y)) :
    let out := coordinateChecked y s
    let equal := inputValue (layout c.cpu) s.mem false (checkedCoordinate y) ==
      temporaryValue (layout c.cpu) s.mem (projectedSlot y)
    ∃ trace, Replay (Image.wrapper.program base) s (coordinateCode y) trace out ∧
      LinkedExecution base s trace out ∧
      AtWrapper base c.cpu out (if equal then matchOffset y else mismatchOffset y) ∧ out.mem = s.mem := by
  dsimp only
  let offsetA : BitVec 12 := if y then 48 else 0
  let offsetB : BitVec 12 := if y then 96 else 48
  let displacement : Word := if y then 20 else 204
  let state := compared offsetA offsetB s
  let branch := execute (.bCond .NE displacement) state
  let ops := compareField offsetA offsetB ++ [.bCond .NE displacement]
  have splitPath : coordinateChecked y s = branch := by
    cases y <;> unfold coordinateChecked coordinateCode branch state compared offsetA offsetB displacement <;>
      simp only [Bool.false_eq_true, if_false, if_true, run_append] <;> rfl
  have represented : coordinateChecked y s = runDecoded ops s := by cases y <;> rfl
  have sourceAddress : leftAddress s offsetA = (inputSlot (layout c.cpu) false (checkedCoordinate y)).base := by
    rw [leftAddress, before.pointers.first]
    cases y <;> rfl
  have workAddress : rightAddress s offsetB = (workSlot (layout c.cpu) (projectedSlot y)).base := by
    rw [rightAddress, before.pointers.work]
    cases y <;> rfl
  have readsA : Reads s.mem (leftAddress s offsetA) := by
    rw [sourceAddress]; exact read_operand c before.context (.first (checkedCoordinate y))
  have readsB : Reads s.mem (rightAddress s offsetB) := by
    rw [workAddress]; exact read_operand c before.context (.temporary (projectedSlot y))
  have scan := compare_effect s offsetA offsetB readsA readsB
  have equal : state.pstate.z = (inputValue (layout c.cpu) s.mem false (checkedCoordinate y) ==
      temporaryValue (layout c.cpu) s.mem (projectedSlot y)) := by
    rw [scan.zero, sourceAddress, workAddress]
    rfl
  have pc : branch.pc = base + BitVec.ofNat 64
      (if inputValue (layout c.cpu) s.mem false (checkedCoordinate y) ==
        temporaryValue (layout c.cpu) s.mem (projectedSlot y) then matchOffset y else mismatchOffset y) := by
    change (execute (.bCond .NE displacement) state).pc = _
    rw [follows_branch, equal, scan.pc, before.pc]
    cases y <;> split <;> simp only [testOffset, matchOffset, mismatchOffset, displacement, if_false,
      if_true, Bool.false_eq_true, BitVec.add_assoc] <;> rfl
  have effect := branch_regs state displacement
  have memory : branch.mem = s.mem := effect.1.trans scan.mem
  have stack : branch.sp = s.sp := effect.2.1.trans scan.stack
  have live : branch.status = s.status := effect.2.2.trans scan.live
  have keeps : ops.all (preservesRegisters keepsPointers) = true := by cases y <;> decide +kernel
  have frame := decoded_register_frame keepsPointers ops s keeps
  rw [← represented] at frame
  have next := placed_of_scan before frame (splitPath.symm ▸ memory) (splitPath.symm ▸ stack)
    (splitPath.symm ▸ live) (splitPath.symm ▸ pc)
  have checked : checkStraightLine program (testOffset y) ops = true := by
    cases y
    · exact local_sites.2.2.2.1
    · exact local_sites.2.2.2.2.1
  have outLive := next.live
  rw [represented] at outLive
  obtain ⟨trace, fragment, exactPath⟩ := replay_local checked before.pc before.code outLive
  have output : Replay (Image.wrapper.program base) s (coordinateCode y) trace (coordinateChecked y s) := by
    cases y <;> exact fragment
  rw [← represented] at exactPath
  exact ⟨trace, output, exactPath, next, splitPath.symm ▸ memory⟩

end Crypto.BlsG1AddAffine.ARM64

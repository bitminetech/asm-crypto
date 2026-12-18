import Proofs.BlsSimpleSwu.ARMRoot
import Proofs.BlsSimpleSwu.ARMReplay
import Proofs.BlsFp2Sqrt.ARMBranch

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_pure compare_branch_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)

def rootDisplacement (second : Bool) : Address := if second then 196 else 48
def rootBranch (second : Bool) : Instr := .cbz .W64 second .x0 (rootDisplacement second)
def rootOffset (second : Bool) := (rootSite second).offset + 4
def nextRoot (second success : Bool) : Nat := if success then 456 else if second then 648 else 412
def branchEvent (second success : Bool) (base sp : Address) : InstructionObservation :=
  ⟨base + BitVec.ofNat 64 (rootOffset second), base + BitVec.ofNat 64 (nextRoot second success), sp, sp, []⟩

private theorem root_decode (second : Bool) :
    decodeAt (routineImage arm64Instructions) (rootOffset second) = some (rootBranch second) := by
  cases second <;> decide +kernel

variable {base : Address} {origin s : State} {second : Bool}

theorem root_branch (cur : LocalState base origin s (rootOffset second)) (success : Bool)
    (status : s.readReg64 .x0 = if success then 0#64 else 10#64) :
    let out := execute (rootBranch second) s
    LinkedExecution (imageAt base) s [branchEvent second success base (workingStack origin)] out ∧
      LocalState base origin out (nextRoot second success) ∧ out.mem = s.mem := by
  let out := execute (rootBranch second) s
  have state : out = if (!success) = second then s.setPC (s.pc + rootDisplacement second) else s.advancePC := by
    unfold out rootBranch
    rw [compare_branch_state,status]
    cases success <;> cases second <;> rfl
  have live : out.status = .Running := by rw [state]; split <;> exact cur.cursor.live
  have path := wrapper_step (op := rootBranch second) (Operation.pure (compare_branch_pure second .x0 _))
    cur.cursor.pc (by cases second <;> decide) (root_decode second) (cur.context.loaded .wrapper) cur.cursor.live live
  have mem : out.mem = s.mem := by rw [state]; split <;> rfl
  have pc : out.pc = base + BitVec.ofNat 64 (nextRoot second success) := by
    rw [state]
    have h := cur.cursor.pc
    cases second <;> cases success <;>
      simp [nextRoot, State.setPC, State.advancePC, rootDisplacement, h, BitVec.add_assoc] <;> rfl
  have stack : out.sp = workingStack origin := by rw [state]; split <;> exact cur.cursor.stack
  have reg (r : Arm64.Reg) : out.readReg64 r = s.readReg64 r := by rw [state]; split <;> rfl
  have obs : instructionObservation (rootBranch second) s =
      branchEvent second success base (workingStack origin) := by
    change (⟨s.pc,out.pc,s.sp,out.sp,[]⟩ : InstructionObservation) = _
    rw [pc,stack,cur.cursor.pc,cur.cursor.stack]
    rfl
  rw [obs] at path
  have keep (p : Address) := congrArg (fun m : Arm64.Memory => m.cells p) mem
  exact ⟨path,⟨⟨pc,stack,(reg .x19).trans cur.cursor.outputPointer,(reg .x20).trans cur.cursor.inputPointer,
    (reg .x21).trans cur.cursor.table,live⟩,cur.context.advance path (fun p _ => keep p) (fun p _ => keep p),
    fun p hit => (keep p).trans (cur.saved p hit),fun p off => (keep p).trans (cur.frame p off)⟩,mem⟩

#print axioms root_branch

end Crypto.BlsSimpleSwu.ARM64

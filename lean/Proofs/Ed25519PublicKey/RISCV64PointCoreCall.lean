import Proofs.Ed25519PublicKey.RISCV64PointAddition
import Proofs.Ed25519PublicKey.RISCV64PointDoubling
import Proofs.Ed25519PublicKey.RISCV64PointSnapshotReference
import Proofs.Ed25519PublicKey.RISCV64PointSnapshotSail
import Proofs.Ed25519PublicKey.RISCV64PointCoreImages

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wideEnter wideLeave)
open Crypto.Ed25519.PublicKey (add double)

def pointSaved (f : PointOperation) (s : CPU) := execute f.saveCode s
def pointDestination (f : PointOperation) (s : CPU) := execute pointTargetCode (pointSaved f s)
def pointLeft (f : PointOperation) (s : CPU) :=
  execute (snapshotCode 11#5 0 16) (pointDestination f s)

def pointOperands (f : PointOperation) (s : CPU) : CPU :=
  match f with
  | .addition => execute (snapshotCode 12#5 128 16) (pointLeft .addition s)
  | .doubling => pointLeft .doubling s

def pointWorked (f : PointOperation) (s : CPU) := fieldCallsRun f (pointOperands f s) f.callCount
def pointReturned (f : PointOperation) (s : CPU) := execute f.returnCode (pointWorked f s)

def pointReference (f : PointOperation) (s : CPU) :=
  match f with
  | .addition => add (pointAt s (s.reg 11#5)).point (pointAt s (s.reg 12#5)).point
  | .doubling => double (pointAt s (s.reg 11#5)).point

structure PointCoreInput (f : PointOperation) (s : CPU) : Prop where
  aligned : s.pc.toNat % 2 = 0
  left : SnapshotDisjoint (pointDestination f s) 11#5 0
  right : ∀ h : f = .addition, SnapshotDisjoint (pointLeft f s) 12#5 128
  slots : PointSlots f (pointOperands f s)
  coefficient : CoefficientReads f (pointOperands f s)
  startPC : (pointOperands f s).pc = s.pc + BitVec.ofNat 64 (callStart f 0)
  snapshots : pointAt (pointOperands f s) ((pointOperands f s).reg 2#5) = pointAt s (s.reg 11#5)
  rightSnapshot : f = .addition →
    pointAt (pointOperands f s) ((pointOperands f s).reg 2#5 + 128#64) = pointAt s (s.reg 12#5)
  destination : (pointOperands f s).reg 8#5 = s.reg 10#5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointCore_reference (f : PointOperation) (s : CPU) (inv : PointCoreInput f s) :
    (pointAt (pointReturned f s) (s.reg 10#5)).point = pointReference f s := by
  let operands := pointOperands f s
  have calls := pointCallSchedule f s.pc operands inv.aligned inv.startPC
  have memory : (pointReturned f s).mem = (pointWorked f s).mem := by
    cases f
    · exact (Crypto.SHA512Block.RISCV64.wideLeave_effect (pointWorked .addition s) 576).2.2.1
    · exact caller_return_memory 384 (pointWorked .doubling s)
  have same : pointAt (pointReturned f s) (s.reg 10#5) = pointAt (pointWorked f s) (s.reg 10#5) :=
    pointAt_agrees _ _ _ (fun j => congrArg (fun m : Arm64.Memory => m.cells (s.reg 10#5 + BitVec.ofNat 64 j.val)) memory)
  rw [same]
  cases f
  · have truth := (checkedAddition (pointOperands .addition s) s.pc inv.slots calls inv.coefficient).result
    rw [inv.destination, inv.snapshots, inv.rightSnapshot rfl] at truth
    exact truth
  · have truth := (checkedDoubling (pointOperands .doubling s) s.pc inv.slots calls inv.coefficient).result
    rw [inv.destination, inv.snapshots] at truth
    exact truth

end Crypto.Ed25519.PublicKey.RISCV64

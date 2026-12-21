import Proofs.KzgRecoverCellsAndKzgProofs.ARMParseImpact

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Parse

open Crypto.Kzg.BlobToPoly.ARM64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea frameArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Arm64 (State)

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Entrance (bank Registers)
open Arm64 (RegFile)

variable {c : Context} {l : Layout} {v : Input} {u s : State} {k : Nat}

private theorem pre (c : Context) (s : State) :
    let z := child c s
    bank z = bank s ∧ z.readReg64 .x25 = s.readReg64 .x25 ∧ z.readReg64 .x26 = s.readReg64 .x26 := by
  obtain ⟨_,_,_,_,_,_,_,b,i,j⟩ := arguments s
  change bank (prepared s) = _ at b
  have eq : bank (child c s) = bank (prepared s) ∧
      (child c s).readReg64 .x25 = (prepared s).readReg64 .x25 ∧
      (child c s).readReg64 .x26 = (prepared s).readReg64 .x26 := by
    simp (config := {decide := true}) [bank,child,launched,Calls.entered,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]
  exact ⟨eq.1.trans b,eq.2.1.trans i,eq.2.2.trans j⟩

theorem Start.saved (h : Start c l v u s k) (ok : Ready v)
    (lt : k < v.cells.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : State} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    bank z = bank s ∧ z.readReg64 .x25 = s.readReg64 .x25 ∧ z.readReg64 .x26 = s.readReg64 .x26 ∧ z.status = .Running := by
  have reg0 : z.readReg64 .x19 = (child c s).readReg64 .x19 := congrFun done.abi.nonvolatile 1
  have reg1 : z.readReg64 .x20 = (child c s).readReg64 .x20 := congrFun done.abi.nonvolatile 2
  have reg2 : z.readReg64 .x21 = (child c s).readReg64 .x21 := congrFun done.abi.nonvolatile 3
  have reg3 : z.readReg64 .x22 = (child c s).readReg64 .x22 := congrFun done.abi.nonvolatile 4
  have reg4 : z.readReg64 .x23 = (child c s).readReg64 .x23 := congrFun done.abi.nonvolatile 5
  have reg5 : z.readReg64 .x24 = (child c s).readReg64 .x24 := congrFun done.abi.nonvolatile 6
  have reg6 : z.readReg64 .x25 = (child c s).readReg64 .x25 := congrFun done.abi.nonvolatile 7
  have reg7 : z.readReg64 .x26 = (child c s).readReg64 .x26 := congrFun done.abi.nonvolatile 8
  have start := pre c s
  refine ⟨Eq.trans ?_ start.1,reg6.trans start.2.1,reg7.trans start.2.2,done.live⟩
  unfold bank
  rw [Registers.mk.injEq]
  exact ⟨done.abi.stack,reg0,reg1,reg2,reg3,reg4,reg5⟩

#print axioms Start.saved
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Parse

import Proofs.KzgVerifyCellKzgProofBatch.ARMParseImpact
import Proofs.KzgVerifyCellKzgProofBatch.ARMCounterRows

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse

open Crypto.Kzg.BlobToPoly.ARM64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea frameArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Arm64 (State)

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {k m : Nat}

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 (RegFile)

private theorem entered (s : State) (base : BitVec 64) :
    (Calls.entered (call .cells) base s).readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [Calls.entered,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]

private theorem serial {b : BitVec 64} {p : BlobToPoly.ARM64.Invocation b} {z : State} {es}
    (done : SerialResult p z es) (live : p.cpu.status = .Running) :
    Entrance.Arrays.Keep p.cpu z ∧ z.readReg64 .x27 = p.cpu.readReg64 .x27 := by
  exact ⟨⟨done.abi.stack,
    congrFun done.abi.nonvolatile 1,
    congrFun done.abi.nonvolatile 2,
    congrFun done.abi.nonvolatile 3,
    congrFun done.abi.nonvolatile 4,
    congrFun done.abi.nonvolatile 5,
    congrFun done.abi.nonvolatile 6,
    congrFun done.abi.nonvolatile 7,
    congrFun done.abi.nonvolatile 8,done.live.trans live.symm⟩,
    congrFun done.abi.nonvolatile 9⟩

theorem Start.saved (h : Start c l v u s k m) (ok : Ready v)
    (lt : k < v.commitments.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : State} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    Entrance.Arrays.Keep s z ∧ z.readReg64 .x27 = s.readReg64 .x27 := by
  obtain ⟨keep,index⟩ := serial done h.enter.1.live
  obtain ⟨_,_,_,_,_,_,_,count,_⟩ := arguments .cells s h.body.reads
  have pre := preserved .cells s h.body.reads
  exact ⟨pre.trans ((entered_keep _ .cells c.base).trans keep),
    index.trans ((entered (prepared .cells s) c.base).trans count)⟩

#print axioms Start.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Parse

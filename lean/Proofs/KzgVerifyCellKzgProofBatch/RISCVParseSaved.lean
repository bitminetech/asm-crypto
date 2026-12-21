import Proofs.KzgVerifyCellKzgProofBatch.RISCVParseImpact
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCounterRows

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse

open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context Path)
open Entrance.Rows
open CellRow (make)
open Crypto.RISCV64 (CPU)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {k m : Nat}

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

private theorem entered (s : CPU) (base : BitVec 64) :
    (Calls.entered (call .cells) base s).reg 25 = s.reg 25 := by
  simp (config := {decide := true}) [Calls.entered,CPU.put,CPU.reg]

private theorem serial {b : BitVec 64} {p : BlobToPoly.RISCV64.Invocation b} {z : CPU} {es}
    (done : SerialResult p z es) :
    Entrance.Arrays.Keep p.cpu z ∧ z.reg 25 = p.cpu.reg 25 := by
  exact ⟨⟨done.stack,
    done.saved 2,
    done.saved 3,
    done.saved 4,
    done.saved 5,
    done.saved 6,
    done.saved 7,
    done.saved 8,
    done.saved 9⟩,
    done.saved 10⟩

theorem Start.saved (h : Start c l v u s k m) (ok : Ready v)
    (lt : k < v.commitments.size)
    (site : CellVerifierSite (target c.base) (child c s)) {z : CPU} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    Entrance.Arrays.Keep s z ∧ z.reg 25 = s.reg 25 := by
  obtain ⟨keep,index⟩ := serial done
  obtain ⟨_,_,_,_,_,_,count,_⟩ := arguments .cells s
  have pre := preserved .cells s
  exact ⟨pre.trans ((entered_keep _ .cells c.base).trans keep),
    index.trans ((entered (prepared .cells s) c.base).trans count)⟩

#print axioms Start.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Parse

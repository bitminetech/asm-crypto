import Proofs.KzgVerifyCellKzgProofBatch.X86ParseImpact
import Proofs.KzgVerifyCellKzgProofBatch.X86CounterRows

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse

open Crypto.Kzg.BlobToPoly.X86_64 (inputVector CellVerifierSite SerialResult outputs inputs outputArea stackArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge (fields)
open Crypto.BlsMillerLoop (Stack)
open Entrance (stack)
open Entrance.Blocks (Context)
open Entrance.Rows
open CellRow (make)
open X86
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {k m : Nat}

open Crypto.Kzg.BatchImages.CellRoutine.X86_64

theorem Start.saved (h : Start c l v u s k m) (ok : Ready v)
    (lt : k < v.commitments.size)
    (site : ParserGrant (target c.base) (child c s) c.auth) {z : Cpu} {events}
    (done : SerialResult (h.enter.1.invoke (CellRow.make_valid h.space.valid ok lt) site) z events) :
    Entrance.Arrays.Keep s z := by
  have eq (i : Fin 6) : z.regs.get (Crypto.X86_64.savedReg i) =
      (prepared .cells s).regs.get (Crypto.X86_64.savedReg i) :=
    (done.saved i).trans (entered_saved _ .cells c.base i)
  obtain ⟨_,b,p,j,r,l,n,_⟩ := preserved .cells s h.body.live
  have sp : z.regs.get .rsp = (child c s).regs.get .rsp + 8#64 := done.stack
  rw [h.enter.2.1,Stack.child,Entrance.stack,BitVec.sub_add_cancel] at sp
  exact ⟨sp.trans h.bindings.sp.symm,(eq 0).trans b,(eq 1).trans p,(eq 2).trans j,
    (eq 3).trans r,(eq 4).trans l,(eq 5).trans n,done.live.trans h.body.live.symm⟩

#print axioms Start.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse

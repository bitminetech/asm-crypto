import Proofs.KzgVerifyCellKzgProofBatch.X86PointImpact
import Proofs.KzgVerifyCellKzgProofBatch.X86RowSaved

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate
open Entrance.Blocks (Context)
open Entrance.Rows
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86

variable {r : PointRow} {c : Context} {s u : Cpu}

theorem Segment.saved {args body} (walk : Segment r c s args body u) (h : Start r c s) :
    Entrance.Arrays.Keep s u := by
  have eq (i : Fin 6) : u.regs.get (Crypto.X86_64.savedReg i) =
      (prepared (row r) s).regs.get (Crypto.X86_64.savedReg i) :=
    (walk.result.abi.saved i).trans (entered_saved _ _ _ i)
  obtain ⟨_,b,p,j,k,l,m,_⟩ := preserved (row r) s h.body.live
  exact ⟨walk.stack,(eq 0).trans b,(eq 1).trans p,(eq 2).trans j,(eq 3).trans k,
    (eq 4).trans l,(eq 5).trans m,walk.result.abi.live.trans h.body.live.symm⟩

#print axioms Segment.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validate

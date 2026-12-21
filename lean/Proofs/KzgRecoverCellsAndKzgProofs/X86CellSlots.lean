import Proofs.KzgRecoverCellsAndKzgProofs.X86CellSafe
import Proofs.KzgVerifyBlobKzgProofBatch.CallerRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.X86_64 (CellVerifierSite SerialResult)
open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse (ParserGrant)
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : Cpu}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List Crypto.X86_64.Event}


open Entrance.Ascending (Ordered)

open Crypto.Kzg.BatchImages.X86_64
open Crypto.X86_64 (savedReg byteView_read64)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory)
open Crypto.Baseline (Region)

def Slots (u s : Cpu) : Prop :=
  ∀ i : Fin 6, s.mem.readSize .q (u.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
    u.regs.get (savedReg i)

theorem Slots.keep (h : Slots u s) (fit : (stack u).fits) (eq : Kept u s t) : Slots u t := by
  intro i
  have word := Crypto.Kzg.VerifyBlobKzgProofBatch.Caller.savedWord eq (Entrance.split fit).savedValid (8 * (5 - i.val)) (by omega)
  simp only [stack] at word
  rw [byteView_read64,word,← byteView_read64]
  exact h i

theorem initialSlots (h : Ordered c l v u s) : Slots u s := by
  intro i
  rw [h.saved.2 i,Blocks.savedWord]
  simp only [stackMemory]
  rw [← frame_saved_memory .entry]
  exact frame_saved_word .entry u i

theorem Segment.slots {j res} (h : Segment c l v u s xs j res z)
    (e : Entry l v u) (atStart : Ordered c l v u s) : Slots u z :=
  (initialSlots atStart).keep e.space.room (h.kept e atStart)

structure LinkSpace (l : Layout) (v : Input) (u : Cpu) : Prop where
  valid : (⟨u.regs.get .rsp,8⟩ : Region).Valid
  work : (l.scratch v).Disjoint ⟨u.regs.get .rsp,8⟩
  cells : l.output.Disjoint ⟨u.regs.get .rsp,8⟩
  proofs : l.out.Disjoint ⟨u.regs.get .rsp,8⟩

theorem Held.link (h : Held l v u s) (sep : LinkSpace l v u) :
    s.mem.readSize .q (u.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp) := by
  rw [byteView_read64,byteView_read64]
  exact Crypto.BlsPairingCheck.keep_word (fun q hit =>
    h.table.outside q (fun bad => Crypto.Kzg.VerifyBlobKzgProofBatch.Caller.above h.table.room.space.room q ⟨bad,hit⟩)
      (fun bad => sep.work q ⟨bad,hit⟩)) sep.valid

#print axioms Slots.keep
#print axioms initialSlots
#print axioms Segment.slots
#print axioms Held.link
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows

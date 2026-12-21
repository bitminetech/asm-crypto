import Proofs.KzgRecoverCellsAndKzgProofs.ARMCellSafe
import Proofs.KzgVerifyBlobKzgProofBatch.CallerRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.ARM64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : State}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List InstructionObservation}


open Entrance.Ascending (Ordered)

open Crypto.Kzg.BatchImages.ARM64
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem writeWords_word)

def Slots (u s : State) : Prop :=
  ∀ i : Fin 12, s.mem.read64 (u.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    u.readReg64 (savedRegister i.val)

theorem Slots.keep (h : Slots u s) (fit : (stack u).fits) (eq : Kept u s t) : Slots u t := by
  intro i
  have word := Crypto.Kzg.VerifyBlobKzgProofBatch.Caller.savedWord eq (Entrance.split fit).savedValid (8 * i.val) (by omega)
  simp only [stack] at word
  rw [word]
  exact h i

theorem initialSlots (h : Ordered c l v u s) : Slots u s := by
  intro i
  have mem : s.mem = frameMem u 96 := h.saved
  rw [mem]
  unfold frameMem
  exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

theorem Segment.slots {j res} (h : Segment c l v u s xs j res z)
    (e : Entry l v u) (atStart : Ordered c l v u s) : Slots u z :=
  (initialSlots atStart).keep e.space.room (h.kept)

theorem Slots.link (h : Slots u s) :
    s.mem.read64 (u.sp - 96#64 + 8#64) = u.readReg64 .lr := by
  exact h 1

#print axioms Slots.keep
#print axioms initialSlots
#print axioms Segment.slots
#print axioms Slots.link
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows

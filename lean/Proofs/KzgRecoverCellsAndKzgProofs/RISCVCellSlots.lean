import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCellSafe
import Proofs.KzgVerifyBlobKzgProofBatch.CallerRestore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.RISCV64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : CPU}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List (List Crypto.RISCV64.Access)}


open Entrance.Ascending (Ordered)

open Crypto.Kzg.BatchImages.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

def Slots (u s : CPU) : Prop :=
  ∀ i : Fin 13, s.mem.read64 (u.reg 2 - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
    u.reg (frameSlot i.val).register

theorem Slots.keep (h : Slots u s) (fit : (stack u).fits) (eq : Kept u s t) : Slots u t := by
  intro i
  have word := Crypto.Kzg.VerifyBlobKzgProofBatch.Caller.savedWord eq (Entrance.split fit).savedValid (8 * i.val) (by omega)
  simp only [stack] at word
  rw [word]
  exact h i

theorem initialSlots (h : Ordered c l v u s) : Slots u s := by
  intro i
  have mem : s.mem = stackMemory u := h.saved
  rw [mem]
  unfold stackMemory
  exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

theorem Segment.slots {j res} (h : Segment c l v u s xs j res z)
    (e : Entry l v u) (atStart : Ordered c l v u s) : Slots u z :=
  (initialSlots atStart).keep e.space.room (h.kept)

theorem Slots.link (h : Slots u s) :
    s.mem.read64 (u.reg 2 - 112#64) = u.reg 1 := by
  have eq := h 0
  change s.mem.read64 (u.reg 2 - 112#64 + 0#64) = u.reg 1 at eq
  rwa [BitVec.add_zero] at eq

#print axioms Slots.keep
#print axioms initialSlots
#print axioms Segment.slots
#print axioms Slots.link
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows

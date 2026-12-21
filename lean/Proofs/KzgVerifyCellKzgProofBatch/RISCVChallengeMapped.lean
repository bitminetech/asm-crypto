import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeLaunch
import Proofs.KzgVerifyCellKzgProofBatch.TranscriptEntry
import Proofs.KzgCellChallenge.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (RAMWindow)

def Mapped (l : Layout) (v : Input) : Prop :=
  ∀ a, (l.scratch v).Contains a → RAMWindow a 1

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Mapped.bound (h : Mapped l v) (r : l.Valid v) : v.capacity ≤ 2^62 := by
  change (l.scratch v).bytes ≤ 2^62
  by_contra! large
  have valid := r.storage
  have high := caller_region_contains_offset _ valid (2^62) large
  have bound := (h _ high).2
  unfold Region.Valid at valid
  rw [BitVec.toNat_add,BitVec.toNat_ofNat] at bound
  omega

theorem Launch.frame (h : Launch c l v u p ys ps s) :
    Layout.StackOnly (stack u) (Transcript.prepare l v p s.mem) (launch c s).mem := by
  rw [← h.effect.2.1]
  exact fun _ _ => rfl

theorem Launch.prepared (h : Launch c l v u p ys ps s) (mapped : Mapped l v)
    {es : Array CellChallenge.Entry} (content : Transcript.Content v p ys.toArray ps.toArray es) :
    Transcript.Prepared l v p ys.toArray ps.toArray es (launch c s).mem :=
  content.entry h.done.state.table (mapped.bound h.done.state.table.room.space.valid) h.frame

#print axioms Mapped.bound
#print axioms Launch.frame
#print axioms Launch.prepared
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge

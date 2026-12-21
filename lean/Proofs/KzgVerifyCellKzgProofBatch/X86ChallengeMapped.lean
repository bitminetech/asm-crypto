import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeLaunch
import Proofs.KzgVerifyCellKzgProofBatch.TranscriptEntry
import Proofs.KzgCellChallenge.X86Entry

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.BlsMillerLoop (Stack)

def Mapped (l : Layout) (v : Input) : Prop :=
  ∀ a, (l.scratch v).Contains a → canonical a = true

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Mapped.bound (h : Mapped l v) (r : l.Valid v) : v.capacity ≤ 2^62 := by
  change (l.scratch v).bytes ≤ 2^62
  by_contra! large
  have valid := r.storage
  have base : (l.scratch v).Contains (l.scratch v).base := by
    unfold Region.Contains
    omega
  have first := h _ base
  simp only [canonical,Bool.or_eq_true,beq_iff_eq] at first
  unfold Region.Valid at valid
  rcases first with low | high
  · have pos := congrArg BitVec.toNat low
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at pos
    change (l.scratch v).base.toNat / 2^47 = 0 at pos
    have gap : (l.scratch v).Contains 140737488355328#64 := by
      change (l.scratch v).base.toNat ≤ 140737488355328 ∧
        140737488355328 < (l.scratch v).base.toNat + (l.scratch v).bytes
      omega
    exact absurd (h _ gap) (by decide)
  · have pos := congrArg BitVec.toNat high
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at pos
    change (l.scratch v).base.toNat / 2^47 = 131071 at pos
    omega

theorem Launch.frame (h : Launch c l v u p ys ps s) :
    Layout.StackOnly (stack u) (Transcript.prepare l v p (byteView s.mem)) (byteView (launch c s).mem) := by
  rw [← h.effect.2.1]
  have fit := h.done.state.table.room.space.room
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid fit)
      (by change 3688 + 8 ≤ 3944; decide)
  simp only [launch,Calls.entered,h.effect.1.1,h.done.state.bind.sp,byteView_write64]
  exact Layout.StackOnly.of_region valid (Stack.link_in fit)
    (fun q away => Crypto.ARM64.Imported.write64_cells_outside
      (byteView (cpu s).mem) (stack u).child q (CellRoutine.link 5 call c.base) away)

theorem Launch.prepared (h : Launch c l v u p ys ps s) (mapped : Mapped l v)
    {es : Array CellChallenge.Entry} (content : Transcript.Content v p ys.toArray ps.toArray es) :
    Transcript.Prepared l v p ys.toArray ps.toArray es (byteView (launch c s).mem) :=
  content.entry h.done.state.table (mapped.bound h.done.state.table.room.space.valid) h.frame

#print axioms Mapped.bound
#print axioms Launch.frame
#print axioms Launch.prepared
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge

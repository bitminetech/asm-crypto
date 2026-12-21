import Proofs.KzgVerifyCellKzgProofBatch.TranscriptPrepared

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Transcript
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsPairingCheck (keep_word)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Table (Prefix Room)

variable {l : Layout} {v : Input} {p : Prefix} {k : Stack} {m : Arm64.Memory}

theorem read_stack (r : Room l v k) (p : Prefix) (m : Arm64.Memory)
    (i off : Nat) (count : i ≤ 7) (small : off ≤ 112) :
    (writeWords m (record l v).base (words l v p) i).read64 (k.body + BitVec.ofNat 64 off) =
      m.read64 (k.body + BitVec.ofNat 64 off) := by
  have valid : k.localFrame.Valid := by
    have fit := r.space.room
    exact stackRegion_valid _ _ (by unfold Stack.fits Stack.size at fit; omega)
  have fits : off + 8 ≤ k.localFrame.bytes := Nat.le_trans (by omega : off + 8 ≤ 120) r.frame
  apply keep_word _ (regionSlice_valid _ _ _ valid fits)
  intro q hit
  have inside := Stack.local_in r.space.room q (regionSlice_inside _ _ _ valid fits q hit)
  have outside : ¬(record l v).Contains q :=
    fun loc => r.space.scratch q ⟨inside,(usable r).1.inside q loc⟩
  exact writeWords_outside _ _ _ _ _ (Nat.le_trans (Nat.mul_le_mul_left 8 count)
    (caller_outside_delta _ (usable r).1.valid q outside))

theorem pointers (s : Table.State l v k p m) :
    (writeWords m (record l v).base (words l v p) 1).read64 k.body = (Columns.area l v 0).base := by
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero,s.pointers] using
    read_stack s.room p m 1 0 (by decide) (by decide)

theorem places (s : Table.State l v k p m) (i : Nat) (lt : i ≤ 7) :
    (writeWords m (record l v).base (words l v p) i).read64 (k.body + 8) =
      (Columns.area l v 1).base :=
  (read_stack s.room p m i 8 lt (by decide)).trans s.places

theorem work (s : Table.State l v k p m) :
    (install l v p m).read64 (k.body + 72) = (Columns.area l v 9).base :=
  (read_stack s.room p m 7 72 (by decide) (by decide)).trans (s.slots.pointers 9)

#print axioms read_stack
#print axioms pointers
#print axioms places
#print axioms work
end Crypto.Kzg.VerifyCellKzgProofBatch.Transcript

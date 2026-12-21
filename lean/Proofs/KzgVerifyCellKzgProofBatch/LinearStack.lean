import Proofs.KzgVerifyCellKzgProofBatch.LinearTransfer

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open BatchImages.Workspace (slot cellMsm cellData)
open Crypto.BlsPairingCheck (keep_word)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {k : Linear} {l : Layout} {v : Input} {a : Values} {f : Stack} {m t : Arm64.Memory}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem Data.stack (d : Data k l v a m) (ok : Values.Valid v cs es ps a)
    (space : l.Space v f) (h : Layout.StackOnly f m t) : Data k l v a t := by
  have short := (lengths ok k).1
  have r := space.valid.workspace ok.space
  have fit := r.space
  obtain ⟨_,scratch,source⟩ := space.unpublished h
  apply d.keep ok space.valid
  · cases k with
    | proofs | scaled =>
      have loc := r.usable (278528 + 160*v.commitments.size) (144*v.commitments.size)
        (by omega) (by omega)
      exact fun q hit => scratch q (loc.inside q hit)
    | commitments =>
      have loc := r.usable (278528 + 16*v.commitments.size) (144*a.points.size)
        (by omega) (by omega)
      exact fun q hit => scratch q (loc.inside q hit)
    | interpolant =>
      have loc := regionSlice_inside _ 589824 (144*64) space.valid.settings
        (by change _ ≤ 1198368; decide)
      exact fun q hit => source .settings q (loc q hit)
  · have loc := r.usable (weights v.commitments.size k)
      (32*count v.commitments.size a.points.size k)
      (by cases k <;> simp [weights] <;> omega)
      (by cases k <;> simp [weights,count] <;> omega)
    exact fun q hit => scratch q (loc.inside q hit)

theorem Filled.stack (d : Filled k l v a (native k l v a.points.size) m)
    (ok : Values.Valid v cs es ps a) (space : l.Space v f) (h : Layout.StackOnly f m t) :
    Filled k l v a (native k l v a.points.size) t := by
  have r := space.valid.workspace ok.space
  have fit := r.space
  have count := r.usable (cellMsm v.commitments.size) 8
    (by unfold cellMsm cellData; omega) (by unfold cellMsm cellData; omega)
  have size := r.usable (cellMsm v.commitments.size + 8) 8
    (by unfold cellMsm cellData; omega) (by unfold cellMsm cellData; omega)
  have scratch := (space.unpublished h).2.1
  exact ⟨(keep_word (fun q hit => scratch q (count.inside q hit)) count.valid).trans d.count,
    (keep_word (fun q hit => scratch q (size.inside q hit)) size.valid).trans d.size,
    d.data.stack ok space h⟩

theorem countSlot (r : Table.Room l v f) (off : Nat) (small : off ≤ 112) :
    (Region.mk (f.body + BitVec.ofNat 64 off) 8).Valid ∧
    Within (Region.mk (f.body + BitVec.ofNat 64 off) 8) f.full ∧
    (Region.mk (f.body + BitVec.ofNat 64 off) 8).Disjoint (l.scratch v) := by
  have valid : f.localFrame.Valid := by
    rw [← Stack.slice_local]
    exact regionSlice_valid _ _ _ (Stack.valid r.space.room)
      (by change _ ≤ f.size; unfold Stack.size; omega)
  have frame := r.frame
  have fit : off + 8 ≤ f.localFrame.bytes := by change _ ≤ f.own; omega
  have inside : Within (Region.mk (f.body + BitVec.ofNat 64 off) 8) f.full :=
    fun q hit => Stack.local_in r.space.room q (regionSlice_inside _ _ _ valid fit q hit)
  exact ⟨regionSlice_valid _ _ _ valid fit,inside,
    fun q hit => r.space.scratch q ⟨inside q hit.1,hit.2⟩⟩

#print axioms Data.stack
#print axioms Filled.stack
#print axioms countSlot
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear

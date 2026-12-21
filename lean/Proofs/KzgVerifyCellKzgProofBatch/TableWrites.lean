import Proofs.BlsPairingCheck.Write
import Proofs.KzgVerifyCellKzgProofBatch.TablePrefix

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Table
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word outside_store)
open EthLib.Cryptography.Kzg (KZGCommitment)
open VerifyBlobKzgProofBatch.StackSlots (same)

variable {l : Layout} {v : Input} {k : Stack} {m : Arm64.Memory} {p : Prefix}
  {i j col : Nat} {key : KZGCommitment}

def value (l : Layout) (v : Input) (m : Arm64.Memory) (col i : Nat) :=
  m.read64 (cell l v col i).base

theorem Room.inside (h : Room l v k) (c : col < 2) (lt : i < v.commitments.size) :
    Within (cell l v col i) (Columns.area l v col) := by
  have u := Columns.usable h.space.valid h.ready col (by omega)
  apply regionSlice_inside _ _ _ u.valid
  change 8 * i + 8 ≤ Columns.bytes v.commitments.size col
  match col with
  | 0 | 1 => simp only [Columns.bytes]; omega

theorem Room.earlier (h : Room l v k) (c : col < 2) (lt : i < j) (last : j < v.commitments.size) :
    (cell l v col i).Disjoint (cell l v col j) := by
  have u := Columns.usable h.space.valid h.ready col (by omega)
  apply regionSlices_disjoint _ _ _ _ _ u.valid (by omega)
  change 8*j + 8 ≤ Columns.bytes v.commitments.size col
  match col with
  | 0 | 1 => simp only [Columns.bytes]; omega

theorem Room.columns (h : Room l v k) (a : i < v.commitments.size) (b : j < v.commitments.size) :
    (cell l v 0 i).Disjoint (cell l v 1 j) := by
  intro q hit
  exact Columns.separate h.space.valid h.ready (show 0 < 1 by decide) (by decide) q
    ⟨h.inside (by decide) a q hit.1,h.inside (by decide) b q hit.2⟩

theorem read_other {r t : Region} (rv : r.Valid) (tv : t.Valid)
    (rs : r.bytes = 8) (ts : t.bytes = 8) (apart : r.Disjoint t) (m : Arm64.Memory) (a : Address) :
    (m.write64 t.base a).read64 r.base = m.read64 r.base := by
  rcases r with ⟨x,b⟩
  rcases t with ⟨y,d⟩
  change b = 8 at rs
  change d = 8 at ts
  subst b d
  exact keep_word (fun q hit => outside_store m a tv q (fun z => apart q ⟨hit,z⟩)) rv

theorem Room.stack_write (h : Room l v k) (c : col < 2) (lt : i < v.commitments.size)
    (m : Arm64.Memory) (a x : Address) (small : a.toNat ≤ 112) :
    value l v (m.write64 (k.body+a) x) col i = value l v m col i := by
  have sep := (h.location c lt).2.2
  let r : Region := ⟨k.body,120⟩
  have fits : a.toNat + 8 ≤ r.bytes := by change a.toNat + 8 ≤ 120; omega
  have e : regionSlice r a.toNat 8 = ⟨k.body+a,8⟩ := by simp [regionSlice,r]
  have valid := regionSlice_valid r _ _ sep.stack fits
  have inside := regionSlice_inside r _ _ sep.stack fits
  rw [e] at valid inside
  exact read_other (h.location c lt).1 valid rfl rfl
    (fun q hit => sep.apart q ⟨inside q hit.2,hit.1⟩) m x

#print axioms Room.earlier
#print axioms Room.columns
#print axioms Room.stack_write
end Crypto.Kzg.VerifyCellKzgProofBatch.Table

import Proofs.KzgVerifyCellKzgProofBatch.LinearSpace
import Proofs.KzgVerifyBlobKzgProofBatch.LinearHeader

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Unchanged)
open VerifyBlobKzgProofBatch.StackSlots (Preserved same)
open VerifyBlobKzgProofBatch.Weights (headers)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.BlsPairingCheck (keep_word)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

def write (l : Layout) (v : Input) (n : Nat) (m : Arm64.Memory) :=
  writeWords m (pool l v).base (headers (BitVec.ofNat 64 n)) 2

def reserve (l : Layout) (v : Input) (m : Arm64.Memory) :=
  m.write64 (pool l v).base (BitVec.ofNat 64 (39208 + 32*v.commitments.size))

variable {l : Layout} {v : Input} {a : Values} {k : Linear} {ptr : Address}
  {m t : Arm64.Memory} {n : Nat}
  {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem buffer (l : Layout) (v : Input) : (Columns.area l v 10).base = (pool l v).base := by
  rw [Columns.area,Columns.scratch]
  rfl

theorem native_base (k : Linear) (l : Layout) (v : Input) (kept : Nat) :
    (pool l v).base + 8#64 = (native k l v kept).work := by
  let n := BatchImages.Workspace.cellMsm v.commitments.size
  change l.work + BitVec.ofNat 64 (8+n) + 8#64 = l.work + BitVec.ofNat 64 (8+(n+8))
  rw [BitVec.add_assoc,← Nat.add_assoc,BitVec.ofNat_add (8+n) 8]

theorem write_eq (l : Layout) (v : Input) (n : Nat) (m : Arm64.Memory) :
    (m.write64 (pool l v).base (BitVec.ofNat 64 n)).write64
      ((pool l v).base + 8#64) (37160#64 + (BitVec.ofNat 64 n <<< 5)) = write l v n m := by
  simp [write,headers,writeWords]

theorem write_frame (l : Layout) (v : Input) (n : Nat) (m : Arm64.Memory) :
    Preserved (pool l v).base (pool l v).bytes m (write l v n m) := by
  have start : Preserved (pool l v).base (pool l v).bytes m m := fun _ _ => rfl
  have room : 16 ≤ (pool l v).bytes := by change 16 ≤ 39208 + 32*v.commitments.size; omega
  rw [← write_eq]
  have mid := start.write 0#64 (BitVec.ofNat 64 n) (by simp; omega)
  rw [BitVec.add_zero] at mid
  exact mid.write 8#64 _ (by simp; omega)

theorem reserve_frame (l : Layout) (v : Input) (m : Arm64.Memory) :
    Preserved (pool l v).base (pool l v).bytes m (reserve l v m) := by
  have start : Preserved (pool l v).base (pool l v).bytes m m := fun _ _ => rfl
  have room : 8 ≤ (pool l v).bytes := by change 8 ≤ 39208 + 32*v.commitments.size; omega
  simpa only [reserve,BitVec.add_zero] using start.write 0#64
    (BitVec.ofNat 64 (39208 + 32*v.commitments.size)) (by simpa using room)

theorem Data.preserved (d : Data k l v a m) (ok : Values.Valid v cs es ps a)
    (valid : l.Valid v) (h : Preserved (pool l v).base (pool l v).bytes m t) :
    Data k l v a t := by
  have short := (lengths ok k).1
  have outside := h.outside (pool_info valid ok.toReady).valid
  exact d.keep ok valid
    (fun q hit => outside q (fun bad => pool_data k valid ok.toReady short q ⟨hit,bad⟩))
    (fun q hit => outside q (fun bad => pool_table k valid ok.toReady short q ⟨hit,bad⟩))

theorem Data.written (d : Data k l v a m) (ok : Values.Valid v cs es ps a)
    (valid : l.Valid v) : Filled k l v a (native k l v a.points.size)
      (write l v (count v.commitments.size a.points.size k) m) := by
  let n := count v.commitments.size a.points.size k
  have get (i : Nat) (lt : i < 2) :=
    writeWords_word m (pool l v).base (headers (BitVec.ofNat 64 n)) 2 i lt (by decide)
  have first := get 0 (by decide)
  simp only [Nat.mul_zero,BitVec.add_zero] at first
  refine ⟨first,?_,d.preserved ok valid (write_frame _ _ _ _)⟩
  rw [← native_base]
  refine (get 1 (by decide)).trans ?_
  change 37160#64 + (BitVec.ofNat 64 n <<< 5) = BitVec.ofNat 64 (37160 + 32*n)
  rw [BitVec.ofNat_add,BitVec.ofNat_mul]
  bv_omega

theorem Data.reserved (d : Data k l v a m) (ok : Values.Valid v cs es ps a)
    (valid : l.Valid v) (length : (Region.mk ptr 8).Valid)
    (free : (Region.mk ptr 8).Disjoint (l.scratch v))
    (stored : m.read64 ptr = BitVec.ofNat 64 (count v.commitments.size a.points.size k)) :
    Filled k l v a (separate l v ptr) (reserve l v m) := by
  have h := reserve_frame l v m
  refine ⟨(keep_word ?_ length).trans stored,?_,d.preserved ok valid h⟩
  · intro q hit
    have p := pool_info valid ok.toReady
    exact h.outside p.valid q (fun bad => free q ⟨hit,p.inside q bad⟩)
  · change (reserve l v m).read64 (Columns.area l v 10).base = _
    rw [buffer]
    exact same _ _ _

#print axioms buffer
#print axioms native_base
#print axioms write_eq
#print axioms write_frame
#print axioms reserve_frame
#print axioms Data.preserved
#print axioms Data.written
#print axioms Data.reserved
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear

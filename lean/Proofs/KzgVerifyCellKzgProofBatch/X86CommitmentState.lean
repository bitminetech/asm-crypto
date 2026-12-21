import Proofs.KzgVerifyCellKzgProofBatch.X86PointJoin
import Proofs.KzgVerifyCellKzgProofBatch.RowPrefix

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix Points destination)
open EthLib.Cryptography.Kzg (KZGCommitment validateKzgG1Point)
open VerifyBlobKzgProofBatch (Point)
open Crypto.Kzg.G1Fft (HasPoint)
open Validate

variable {c : Context} {l : Layout} {v : Input} {s t u : Cpu} {p : Prefix}
  {key : KZGCommitment} {x : Point}

def keyRow (l : Layout) (v : Input) (p : Prefix) :=
  PointRow.make l v false p.size p.keys.size

structure Here (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix) (s : Cpu) : Prop where
  state : RowState l v t p p.size s
  cursor : Cursor c .commitments p.size v.commitments.size s
  checked : p.Checked v
  points : Points l v p (byteView s.mem)

theorem Here.first (room : Table.Room l v (stack t)) (data : l.Contents v (byteView s.mem))
    (bind : Bindings l v t s 0) (cur : Cursor c .commitments 0 v.commitments.size s) :
    Here c l v t .empty s :=
  ⟨RowState.beginRows room data bind cur,cur,ReadRows.empty _ _,Points.empty _ _ _⟩

theorem Here.test (h : Here c l v t p s) :
    RowState l v t p p.size (tested .commitments s) ∧
    Points l v p (byteView (tested .commitments s).mem) := by
  refine ⟨(h.state.test h.cursor).1,?_⟩
  rw [h.cursor.frame.2.1]
  exact h.points

theorem Here.enter (h : Here c l v t p s) (lt : p.size < v.commitments.size)
    (body : Body c .commitments (tested .commitments s)) :
    (keyRow l v p).Valid ∧ Start (keyRow l v p) c (tested .commitments s) := by
  have room := h.state.table.room
  exact ⟨PointRow.make_valid room.space.valid room.ready false lt p.sizes.1,
    start h.test.1.bind room.space (h.state.test h.cursor).2 body⟩

theorem Here.done (h : Here c l v t p s) (ge : ¬p.size < v.commitments.size) :
    p.size = v.commitments.size ∧
    v.commitments.zipIdx.mapM readCommitment = .ok p.rows.toArray ∧
    (tested .commitments s).rip =
      c.base + BitVec.ofNat 64 (site .commitments).stop := by
  have eq := Nat.le_antisymm h.state.table.stored.valid.count (Nat.le_of_not_lt ge)
  refine ⟨eq,h.checked.complete eq,?_⟩
  simpa only [if_neg ge] using h.cursor.position

#print axioms Here.first
#print axioms Here.test
#print axioms Here.enter
#print axioms Here.done
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Commitments

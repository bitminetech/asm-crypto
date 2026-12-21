import Proofs.KzgVerifyCellKzgProofBatch.CellValues

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ProofRows
open Crypto.BlsMillerLoop (Stack)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals cellToCosetEvals validateKzgG1Point bytesToKzgProof uncompressG1 KzgError)
open VerifyBlobKzgProofBatch (Point)
open VerifyKzgProof (validation)
open Table (Prefix Room Impact)
open Crypto.Kzg.G1Fft (HasPoint same_point)

def row (l : Layout) (v : Input) (i : Nat) := PointRow.make l v true i 0

def Held (l : Layout) (v : Input) (ps : List KZGProof) (m : Arm64.Memory) :=
  ∀ (j : Nat) (lt : j < ps.length), ∃ x : Point,
    uncompressG1 ps[j].bytes = .ok x ∧ HasPoint m (row l v j).output x

structure Checked (l : Layout) (v : Input) (p : Prefix) (ys : List CosetEvals)
    (ps : List KZGProof) (m : Arm64.Memory) : Prop where
  cells : CellRow.Checked l v p ys m
  size : ys.length = v.commitments.size
  parsed : v.cells.mapM cellToCosetEvals = .ok ys.toArray
  proofs : ReadRows readProof v.proofs.zipIdx ps
  held : Held l v ps m

variable {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory}
  {ys : List CosetEvals} {p : Prefix} {ps : List KZGProof} {i j d : Nat}
  {proof : KZGProof} {x : Point}

theorem valid (room : Room l v k) (lt : i < v.commitments.size) : (row l v i).Valid :=
  PointRow.make_valid room.space.valid room.ready true lt (Nat.zero_le i)

theorem Checked.bound (h : Checked l v p ys ps m) (ok : Ready v) :
    ps.length ≤ v.commitments.size := by
  simpa [ok.proofs] using h.proofs.size

theorem Checked.frame (h : Checked l v p ys ps m) (room : Room l v k)
    (same : Layout.StackOnly k m n) : Checked l v p ys ps n := by
  refine ⟨h.cells.frame room same,h.size,h.parsed,h.proofs,?_⟩
  intro j hj
  have old := valid room (lt_of_lt_of_le hj (h.bound room.ready))
  obtain ⟨x,eq,point⟩ := h.held j hj
  exact ⟨x,eq,point.move (same_point old.buffer.valid rfl
    (fun q hit => same q (fun z => room.space.scratch q ⟨z,old.buffer.inside q hit⟩)))⟩

theorem Checked.cellsPreserved (h : Checked l v p ys ps m) (room : Room l v k)
    (lt : ps.length < v.commitments.size) (change : Impact k d (row l v ps.length) m n) :
    CellRow.Checked l v p ys n := by
  have cur := valid room lt
  refine ⟨h.cells.count,h.cells.commitments,?_,h.cells.rows,?_⟩
  · intro j hj
    have inside := lt_of_lt_of_le hj (p.sizes.1.trans h.cells.count.le)
    have old := PointRow.make_valid room.space.valid room.ready false inside (Nat.le_refl j)
    obtain ⟨x,eq,point⟩ := h.cells.points j hj
    refine ⟨x,eq,point.move (same_point old.buffer.valid rfl ?_)⟩
    intro q hit
    exact change.outside room.space.room q (fun z => room.space.scratch q ⟨z,old.buffer.inside q hit⟩)
      (fun z => cur.other (j := j) inside q ⟨z,hit⟩)
  · intro j hj
    have inside := hj.trans_eq h.size
    have old := CellRow.make_valid room.space.valid room.ready inside
    have sep : (row l v ps.length).output.Disjoint (CellRow.make l v j).poly := by
      have fits := old.ready.space
      have last := old.range
      apply old.ready.separate
      · change 278528 + 16 * v.commitments.size + 144 * v.commitments.size +
          144 * ps.length + 144 ≤ 278528 + 304 * v.commitments.size + 2048 * j
        omega
      · unfold CellRow.offset
        omega
    exact (h.cells.stored j hj).keep old (fun q hit =>
      change.outside room.space.room q (fun z => room.space.scratch q ⟨z,old.buffer.inside q hit⟩)
        (fun z => sep q ⟨z,hit⟩))

theorem Checked.push (h : Checked l v p ys ps m) (room : Room l v k)
    (lt : ps.length < v.commitments.size) (change : Impact k d (row l v ps.length) m n)
    (bytes : v.proofs[ps.length]'(lt.trans_eq room.ready.proofs.symm) = proof.bytes)
    (good : validateKzgG1Point proof.bytes = .ok x)
    (point : HasPoint n (row l v ps.length).output x) :
    Checked l v p ys (ps ++ [proof]) n := by
  refine ⟨h.cellsPreserved room lt change,h.size,h.parsed,?_,?_⟩
  · apply h.proofs.push (by simpa [room.ready.proofs] using lt)
    rw [Array.getElem_zipIdx,bytes,readProof,bytesToKzgProof,(validation _).1,good]
    cases proof
    rfl
  · intro j hj
    rw [List.getElem_append]
    split
    · next prev =>
      have old := valid room (prev.trans lt)
      obtain ⟨y,eq,stored⟩ := h.held j prev
      refine ⟨y,eq,stored.move (same_point old.buffer.valid rfl ?_)⟩
      intro q hit
      exact change.outside room.space.room q (fun z => room.space.scratch q ⟨z,old.buffer.inside q hit⟩)
        (fun z => (valid room lt).earlier (j := j) prev q ⟨hit,z⟩)
    · simp only [List.length_append,List.length_singleton] at hj
      have eq : j = ps.length := by omega
      subst j
      refine ⟨x,?_,point⟩
      simpa using (validation _).2 _ good

theorem Checked.finished (h : Checked l v p ys ps m) (ok : Ready v)
    (ge : ¬ps.length < v.commitments.size) :
    ps.length = v.commitments.size ∧ Parsed v p.rows.toArray ys.toArray ps.toArray := by
  have eq := Nat.le_antisymm (h.bound ok) (Nat.le_of_not_lt ge)
  exact ⟨eq,ok,h.cells.commitments,h.parsed,h.proofs.finished (by simp [eq,ok.proofs])⟩

theorem Checked.rejected {e : KzgError} (h : Checked l v p ys ps m) (ok : Ready v)
    (lt : ps.length < v.commitments.size)
    (bad : validateKzgG1Point (v.proofs[ps.length]'(lt.trans_eq ok.proofs.symm)) = .error e) :
    reference v = (14,none) := by
  have bound : ps.length < v.proofs.zipIdx.size := by simpa [ok.proofs] using lt
  have eq : readProof v.proofs.zipIdx[ps.length] = .error (.invalidProof (some ps.length)) := by
    rw [Array.getElem_zipIdx,readProof,bytesToKzgProof,(validation _).1,bad,Nat.zero_add]
    rfl
  obtain ⟨_,err⟩ := ReadRows.refused bound eq
  exact ok.proof_error h.cells.commitments h.parsed err

#print axioms Checked.frame
#print axioms Checked.cellsPreserved
#print axioms Checked.push
#print axioms Checked.finished
#print axioms Checked.rejected
end Crypto.Kzg.VerifyCellKzgProofBatch.ProofRows

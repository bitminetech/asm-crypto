import Proofs.KzgVerifyCellKzgProofBatch.CellImpact

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2700000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.CellRow
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open Crypto.Kzg.Fft (Canonical cells values)
open Crypto.Kzg.BatchInverse (slot scalar_same)
open Table (Prefix Room ParseImpact)

structure Holds (r : CellRow) (m : Arm64.Memory) (y : CosetEvals) : Prop where
  canonical : Canonical r.poly m 64
  result : y = (values r.poly m 64).toArray

def Stored (l : Layout) (v : Input) (ys : List CosetEvals) (m : Arm64.Memory) : Prop :=
  ∀ (j : Nat) (lt : j < ys.length), Holds (make l v j) m ys[j]

variable {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory} {r : CellRow}
  {i d : Nat} {y : CosetEvals} {ys : List CosetEvals} {p : Prefix}

theorem Holds.keep (h : Holds r m y) (valid : r.Valid) (eq : Unchanged m n r.poly) :
    Holds r n y := by
  have same (i : Nat) (hi : i < 64) : cells r.poly n i = cells r.poly m i := by
    have fits : 32 * i + 32 ≤ r.poly.bytes := by change _ ≤ 2048; omega
    exact scalar_same (a := slot r.poly i) (regionSlice_valid _ _ _ valid.buffer.valid fits) rfl
      (fun q hit => eq q (regionSlice_inside _ _ _ valid.buffer.valid fits q hit))
  constructor
  · intro i hi
    rw [same i hi]
    exact h.canonical i hi
  · refine h.result.trans (congrArg (fun a : Vector EthLib.Cryptography.Bls.Fr 64 => a.toArray) ?_)
    apply Vector.ext
    intro i hi
    rw [values,values,Vector.getElem_ofFn,Vector.getElem_ofFn,same i hi]

theorem Stored.stack (h : Stored l v ys m) (room : Room l v k) (bound : ys.length ≤ v.commitments.size)
    (eq : Layout.StackOnly k m n) : Stored l v ys n := by
  intro j lt
  have valid := make_valid room.space.valid room.ready (lt_of_lt_of_le lt bound)
  exact (h j lt).keep valid (fun q hit => eq q (fun z => room.space.scratch q ⟨z,valid.buffer.inside q hit⟩))

theorem Stored.push (h : Stored l v ys m) (room : Room l v k) (lt : ys.length < v.commitments.size)
    (change : ParseImpact k d (make l v ys.length) m n) (out : Holds (make l v ys.length) n y) :
    Stored l v (ys ++ [y]) n := by
  have valid := make_valid room.space.valid room.ready lt
  intro j hj
  rw [List.getElem_append]
  split
  · next prev =>
    have old := make_valid room.space.valid room.ready (prev.trans lt)
    apply (h j prev).keep old
    intro q hit
    exact change.outside room.space.room q (fun z => room.space.scratch q ⟨z,old.buffer.inside q hit⟩)
      (fun z => valid.earlier (j := j) prev q ⟨hit,z⟩)
  · simp only [List.length_append,List.length_singleton] at hj
    have eq : j = ys.length := by omega
    subst j
    simpa using out

structure Checked (l : Layout) (v : Input) (p : Prefix) (ys : List CosetEvals) (m : Arm64.Memory) : Prop where
  count : p.size = v.commitments.size
  commitments : v.commitments.zipIdx.mapM readCommitment = .ok p.rows.toArray
  points : Table.Points l v p m
  rows : ReadRows cellToCosetEvals v.cells ys
  stored : Stored l v ys m

theorem Checked.frame (h : Checked l v p ys m) (room : Room l v k)
    (same : Layout.StackOnly k m n) : Checked l v p ys n :=
  ⟨h.count,h.commitments,h.points.stack room h.count.le same,h.rows,
    h.stored.stack room (h.rows.size.trans_eq room.ready.cells) same⟩

theorem Checked.finished (h : Checked l v p ys m) (ok : Ready v)
    (ge : ¬ys.length < v.commitments.size) :
    ys.length = v.commitments.size ∧ v.cells.mapM cellToCosetEvals = .ok ys.toArray := by
  have eq := Nat.le_antisymm (h.rows.size.trans_eq ok.cells) (Nat.le_of_not_lt ge)
  exact ⟨eq,h.rows.finished (eq.trans ok.cells.symm)⟩

theorem Checked.success (h : Checked l v p ys m) (st : Table.State l v k p m)
    (lt : ys.length < v.commitments.size)
    (change : ParseImpact k d (make l v ys.length) m n) (out : Holds (make l v ys.length) n y)
    (ok : cellToCosetEvals (v.cells[ys.length]'(lt.trans_eq st.room.ready.cells.symm)) = .ok y) :
    Checked l v p (ys ++ [y]) n :=
  ⟨h.count,h.commitments,change.points st (make_valid st.room.space.valid st.room.ready lt) h.points,
    h.rows.push (lt.trans_eq st.room.ready.cells.symm) ok,h.stored.push st.room lt change out⟩

theorem Checked.failure {e : EthLib.Cryptography.Kzg.KzgError}
    (h : Checked l v p ys m) (ok : Ready v) (lt : ys.length < v.commitments.size)
    (bad : cellToCosetEvals (v.cells[ys.length]'(lt.trans_eq ok.cells.symm)) = .error e) :
    reference v = (10,none) := by
  obtain ⟨_,err⟩ := ReadRows.refused (lt.trans_eq ok.cells.symm) bad
  exact ok.cell_error h.commitments err

#print axioms Holds.keep
#print axioms Stored.push
#print axioms Checked.frame
#print axioms Checked.finished
#print axioms Checked.success
#print axioms Checked.failure
end Crypto.Kzg.VerifyCellKzgProofBatch.CellRow

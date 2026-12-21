import Proofs.KzgVerifyCellKzgProofBatch.RowPrefix
import Proofs.KzgVerifyCellKzgProofBatch.ParseResult

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3100000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Table
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion)
open Crypto.Kzg.G1Fft (same_point)
open CellRow (make)

structure ParseImpact (k : Stack) (d : Nat) (r : CellRow) (m n : Arm64.Memory) : Prop where
  small : d ≤ k.depth
  writes : ∀ q, ¬(stackRegion k.child d).Contains q → ¬k.returnSlot.Contains q →
    ¬r.poly.Contains q → n.cells q = m.cells q

variable {l : Layout} {v : Input} {k : Stack} {m n : Arm64.Memory} {p : Prefix}
  {i j col d : Nat}

namespace ParseImpact

theorem outside (h : ParseImpact k d (make l v i) m n) (fits : k.fits) (q : Address)
    (stack : ¬k.full.Contains q) (out : ¬(make l v i).poly.Contains q) : n.cells q = m.cells q :=
  h.writes q (fun hit => stack (Stack.child_in fits h.small q hit))
    (fun hit => stack (Stack.link_in fits q hit)) out

theorem localFrame (h : ParseImpact k d (make l v i) m n) (space : l.Space v k)
    (ok : (make l v i).Valid) : Unchanged m n k.localFrame := by
  intro q hit
  exact h.writes q (fun z => Stack.child_local space.room h.small q ⟨z,hit⟩)
    (fun z => Stack.link_local space.room q ⟨z,hit⟩)
    (fun z => space.scratch q ⟨Stack.local_in space.room q hit,ok.buffer.inside q z⟩)

theorem data (h : ParseImpact k d (make l v i) m n) (space : l.Space v k)
    (ok : (make l v i).Valid) (data : l.Contents v m) : l.Contents v n := by
  apply data.keep space.valid
  · intro src q hit
    exact h.outside space.room q (fun z => space.inputs src q ⟨z,hit⟩)
      (fun z => (space.valid.stable src).1 q ⟨hit,ok.buffer.inside q z⟩)
  · intro q hit
    have eq : regionSlice (l.scratch v) 0 8 = l.header := by simp [Layout.header,Layout.scratch,regionSlice]
    exact h.outside space.room q (fun z => space.scratch q ⟨z,space.valid.header_in q hit⟩)
      (fun z => ok.buffer.header q ⟨eq.symm ▸ hit,z⟩)

theorem column (h : ParseImpact k d (make l v i) m n) (room : Room l v k)
    (ok : (make l v i).Valid) (c : col < 4) : Unchanged m n (Columns.area l v col) := by
  have u := Columns.usable room.space.valid room.ready col (by omega)
  have sep : (Columns.area l v col).Disjoint (make l v i).poly := by
    have fits := ok.ready.space
    have lt := ok.range
    apply ok.ready.separate
    · change Columns.offset v.commitments.size col + Columns.bytes v.commitments.size col ≤
        278528 + 304 * v.commitments.size + 2048 * i
      match col with
      | 0 | 1 | 2 | 3 => simp only [Columns.offset,Columns.bytes]; omega
    · unfold CellRow.offset
      omega
  exact fun q hit => h.outside room.space.room q (fun z => room.space.scratch q ⟨z,u.inside q hit⟩)
    (fun z => sep q ⟨hit,z⟩)

theorem state (h : ParseImpact k d (make l v i) m n) (st : State l v k p m)
    (ok : (make l v i).Valid) : State l v k p n :=
  ⟨st.room,h.data st.room.space ok st.data,
    st.stored.keep st.room (h.column st.room ok (by decide)) (h.column st.room ok (by decide)),
    st.slots.keep st.room (h.localFrame st.room.space ok)⟩

theorem points (h : ParseImpact k d (make l v i) m n) (st : State l v k p m)
    (ok : (make l v i).Valid) (held : Points l v p m) : Points l v p n := by
  intro j hj
  obtain ⟨x,eq,point⟩ := held j hj
  have lt := lt_of_lt_of_le hj (p.sizes.1.trans st.stored.valid.count)
  have valid := PointRow.make_valid st.room.space.valid st.room.ready false lt (Nat.le_refl j)
  have sep : (destination l v j).Disjoint (make l v i).poly := by
    have fits := ok.ready.space
    have last := ok.range
    apply ok.ready.separate
    · change 278528 + 16 * v.commitments.size + 0 + 144 * j + 144 ≤ 278528 + 304 * v.commitments.size + 2048 * i
      omega
    · unfold CellRow.offset
      omega
  refine ⟨x,eq,point.move (same_point valid.buffer.valid rfl ?_)⟩
  intro q hit
  exact h.outside st.room.space.room q
    (fun z => st.room.space.scratch q ⟨z,valid.buffer.inside q hit⟩) (fun z => sep q ⟨hit,z⟩)

#print axioms state
#print axioms points
#print axioms column
end ParseImpact
end Crypto.Kzg.VerifyCellKzgProofBatch.Table

import Proofs.KzgRecoverCellsAndKzgProofs.CellFrame

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Arena
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside)
open Crypto.Kzg.BatchImages.Workspace (slot)
open EthLib.Cryptography.Kzg (CosetEvals)
open CellRow (make Checked)
open Table (Room)

structure Impact (l : Layout) (v : Input) (k : Stack) (a : Area) (m n : Arm64.Memory) : Prop where
  writes : ∀ q, (∀ d, d ≤ k.depth → ¬(stackRegion k.child d).Contains q) →
    ¬k.returnSlot.Contains q → ¬(area l v a).Contains q → n.cells q = m.cells q

variable {l : Layout} {v : Input} {k : Stack} {a b : Area}
  {m n t : Arm64.Memory} {ys : List CosetEvals}

theorem Impact.frame (h : Impact l v k a m n) (room : Room l v k) (q)
    (off : ¬k.full.Contains q) (away : ¬(area l v a).Contains q) : n.cells q = m.cells q :=
  h.writes q (fun _ lim hit => off (Stack.child_in room.space.room lim q hit))
    (fun hit => off (Stack.link_in room.space.room q hit)) away

theorem Impact.locals (h : Impact l v k a m n) (room : Room l v k) :
    Unchanged m n k.localFrame := by
  intro q hit
  have u := usable room.space.valid room.ready a
  exact h.writes q (fun _ lim z => Stack.child_local room.space.room lim q ⟨z,hit⟩)
    (fun z => Stack.link_local room.space.room q ⟨z,hit⟩)
    (fun z => room.space.scratch q ⟨Stack.local_in room.space.room q hit,u.inside q z⟩)

theorem Impact.other (h : Impact l v k a m n) (room : Room l v k) (ne : a ≠ b) :
    Unchanged m n (area l v b) := by
  intro q hit
  exact h.frame room q (fun z => room.space.scratch q
    ⟨z,(usable room.space.valid room.ready b).inside q hit⟩)
    (fun z => separate room.space.valid room.ready ne q ⟨z,hit⟩)

theorem Impact.update (h : Impact l v k a m n) (state : Table.State l v k t m) :
    Table.State l v k t n := by
  have room := state.room
  have e := room.space
  have u := usable e.valid room.ready a
  refine ⟨room,state.data.keep e.valid ?_ ?_,?_⟩
  · exact fun i q hit => h.frame room q (fun z => e.inputs i q ⟨z,hit⟩)
      (fun z => (e.valid.fixed i).1 q ⟨hit,u.inside q z⟩)
  · have eq : regionSlice (l.scratch v) 0 8 = l.header := by
      simp [Layout.header,Layout.scratch,regionSlice]
    exact fun q hit => h.frame room q (fun z => e.scratch q ⟨z,e.valid.header_in q hit⟩)
      (fun z => u.header q ⟨eq.symm ▸ hit,z⟩)
  · exact fun q off far => (h.frame room q off (fun z => far (u.inside q z))).trans
      (state.outside q off far)

theorem rowInside (room : Room l v k) {i : Nat} (lt : i < v.cells.size) :
    Within (make l v i).poly (area l v .evaluations) := by
  have lim := room.ready.hi
  have len := room.ready.lengths
  have size : 2048 * i + 2048 ≤ (area l v .evaluations).bytes := by
    change _ ≤ 262144
    omega
  have sub := regionSlice_inside _ _ _ (usable room.space.valid room.ready .evaluations).valid size
  have eq : regionSlice (area l v .evaluations) (2048 * i) 2048 = (make l v i).poly := by
    simp [area,offset,slot,regionSlice,make,CellRow.poly,CellRow.offset,BitVec.ofNat_add,BitVec.add_assoc]
  rw [← eq]
  exact sub

theorem Impact.rows (h : Impact l v k a m n) (r : Room l v k)
    (diff : a ≠ .evaluations) (data : Checked l v ys m) : Checked l v ys n := by
  refine ⟨data.rows,?_⟩
  intro i lt
  have bound := lt_of_lt_of_le lt data.rows.size
  exact (data.stored i lt).keep (CellRow.make_valid r.space.valid r.ready bound)
    ((h.other r diff).sub (rowInside r bound))

#print axioms Impact.frame
#print axioms Impact.locals
#print axioms Impact.other
#print axioms Impact.update
#print axioms rowInside
#print axioms Impact.rows
end Crypto.Kzg.RecoverCellsAndKzgProofs.Arena

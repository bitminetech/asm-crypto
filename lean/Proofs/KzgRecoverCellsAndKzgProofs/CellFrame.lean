import Proofs.KzgRecoverCellsAndKzgProofs.CellValues

set_option autoImplicit false
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Table

open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Kzg (CosetEvals)
open CellRow (make Checked Holds)

def Outside (l : Layout) (v : Input) (k : Stack) (m n : Arm64.Memory) :=
  ∀ q, ¬k.full.Contains q → ¬(l.scratch v).Contains q → n.cells q = m.cells q

structure State (l : Layout) (v : Input) (k : Stack) (m n : Arm64.Memory) : Prop where
  room : Room l v k
  data : l.Contents v n
  outside : Outside l v k m n

variable {l : Layout} {v : Input} {k : Stack} {m n t : Arm64.Memory} {i d : Nat}

theorem State.start (room : Room l v k) (data : l.Contents v n)
    (same : Layout.StackOnly k m n) : State l v k m n :=
  ⟨room,data,fun q off _ => same q off⟩

theorem State.stack (h : State l v k m n) (same : Layout.StackOnly k n t) : State l v k m t :=
  ⟨h.room,h.room.space.transport h.data same,
    fun q a b => (same q a).trans (h.outside q a b)⟩

theorem State.parse (h : State l v k m n) (lt : i < v.cells.size)
    (change : ParseImpact k d (make l v i) n t) : State l v k m t := by
  have valid := CellRow.make_valid h.room.space.valid h.room.ready lt
  refine ⟨h.room,change.data h.room.space valid h.data,?_⟩
  intro q a b
  exact (change.outside h.room.space.room q a
    (fun z => b (valid.buffer.inside q z))).trans (h.outside q a b)

theorem Outside.unpublished (h : Outside l v k m n) (e : l.Space v k) :
    Unchanged m n l.output ∧ Unchanged m n l.out ∧ ∀ i, Unchanged m n (l.source i) := by
  refine ⟨fun q hit => h q (fun j => e.cells q ⟨j,hit⟩)
    (fun j => e.valid.workResult q ⟨j,hit⟩),fun q hit => h q (fun j => e.proofs q ⟨j,hit⟩)
    (fun j => e.valid.workProof q ⟨j,hit⟩),?_⟩
  exact fun i q hit => h q (fun j => e.inputs i q ⟨j,hit⟩)
    (fun j => (e.valid.fixed i).1 q ⟨hit,j⟩)

#print axioms State.start
#print axioms State.stack
#print axioms State.parse
#print axioms Outside.unpublished
end Crypto.Kzg.RecoverCellsAndKzgProofs.Table

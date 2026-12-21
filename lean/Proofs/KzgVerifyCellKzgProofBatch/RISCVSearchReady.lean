import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchAccess

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

structure Access (keys : Array KZGCommitment) (s : CPU) : Prop where
  table : R s.mem (s.reg 2)
  places : R s.mem ((s.reg 2) + 8#64)
  count : W s.mem ((s.reg 2) + 88#64)
  index : W s.mem (Block.addr s)
  destination : W s.mem (Block.destination s)
  current : Read s (second s) 6
  pointers : ∀ i < keys.size, R s.mem (entry s i)
  stored : ∀ i < keys.size, Read s (pointer s i) 6
  next : W s.mem (entry s keys.size)

structure Ready (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : CPU) : Prop where
  atTest : Cursor c keys key j s
  data : Contents keys key s
  access : Access keys s

variable {c : Context} {s : CPU} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Ready.visit (h : Ready c keys key j s) (lt : j < keys.size) : Visit c keys key j s :=
  ⟨⟨h.atTest,lt,by
      rw [Block.rights,Block.Rights,h.atTest.slot,h.atTest.effect.2.1.1,h.atTest.effect.2.2.1]
      exact ⟨h.access.table,h.access.pointers j lt⟩⟩,
    (h.data.keysAt j lt).bytes,h.data.current.bytes,h.access.stored j lt,h.access.current⟩

theorem Ready.miss (h : Ready c keys key j s) (lt : j < Lookup.position keys key) :
    Miss c keys key j s :=
  ⟨h.visit (lt_of_lt_of_le lt (Lookup.bound _ _)),lt.ne,by
    have v := (h.visit (lt_of_lt_of_le lt (Lookup.bound _ _))).effect
    rw [Block.rights,Block.Rights,Block.addr,v.2.1.1,v.2.2.1]
    exact ⟨((Block.rights _ _ _).mp h.atTest.grants).1,h.access.index⟩⟩

theorem Ready.advance (h : Ready c keys key j s) (lt : j < Lookup.position keys key) :
    Ready c keys key (j+1) (advanced s) := by
  have miss := h.miss lt
  have a := h.access
  obtain ⟨_,k,m,q,_⟩ := miss.effect
  have granted : Block.Grants c .test (advanced s) := by
    have prior := (Block.rights _ _ _).mp h.atTest.grants
    rw [Block.rights,Block.Rights,Block.addr,k.1,m]
    exact ⟨R.after prior.1 _ _,R.after prior.2 _ _⟩
  refine ⟨miss.next granted,h.data.advance miss,?_⟩
  constructor
  · rw [m,k.1]
    exact a.table.after _ _
  · rw [m,k.1]
    exact a.places.after _ _
  · rw [m,k.1,SearchSlots.step,W.after]
    exact a.count
  · rw [m,Block.addr,k.1,SearchSlots.step,W.after]
    exact a.index
  · rw [m,(miss.addresses j).2,SearchSlots.step,W.after]
    exact a.destination
  · rw [Read,m,q]
    exact fun i hi => R.after (a.current i hi) _ _
  · intro i hi
    rw [m,(miss.addresses i).1]
    exact R.after (a.pointers i hi) _ _
  · intro i hi
    rw [Read,m,miss.pointer_eq i (h.data.outside _ hi.le)]
    exact fun n hn => R.after (a.stored i hi n hn) _ _
  · rw [m,(miss.addresses _).1,SearchSlots.step,W.after]
    exact a.next

theorem Ready.resolve (h : Ready c keys key (Lookup.position keys key) s) :
    Resolve c keys key s := by
  have pick : Select c keys key s := by
    dsimp only [Select]
    split
    · rename_i eq
      refine ⟨⟨h.atTest,eq,?_⟩,h.data.outside _ eq.le⟩
      rw [Block.rights,Block.Rights,h.atTest.slot,h.atTest.effect.2.1.1,h.atTest.effect.2.2.1,eq]
      exact ⟨h.access.table,h.access.next,h.access.count⟩
    · rename_i ne
      exact h.visit (Nat.lt_of_le_of_ne (Lookup.bound _ _) ne)
  refine ⟨pick,?_⟩
  obtain ⟨_,k,m,_,_,dst⟩ := pick.effect
  have idx := ((Block.rights _ _ _).mp h.atTest.grants).1
  rw [Block.rights,Block.Rights,dst,Block.addr,k.1,m,selectedMemory]
  split
  · exact ⟨R.after (R.after idx _ _) _ _,R.after (R.after h.access.places _ _) _ _,
      by simp only [insertion,W.after]; exact h.access.destination⟩
  · exact ⟨idx,h.access.places,h.access.destination⟩

theorem Ready.reach (h : Ready c keys key 0 s) (le : j ≤ Lookup.position keys key) :
    Ready c keys key j (seek s j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact (ih (by omega)).advance le

theorem Ready.walk (h : Ready c keys key 0 s) : Walk c keys key s :=
  ⟨fun _ lt => (h.reach lt.le).miss lt,(h.reach (Nat.le_refl _)).resolve⟩

#print axioms Ready.advance
#print axioms Ready.resolve
#print axioms Ready.walk
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

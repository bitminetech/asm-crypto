import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchContents

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

structure Access (keys : Array KZGCommitment) (s : State) : Prop where
  table : s.mem.canRead s.sp 8 = true
  places : s.mem.canRead (s.sp + 8#64) 8 = true
  count : s.mem.canWrite (s.sp + 88#64) 8 = true
  index : s.mem.canWrite (Block.addr s) 8 = true
  destination : s.mem.canWrite (Block.destination s) 8 = true
  current : HasKey s.mem (second s)
  pointers : ∀ i < keys.size, s.mem.canRead (entry s i) 8 = true
  stored : ∀ i < keys.size, HasKey s.mem (pointer s i)
  next : s.mem.canWrite (entry s keys.size) 8 = true

structure Ready (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : State) : Prop where
  atTest : Cursor c keys key j s
  data : Contents keys key s
  access : Access keys s

variable {c : Context} {s : State} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Ready.visit (h : Ready c keys key j s) (lt : j < keys.size) : Visit c keys key j s :=
  ⟨⟨h.atTest,lt,h.access.table,h.access.pointers j lt⟩,
    (h.data.keysAt j lt).bytes,h.data.current.bytes,h.access.stored j lt,h.access.current⟩

theorem Ready.miss (h : Ready c keys key j s) (lt : j < Lookup.position keys key) :
    Miss c keys key j s :=
  ⟨h.visit (lt_of_lt_of_le lt (Lookup.bound _ _)),lt.ne,h.access.index⟩

theorem Ready.advance (h : Ready c keys key j s) (lt : j < Lookup.position keys key) :
    Ready c keys key (j+1) (advanced s) := by
  have miss := h.miss lt
  have a := h.access
  obtain ⟨_,k,m,q,_⟩ := miss.effect
  refine ⟨miss.next,h.data.advance miss,?_⟩
  constructor
  · rw [m,k.1]
    exact canRead_write64 _ _ _ _ _ a.table
  · rw [m,k.1]
    exact canRead_write64 _ _ _ _ _ a.places
  · rw [m,k.1,SearchSlots.step,canWrite_write64]
    exact a.count
  · rw [m,Block.addr,k.1,SearchSlots.step,canWrite_write64]
    exact a.index
  · rw [m,(miss.addresses j).2,SearchSlots.step,canWrite_write64]
    exact a.destination
  · rw [m,q]
    exact fun i hi => canRead_write64 _ _ _ _ _ (a.current i hi)
  · intro i hi
    rw [m,(miss.addresses i).1]
    exact canRead_write64 _ _ _ _ _ (a.pointers i hi)
  · intro i hi
    rw [m,miss.pointer_eq i (h.data.outside _ hi.le)]
    exact fun n hn => canRead_write64 _ _ _ _ _ (a.stored i hi n hn)
  · rw [m,(miss.addresses _).1,SearchSlots.step,canWrite_write64]
    exact a.next

theorem Ready.resolve (h : Ready c keys key (Lookup.position keys key) s) :
    Resolve c keys key s := by
  refine ⟨?_,h.atTest.aligned,h.atTest.rights.1,h.access.places,h.access.destination⟩
  dsimp only [Select]
  split
  · rename_i eq
    refine ⟨⟨h.atTest,eq,h.access.table,?_,h.access.count⟩,h.data.outside _ eq.le⟩
    rw [eq]
    exact h.access.next
  · rename_i ne
    exact h.visit (Nat.lt_of_le_of_ne (Lookup.bound _ _) ne)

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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

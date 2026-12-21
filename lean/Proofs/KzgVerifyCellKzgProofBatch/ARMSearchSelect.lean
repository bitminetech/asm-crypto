import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchPublish

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Block (destination index)
open SearchSlots (Separate)

def selected (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) :=
  if Lookup.position keys key = keys.size then inserted s else visited s

def selectedMemory (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) :=
  if Lookup.position keys key = keys.size then insertion s (Lookup.position keys key) else s.mem

def selectionLength (keys : Array KZGCommitment) (key : KZGCommitment) :=
  if Lookup.position keys key = keys.size then 8 else 29

def Select (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) :=
  let j := Lookup.position keys key
  if j = keys.size then Insert c keys key j s ∧ Separate (s.sp) (entry s j)
  else Visit c keys key j s

variable {c : Context} {s t : State} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Select.effect (h : Select c keys key s) :
    let u := selected keys key s
    u.pc = c.base + BitVec.ofNat 64 (Block.offset .publish) ∧ Arrays.Keep s u ∧
    u.mem = selectedMemory keys key s ∧ second u = second s ∧
    index u = BitVec.ofNat 64 (Lookup.position keys key) ∧ destination u = destination s := by
  unfold Select at h
  dsimp only [selected,selectedMemory] at *
  split
  · rename_i eq
    rw [if_pos eq] at h
    obtain ⟨pc,k,m,r⟩ := h.1.effect
    exact ⟨pc,k,m,r.1,h.1.indices h.2⟩
  · rename_i ne
    rw [if_neg ne] at h
    obtain ⟨pc,k,m,r,_⟩ := h.effect
    rw [if_pos rfl] at pc
    exact ⟨pc,k,m,r,h.indices⟩

theorem Select.paired (h : Select c keys key s) (g : Select c keys key t)
    (stack : s.sp = t.sp) (same : entry s (Lookup.position keys key) = entry t (Lookup.position keys key))
    (lhs : ∀ j, j = Lookup.position keys key → j < keys.size → pointer s j = pointer t j)
    (rhs : second s = second t) :
    ∃ log, Path c s log (selected keys key s) ∧ Path c t log (selected keys key t) ∧
      log.length = selectionLength keys key := by
  dsimp only [Select,selected,selectionLength] at *
  split
  · rename_i eq
    rw [if_pos eq] at h g
    exact h.1.paired g.1 stack same
  · rename_i ne
    rw [if_neg ne] at h g
    exact h.paired g stack same (lhs _ rfl h.lt) rhs

theorem Select.installed (h : Select c keys key s) :
    Installed c (selected keys key s) ∧ (selected keys key s).status = .Running := by
  dsimp only [Select,selected] at *
  split
  · rename_i eq
    rw [if_pos eq] at h
    have ready : Installed c (inserted s) := Blocks.keep h.1.start.path h.1.start.image
    exact ⟨ready,h.1.effect.2.1.2.2.2.2.2.2.2.2.2.trans h.1.live⟩
  · rename_i ne
    rw [if_neg ne] at h
    have ready := Blocks.sameImage h.image h.effect.2.2.1
    exact ⟨ready,h.effect.2.1.2.2.2.2.2.2.2.2.2.trans h.live⟩

#print axioms Select.effect
#print axioms Select.paired
#print axioms Select.installed
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

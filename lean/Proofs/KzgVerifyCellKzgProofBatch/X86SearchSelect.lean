import Proofs.KzgVerifyCellKzgProofBatch.X86SearchPublish

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Block (destination index)
open SearchSlots (Separate)

def selected (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) :=
  if Lookup.position keys key = keys.size then inserted s else visited s

def selectedMemory (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) :=
  if Lookup.position keys key = keys.size then insertion s (Lookup.position keys key) else (byteView s.mem)

def selectionLength (keys : Array KZGCommitment) (key : KZGCommitment) :=
  if Lookup.position keys key = keys.size then 7 else 40

def Select (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) :=
  let j := Lookup.position keys key
  if j = keys.size then Insert c keys key j s ∧ Separate (s.regs.get .rsp) (entry s j)
  else Visit c keys key j s

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Select.effect (h : Select c keys key s) :
    let u := selected keys key s
    u.rip = c.base + BitVec.ofNat 64 (Block.offset .publish) ∧ Arrays.Keep s u ∧
    (byteView u.mem) = selectedMemory keys key s ∧ second u = second s ∧
    index u = BitVec.ofNat 64 (Lookup.position keys key) ∧ destination u = destination s := by
  unfold Select at h
  dsimp only [selected,selectedMemory] at *
  split
  · rename_i eq
    rw [if_pos eq] at h
    obtain ⟨pc,k,m,r⟩ := h.1.effect
    exact ⟨pc,k,m,r,h.1.indices h.2⟩
  · rename_i ne
    rw [if_neg ne] at h
    obtain ⟨pc,k,m,r,_⟩ := h.effect
    rw [if_pos rfl] at pc
    exact ⟨pc,k,congrArg byteView m,r,h.indices⟩

theorem Select.paired (h : Select c keys key s) (g : Select c keys key t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (same : entry s (Lookup.position keys key) = entry t (Lookup.position keys key))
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
    Installed c (selected keys key s) ∧ (selected keys key s).ms = none := by
  dsimp only [Select,selected] at *
  split
  · rename_i eq
    rw [if_pos eq] at h
    have ready : Installed c (inserted s) := h.1.start.path.keeps_code c.text h.1.start.image
    exact ⟨ready,h.1.effect.2.1.2.2.2.2.2.2.2.trans h.1.live⟩
  · rename_i ne
    rw [if_neg ne] at h
    have ready := Blocks.sameImage h.image h.effect.2.2.1
    exact ⟨ready,h.effect.2.1.2.2.2.2.2.2.2.trans h.live⟩

#print axioms Select.effect
#print axioms Select.paired
#print axioms Select.installed
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchSelect

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Block (destination)

def resolved (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) :=
  published (selected keys key s)

def finalMemory (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) :=
  (selectedMemory keys key s).write64 (destination s) (BitVec.ofNat 64 (Lookup.position keys key))

def finalLength (keys : Array KZGCommitment) (key : KZGCommitment) :=
  selectionLength keys key + 3

structure Resolve (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) : Prop where
  pick : Select c keys key s
  aligned : s.spAligned = true
  index : s.mem.canRead (Block.addr s) 8 = true
  table : s.mem.canRead (s.sp + 8#64) 8 = true
  result : s.mem.canWrite (destination s) 8 = true

variable {c : Context} {s t : State} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Resolve.start (h : Resolve c keys key s) : Block.At c .publish (selected keys key s) := by
  obtain ⟨pc,k,m,_,_,dst⟩ := h.pick.effect
  obtain ⟨im,live⟩ := h.pick.installed
  refine ⟨pc,im,live,?_,?_⟩
  · simpa only [State.spAligned,k.1] using h.aligned
  · rw [Block.Permitted,dst,Block.addr,k.1,m,selectedMemory]
    split
    · exact ⟨canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ h.index),
        canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ h.table),
        by simp only [insertion,canWrite_write64]; exact h.result⟩
    · exact ⟨h.index,h.table,h.result⟩

theorem Resolve.effect (h : Resolve c keys key s) :
    let u := resolved keys key s
    u.pc = c.base + 500#64 ∧ Arrays.Keep s u ∧
    u.mem = finalMemory keys key s ∧ second u = second s := by
  obtain ⟨_,k,m,q,i,d⟩ := h.pick.effect
  obtain ⟨pc,keep,mem,r⟩ := h.start.publish
  refine ⟨pc,k.trans keep,?_,r.1.trans q⟩
  rw [resolved,mem,d,i,m]
  rfl

theorem Resolve.paired (h : Resolve c keys key s) (g : Resolve c keys key t)
    (stack : s.sp = t.sp)
    (same : entry s (Lookup.position keys key) = entry t (Lookup.position keys key))
    (lhs : ∀ j, j = Lookup.position keys key → j < keys.size → pointer s j = pointer t j)
    (rhs : second s = second t) (dest : destination s = destination t) :
    ∃ log, Path c s log (resolved keys key s) ∧ Path c t log (resolved keys key t) ∧
      log.length = finalLength keys key := by
  obtain ⟨log,l,r,n⟩ := h.pick.paired g.pick stack same lhs rhs
  obtain ⟨_,k,_,_,_,d⟩ := h.pick.effect
  obtain ⟨_,w,_,_,_,e⟩ := g.pick.effect
  obtain ⟨suffix,u,v,m⟩ := h.start.paired_publish g.start (k.1.trans (stack.trans w.1.symm))
    (d.trans (dest.trans e.symm))
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]; rfl⟩

#print axioms Resolve.start
#print axioms Resolve.effect
#print axioms Resolve.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

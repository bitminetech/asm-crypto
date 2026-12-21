import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchSelect

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

open Block (destination)

def resolved (keys : Array KZGCommitment) (key : KZGCommitment) (s : CPU) :=
  published (selected keys key s)

def finalMemory (keys : Array KZGCommitment) (key : KZGCommitment) (s : CPU) :=
  (selectedMemory keys key s).write64 (destination s) (BitVec.ofNat 64 (Lookup.position keys key))

def finalLength (keys : Array KZGCommitment) (key : KZGCommitment) :=
  selectionLength keys key + 5

structure Resolve (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : CPU) : Prop where
  pick : Select c keys key s
  grant : Block.Grants c .publish (selected keys key s)

variable {c : Context} {s t : CPU} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Resolve.start (h : Resolve c keys key s) : Block.At c .publish (selected keys key s) := by
  obtain ⟨pc,k,m,_,_,dst⟩ := h.pick.effect
  exact ⟨pc,h.pick.installed,h.grant⟩

theorem Resolve.effect (h : Resolve c keys key s) :
    let u := resolved keys key s
    u.pc = c.base + 348#64 ∧ Arrays.Keep s u ∧
    u.mem = finalMemory keys key s ∧ second u = second s := by
  obtain ⟨_,k,m,q,i,d⟩ := h.pick.effect
  obtain ⟨pc,keep,mem,r⟩ := h.start.publish
  refine ⟨pc,k.trans keep,?_,r.1.trans q⟩
  rw [resolved,mem,d,i,m]
  rfl

theorem Resolve.paired (h : Resolve c keys key s) (g : Resolve c keys key t)
    (stack : s.reg 2 = t.reg 2)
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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

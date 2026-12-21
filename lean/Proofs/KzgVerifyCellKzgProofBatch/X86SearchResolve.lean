import Proofs.KzgVerifyCellKzgProofBatch.X86SearchSelect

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

open Block (destination)

def resolved (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) :=
  published (selected keys key s)

def finalMemory (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) :=
  (selectedMemory keys key s).write64 (destination s) (BitVec.ofNat 64 (Lookup.position keys key))

def finalLength (keys : Array KZGCommitment) (key : KZGCommitment) :=
  selectionLength keys key + 4

structure Resolve (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) : Prop where
  pick : Select c keys key s
  grant : Block.Grants c .publish (selected keys key s)

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Resolve.start (h : Resolve c keys key s) : Block.At c .publish (selected keys key s) := by
  obtain ⟨pc,k,m,_,_,dst⟩ := h.pick.effect
  exact ⟨pc,h.pick.installed.1,h.pick.installed.2,h.grant⟩

theorem Resolve.effect (h : Resolve c keys key s) :
    let u := resolved keys key s
    u.rip = c.base + 554#64 ∧ Arrays.Keep s u ∧
    (byteView u.mem) = finalMemory keys key s ∧ second u = second s := by
  obtain ⟨_,k,m,q,i,d⟩ := h.pick.effect
  obtain ⟨pc,keep,mem,r⟩ := h.start.publish
  refine ⟨pc,k.trans keep,?_,r.trans q⟩
  rw [resolved,mem,d,i,m]
  rfl

theorem Resolve.paired (h : Resolve c keys key s) (g : Resolve c keys key t)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

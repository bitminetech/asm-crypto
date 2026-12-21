import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchFetch

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

open Crypto.BlsFpNeg.ARM64 (readWords)

def pointer (s : CPU) (j : Nat) := s.mem.read64 (entry s j)
def visited (s : CPU) := checked (fetched s)

structure Visit (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : CPU) : Prop extends Fetch c keys key j s where
  stored : (readWords s.mem (pointer s j)).bytes = keys[j].bytes
  currentKey : (readWords s.mem (second s)).bytes = key.bytes
  left : Read s (pointer s j) 6
  right : Read s (second s) 6

variable {c : Context} {s t : CPU} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Visit.probe (h : Visit c keys key j s) : Probe c keys key j (fetched s) := by
  obtain ⟨pc,k,m,p,q,_⟩ := h.toFetch.effect
  have im := Blocks.sameImage h.image m
  refine ⟨⟨pc,im⟩,h.lt,h.le,?_,?_,?_,?_⟩
  · rw [p,m]
    exact h.stored
  · rw [q,m]
    exact h.currentKey
  · unfold Read
    rw [p,m]
    exact h.left
  · unfold Read
    rw [q,m]
    exact h.right

theorem Visit.effect (h : Visit c keys key j s) :
    let u := visited s
    u.pc = c.base + (if j = Lookup.position keys key then 334#64 else 308#64) ∧
    Arrays.Keep s u ∧ u.mem = s.mem ∧ second u = second s ∧ row u = row s := by
  obtain ⟨_,k,m,_,q,r⟩ := h.toFetch.effect
  have res := h.probe.toCheck.result
  refine ⟨h.probe.branch,k.trans h.probe.toCheck.keep,res.memory.trans m,res.key.trans q,res.index.trans r⟩

theorem Visit.paired (h : Visit c keys key j s) (g : Visit c keys key j t)
    (stack : s.reg 2 = t.reg 2) (same : entry s j = entry t j)
    (lhs : pointer s j = pointer t j) (rhs : second s = second t) :
    ∃ log, Path c s log (visited s) ∧ Path c t log (visited t) ∧ log.length = 60 := by
  obtain ⟨_,k,_,p,q,_⟩ := h.toFetch.effect
  obtain ⟨_,w,_,a,b,_⟩ := g.toFetch.effect
  obtain ⟨log,l,r,n⟩ := h.toFetch.paired g.toFetch stack same
  obtain ⟨suffix,u,v,m,_⟩ := h.probe.paired g.probe
    (p.trans (lhs.trans a.symm)) (q.trans (rhs.trans b.symm))
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]⟩

#print axioms Visit.probe
#print axioms Visit.effect
#print axioms Visit.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

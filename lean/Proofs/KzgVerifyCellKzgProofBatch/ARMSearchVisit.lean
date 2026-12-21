import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchFetch

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Crypto.BlsFpNeg.ARM64 (readWords)

def pointer (s : State) (j : Nat) := s.mem.read64 (entry s j)
def visited (s : State) := checked (fetched s)

structure Visit (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : State) : Prop extends Fetch c keys key j s where
  stored : (readWords s.mem (pointer s j)).bytes = keys[j].bytes
  currentKey : (readWords s.mem (second s)).bytes = key.bytes
  left : HasKey s.mem (pointer s j)
  right : HasKey s.mem (second s)

variable {c : Context} {s t : State} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Visit.probe (h : Visit c keys key j s) : Probe c keys key j (fetched s) := by
  obtain ⟨pc,k,m,p,q,_⟩ := h.toFetch.effect
  have im := Blocks.sameImage h.image m
  refine ⟨⟨pc,im,?_,?_,k.2.2.2.2.2.2.2.2.2.trans h.live⟩,h.lt,h.le,?_,?_⟩
  · rw [p,m]
    exact h.left
  · rw [q,m]
    exact h.right
  · rw [p,m]
    exact h.stored
  · rw [q,m]
    exact h.currentKey

theorem Visit.effect (h : Visit c keys key j s) :
    let u := visited s
    u.pc = c.base + (if j = Lookup.position keys key then 488#64 else 456#64) ∧
    Arrays.Keep s u ∧ u.mem = s.mem ∧ second u = second s ∧ row u = row s := by
  obtain ⟨_,k,m,_,q,r⟩ := h.toFetch.effect
  have res := h.probe.toCheck.result
  refine ⟨h.probe.branch,k.trans h.probe.toCheck.keep,res.memory.trans m,res.key.trans q,res.index.trans r⟩

theorem Visit.paired (h : Visit c keys key j s) (g : Visit c keys key j t)
    (stack : s.sp = t.sp) (same : entry s j = entry t j)
    (lhs : pointer s j = pointer t j) (rhs : second s = second t) :
    ∃ log, Path c s log (visited s) ∧ Path c t log (visited t) ∧ log.length = 29 := by
  obtain ⟨_,k,_,p,q,_⟩ := h.toFetch.effect
  obtain ⟨_,w,_,a,b,_⟩ := g.toFetch.effect
  obtain ⟨log,l,r,n⟩ := h.toFetch.paired g.toFetch stack same
  obtain ⟨suffix,u,v,m,_⟩ := h.probe.paired g.probe (k.1.trans (stack.trans w.1.symm))
    (p.trans (lhs.trans a.symm)) (q.trans (rhs.trans b.symm))
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]⟩

#print axioms Visit.probe
#print axioms Visit.effect
#print axioms Visit.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

import Proofs.KzgVerifyCellKzgProofBatch.X86SearchFetch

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

open Crypto.BlsFpNeg.ARM64 (readWords)

def pointer (s : Cpu) (j : Nat) := s.mem.readSize .q (entry s j)
def visited (s : Cpu) := checked (fetched s)

structure Visit (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : Cpu) : Prop extends Fetch c keys key j s where
  stored : (readWords (byteView s.mem) (pointer s j)).bytes = keys[j].bytes
  currentKey : (readWords (byteView s.mem) (second s)).bytes = key.bytes
  can : canonical (c.base + 535#64) = true
  rightsCompare : Native.Rights c.auth (fetched s) code

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Visit.probe (h : Visit c keys key j s) : Probe c keys key j (fetched s) := by
  obtain ⟨pc,k,m,p,q,_⟩ := h.toFetch.effect
  have im := Blocks.sameImage h.image m
  refine ⟨⟨pc,im,k.2.2.2.2.2.2.2.trans h.live,h.can,h.rightsCompare⟩,h.lt,h.le,?_,?_⟩
  · rw [p,m]
    exact h.stored
  · rw [q,m]
    exact h.currentKey

theorem Visit.effect (h : Visit c keys key j s) :
    let u := visited s
    u.rip = c.base + (if j = Lookup.position keys key then 535#64 else 507#64) ∧
    Arrays.Keep s u ∧ u.mem = s.mem ∧ second u = second s ∧ row u = row s := by
  obtain ⟨_,k,m,_,q,r⟩ := h.toFetch.effect
  have res := h.probe.toCheck.result
  refine ⟨h.probe.branch,k.trans h.probe.toCheck.keep,res.memory.trans m,res.key.trans q,?_⟩
  unfold visited row
  rw [res.memory,res.stack,m,k.1]

theorem Visit.paired (h : Visit c keys key j s) (g : Visit c keys key j t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (same : entry s j = entry t j)
    (lhs : pointer s j = pointer t j) (rhs : second s = second t) :
    ∃ log, Path c s log (visited s) ∧ Path c t log (visited t) ∧ log.length = 40 := by
  obtain ⟨_,k,_,p,q,_⟩ := h.toFetch.effect
  obtain ⟨_,w,_,a,b,_⟩ := g.toFetch.effect
  obtain ⟨log,l,r,n⟩ := h.toFetch.paired g.toFetch stack same
  obtain ⟨suffix,u,v,m,_⟩ := h.probe.paired g.probe
    (p.trans (lhs.trans a.symm)) (q.trans (rhs.trans b.symm))
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]⟩

#print axioms Visit.probe
#print axioms Visit.effect
#print axioms Visit.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

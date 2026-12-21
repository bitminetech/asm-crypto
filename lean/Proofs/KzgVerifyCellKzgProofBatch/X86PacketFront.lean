import Proofs.KzgVerifyCellKzgProofBatch.X86PacketFirst

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open X86 Crypto.X86_64

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {a : Values}

variable {p : Address} {z y : Cpu}
attribute [local irreducible] afterFirst Assembly.copied Assembly.prepared

structure Front (c : Context) (l : Layout) (v : Input) (p : Address) (s u z : Cpu) : Prop where
  first : First c l v p s u
  state : z = afterFirst u
  second : VectorSite c z

def finish (z : Cpu) := vectors z 18
def lastLog (z : Cpu) := Sum.VectorCopy.trace (moves 18) z

variable (h : Front c l v p s u z)
include h

theorem Front.run :
    Path c s (firstLog s u) z ∧
    Sum.VectorCopy.Walk c z (lastLog z) (finish z) ∧ Installed c (finish z) :=
  ⟨by rw [h.state];exact h.first.run,h.second.run⟩

theorem Front.paired (g : Front c l v p t w y) :
    firstLog s u = firstLog t w ∧ (firstLog s u).length = 95 ∧
    lastLog z = lastLog y ∧ (lastLog z).length = 36 := by
  obtain ⟨same,cost⟩ := h.first.paired g.first
  obtain ⟨a,_,b,_⟩ := h.first.result
  obtain ⟨d,_,e,_⟩ := g.first.result
  exact ⟨same,cost,h.second.paired g.second (by rw [h.state,g.state,a.key,d.key])
    (by rw [h.state,g.state,b,e])⟩

theorem Front.result :
    Bank l p (finish z) ∧ (finish z).rip = c.base + 2203#64 ∧
    (finish z).regs.get .r12 = Assembly.pairs (l.scratch v) ∧
    byteView (finish z).mem = Assembly.prepared l v (byteView s.mem) := by
  obtain ⟨a,_,b,e⟩ := h.first.result
  rw [← h.state] at a b e
  obtain ⟨m,pc,k,_⟩ := h.second.result
  refine ⟨a.keep k,pc,k.2.2.2.1.trans b,?_⟩
  rw [finish,m,src,dst,a.key,b,e,Assembly.prepared]

theorem Front.data (valid : l.Valid v)
    (ready : BatchImages.Workspace.Ready (l.scratch v) v.capacity v.commitments.size)
    (points : Assembly.Terms v (l.scratch v) (byteView s.mem) a)
    (setup : TrustedSetupOfBytes.Settings l.settings (byteView s.mem) v.setup) :
    Assembly.Powered v (l.scratch v) (byteView (finish z).mem) a ∧
    TrustedSetupOfBytes.Settings l.settings (byteView (finish z).mem) v.setup := by
  rw [h.result.2.2.2]
  exact points.prepare valid ready setup

#print axioms Front.run
#print axioms Front.paired
#print axioms Front.result
#print axioms Front.data
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing

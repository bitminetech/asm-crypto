import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {a : Values}

variable {p : Address}
attribute [local irreducible] count firstArgs Assembly.counted Assembly.copied

structure Source (l : Layout) (v : Input) (p : Address) (s t : State) : Prop where
  bank : Bank l p t
  packet : t.readReg64 .x28 = Assembly.pairs (l.scratch v)
  src : t.readReg64 .x11 = (slot (l.scratch v) 268416 144).base
  dst : t.readReg64 .x12 = Assembly.pairs (l.scratch v) + 8#64
  mem : t.mem = Assembly.counted (l.scratch v) s.mem

theorem Start.source (h : Start c l p s) (v : Input) : Source l v p s (initial s) := by
  obtain ⟨b,_,ptr,m⟩ := h.counted v
  obtain ⟨k,ram,_,packet,src,dst⟩ := firstArgs_effect (count s)
  unfold initial
  refine ⟨b.keep k,packet.trans ptr,?_,?_,?_⟩
  · rw [src,b.work,Assembly.proof_base]
  · rw [dst,ptr]
  · rw [ram,m]

structure First (c : Context) (l : Layout) (v : Input) (p : Address) (s u : State) : Prop where
  start : Start c l p s
  input : Source l v p s u
  state : u = initial s
  transfer : Transfer c false u

def afterFirst (u : State) := Crypto.BlsG1Neg.ARM64.copiedPairs 9 u
def firstLog (s u : State) : Events := startLog s ++ events false u

attribute [local irreducible] initial
variable (h : First c l v p s u)
include h

theorem First.run : Path c s (firstLog s u) (afterFirst u) := by
  have path := h.start.run v
  rw [← h.state] at path
  exact path.append h.transfer.run

theorem First.result :
    let t := afterFirst u
    Bank l p t ∧ t.pc = c.base + 1584#64 ∧
    t.readReg64 .x28 = Assembly.pairs (l.scratch v) ∧
    t.mem = Assembly.copied (l.scratch v) s.mem := by
  obtain ⟨m,pc,k,b⟩ := h.transfer.result
  refine ⟨h.input.bank.keep k,pc,b.trans h.input.packet,?_⟩
  have e := h.input.mem
  rw [h.input.src,h.input.dst,e] at m
  rw [Assembly.copied]
  exact m

theorem First.paired (g : First c l v p t w) :
    firstLog s u = firstLog t w ∧ (firstLog s u).length = 26 := by
  obtain ⟨same,size⟩ := h.start.paired g.start v
  have a := h.input.src.trans g.input.src.symm
  have b := h.input.dst.trans g.input.dst.symm
  obtain ⟨eq,cost⟩ := h.transfer.paired g.transfer (h.input.bank.sp.trans g.input.bank.sp.symm) a b
  exact ⟨congrArg₂ List.append same eq,by rw [firstLog,List.length_append,size,cost];rfl⟩

#print axioms Start.source
#print axioms First.run
#print axioms First.result
#print axioms First.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing

import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketFirst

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

variable {p : Address} {z y : State}
attribute [local irreducible] afterFirst Assembly.copied Assembly.prepared

structure Front (c : Context) (l : Layout) (v : Input) (p : Address) (s u z : State) : Prop where
  first : First c l v p s u
  state : z = powerArgs (afterFirst u)
  second : Transfer c true z

def finish (z : State) := Crypto.BlsG1Neg.ARM64.copiedPairs 18 z
def lastLog (u z : State) := decodedEvents (code .power) (afterFirst u) ++ events true z

variable (h : Front c l v p s u z)
include h

theorem Front.source :
    Bank l p z ∧ z.readReg64 .x28 = Assembly.pairs (l.scratch v) ∧
    z.readReg64 .x11 = l.settings + 1198080#64 ∧
    z.readReg64 .x12 = Assembly.pairs (l.scratch v) + 152#64 ∧
    z.mem = Assembly.copied (l.scratch v) s.mem := by
  obtain ⟨a,_,b,e⟩ := h.first.result
  obtain ⟨k,m,_,base,src,dst⟩ := powerArgs_effect (afterFirst u)
  rw [h.state]
  exact ⟨a.keep k,base.trans b,by rw [src,a.key],by rw [dst,b],m.trans e⟩

theorem Front.run :
    Path c s (firstLog s u ++ lastLog u z) (finish z) := by
  have first := h.first.run
  obtain ⟨bank,pc,_,_⟩ := h.first.result
  have args := replay (c := c) .power _ pc
    (Blocks.keep first h.first.start.image) (bank.keep (powerArgs_effect _).1).live
  change Path c _ _ (powerArgs (afterFirst u)) at args
  rw [← h.state] at args
  exact first.append (args.append h.second.run)

theorem Front.paired (g : Front c l v p t w y) :
    firstLog s u = firstLog t w ∧ (firstLog s u).length = 26 ∧
    lastLog u z = lastLog w y ∧ (lastLog u z).length = 41 := by
  obtain ⟨same,cost⟩ := h.first.paired g.first
  obtain ⟨a,b,_,_⟩ := h.first.result
  obtain ⟨d,e,_,_⟩ := g.first.result
  obtain ⟨j,_,src,dst,_⟩ := h.source
  obtain ⟨k,_,src',dst',_⟩ := g.source
  have front := powerArgs_trace _ _ (b.trans e.symm) (a.sp.trans d.sp.symm)
  obtain ⟨eq,len⟩ := h.second.paired g.second (j.sp.trans k.sp.symm)
    (src.trans src'.symm) (dst.trans dst'.symm)
  exact ⟨same,cost,congrArg₂ List.append front eq,by rw [lastLog,List.length_append,len];rfl⟩

theorem Front.result :
    Bank l p (finish z) ∧ (finish z).pc = c.base + 1748#64 ∧
    (finish z).readReg64 .x28 = Assembly.pairs (l.scratch v) ∧
    (finish z).mem = Assembly.prepared l v s.mem := by
  obtain ⟨a,b,src,dst,e⟩ := h.source
  obtain ⟨m,pc,k,ptr⟩ := h.second.result
  refine ⟨a.keep k,pc,ptr.trans b,?_⟩
  rw [src,dst,e] at m
  rw [Assembly.prepared]
  exact m

theorem Front.data (valid : l.Valid v)
    (ready : BatchImages.Workspace.Ready (l.scratch v) v.capacity v.commitments.size)
    (points : Assembly.Terms v (l.scratch v) s.mem a)
    (setup : TrustedSetupOfBytes.Settings l.settings s.mem v.setup) :
    Assembly.Powered v (l.scratch v) (finish z).mem a ∧
    TrustedSetupOfBytes.Settings l.settings (finish z).mem v.setup := by
  rw [h.result.2.2.2]
  exact points.prepare valid ready setup

#print axioms Front.source
#print axioms Front.run
#print axioms Front.paired
#print axioms Front.result
#print axioms Front.data
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing

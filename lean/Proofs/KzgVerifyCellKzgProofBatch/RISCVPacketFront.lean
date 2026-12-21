import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketFirst

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

variable {p : Address} {z y : CPU}
attribute [local irreducible] afterFirst Assembly.copied Assembly.prepared

structure Front (c : Context) (l : Layout) (v : Input) (p : Address) (s u z : CPU) : Prop where
  first : First c l v p s u
  state : z = powerArgs (afterFirst u)
  args : Grants c .power (afterFirst u)
  second : Transfer c true z

def finish (z : CPU) := copyPrefix z 36
def lastLog (u z : CPU) := observations (code .power) (afterFirst u) ++ cycleEvents z 36

variable (h : Front c l v p s u z)
include h

theorem Front.source :
    Bank l p z ∧ z.reg 26 = Assembly.pairs (l.scratch v) ∧
    z.reg 29 = l.settings + 1198080#64 ∧
    z.reg 30 = Assembly.pairs (l.scratch v) + 152#64 ∧
    z.mem = Assembly.copied (l.scratch v) s.mem := by
  obtain ⟨a,_,b,e⟩ := h.first.result
  obtain ⟨k,m,_,base,src,dst,_⟩ := powerArgs_effect (afterFirst u)
  rw [h.state]
  exact ⟨a.keep k,base.trans b,by rw [src,a.key],by rw [dst,b],m.trans e⟩

theorem Front.run :
    Path c s (firstLog s u ++ lastLog u z) (finish z) := by
  have first := h.first.run
  obtain ⟨bank,pc,_,_⟩ := h.first.result
  have args := replay (c := c) .power _ pc
    (Blocks.keep first h.first.start.image) h.args
  change Path c _ _ (powerArgs (afterFirst u)) at args
  rw [← h.state] at args
  exact first.append (args.append (h.second.run 36 le_rfl))

theorem Front.paired (g : Front c l v p t w y) :
    firstLog s u = firstLog t w ∧ (firstLog s u).length = 119 ∧
    lastLog u z = lastLog w y ∧ (lastLog u z).length = 222 := by
  obtain ⟨same,cost⟩ := h.first.paired g.first
  obtain ⟨a,b,_,_⟩ := h.first.result
  obtain ⟨d,e,_,_⟩ := g.first.result
  obtain ⟨j,_,src,dst,_⟩ := h.source
  obtain ⟨k,_,src',dst',_⟩ := g.source
  have front := powerArgs_trace _ _ (b.trans e.symm)
  have eq := h.second.paired g.second
    (src.trans src'.symm) (dst.trans dst'.symm) 36 le_rfl
  have len := VerifyImpl.RISCV64.cycle_length z 36
  exact ⟨same,cost,congrArg₂ List.append front eq,by rw [lastLog,List.length_append,len];rfl⟩

theorem Front.result :
    Bank l p (finish z) ∧ (finish z).pc = c.base + 1226#64 ∧
    (finish z).reg 26 = Assembly.pairs (l.scratch v) ∧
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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing

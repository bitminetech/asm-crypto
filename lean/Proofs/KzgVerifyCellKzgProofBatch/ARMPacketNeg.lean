import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketNative
import Proofs.KzgG1Fft.ARMNegRun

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

open Crypto.Kzg.G1Fft.ARM64.Session
open Crypto.BlsG1Double (readPoint)
variable {p : Address} {xs ys : Events}
attribute [local irreducible] entered target

structure Negate (c : Context) (l : Layout) (v : Input) (p : Address) (s : State) where
  here : Here c .flip l v p s
  child : Crypto.BlsG1Neg.ARM64Actual.Invocation (target c .flip)
  cpu : child.cpu = entered c .flip s

variable (h : Negate c l v p s)
include h

theorem Negate.active : Active c .flip l v p h.child.cpu := by
  rw [h.cpu]
  exact h.here.active

theorem Negate.args :
    h.child.cpu.readReg64 .x0 = (slot (l.scratch v) 268704 144).base ∧
    h.child.cpu.readReg64 .x1 = Assembly.pairs (l.scratch v) + 584#64 := by
  rw [h.cpu]
  exact h.here.flip

theorem Negate.public (g : Negate c l v p t) :
    Crypto.BlsG1Neg.ARM64Actual.SamePublic h.child g.child := by
  have src := h.args.1.trans g.args.1.symm
  have dst := h.args.2.trans g.args.2.symm
  have stack := h.active.bank.sp.trans g.active.bank.sp.symm
  have ret := h.active.ret.trans g.active.ret.symm
  exact ⟨stack,src,dst,ret⟩

theorem Negate.paired (g : Negate c l v p t) :
    ∃ log u w, Neg.Serial h.child log u ∧ Neg.Serial g.child log w ∧ log.length ≤ Neg.cost := by
  obtain ⟨u,xs,left⟩ := Neg.run h.child
  obtain ⟨w,ys,right⟩ := Neg.run g.child
  have same := Neg.Route.public left.path right.path (h.public g)
  subst ys
  exact ⟨_,_,_,left,right,Neg.Route.length left.path⟩

theorem Negate.returned (r : Neg.Serial h.child xs u) :
    u.pc = c.base + 1764#64 ∧ Bank l p u ∧
    u.readReg64 .x28 = Assembly.pairs (l.scratch v) := by
  have k := r.kept
  have a := h.active
  have b := a.bank
  refine ⟨k.pc.trans a.ret,⟨k.stack.trans b.sp,k.vals.trans b.key,
    k.stride.trans b.work,k.index.trans b.out,k.live⟩,?_⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := r.path
  exact (Crypto.BlsG1Neg.ARM64Actual.serial_result h.child).saved 11 |>.trans a.packet

theorem Negate.value (r : Neg.Serial h.child xs u) :
    BlsG1Neg.Result (readPoint h.child.cpu.mem (slot (l.scratch v) 268704 144).base)
      (readPoint u.mem (Assembly.pairs (l.scratch v) + 584#64)) := by
  rw [← h.args.1,← h.args.2]
  exact r.value

theorem Negate.outside (r : Neg.Serial h.child xs u) (q : Address)
    (free : ¬(Crypto.BlsG1Neg.ARM64Actual.frameRegion h.child.cpu).Contains q)
    (away : ¬(slot (l.scratch v) 269576 144).Contains q) :
    u.mem.cells q = h.child.cpu.mem.cells q := by
  apply r.outside q free
  change ¬(⟨h.child.cpu.readReg64 .x1,144⟩ : Region).Contains q
  rw [h.args.2,Assembly.addr _ 584 144]
  exact away

#print axioms Negate.active
#print axioms Negate.args
#print axioms Negate.public
#print axioms Negate.paired
#print axioms Negate.returned
#print axioms Negate.value
#print axioms Negate.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing

import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketNative
import Proofs.KzgG1Fft.RISCVNegRun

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

open Crypto.Kzg.G1Fft.RISCV64.Session
open Crypto.BlsG1Double (readPoint)
variable {p : Address} {xs ys : Events}
attribute [local irreducible] entered target

structure Negate (c : Context) (l : Layout) (v : Input) (p : Address) (s : CPU) where
  here : Here c .flip l v p s
  child : Crypto.BlsG1Neg.RISCV64Actual.Invocation (target c .flip)
  cpu : child.cpu = entered c .flip s

variable (h : Negate c l v p s)
include h

theorem Negate.active : Active c .flip l v p h.child.cpu := by
  rw [h.cpu]
  exact h.here.active (by intro e;cases e)

theorem Negate.args :
    h.child.cpu.reg 10 = (slot (l.scratch v) 268704 144).base ∧
    h.child.cpu.reg 11 = Assembly.pairs (l.scratch v) + 584#64 := by
  rw [h.cpu]
  exact h.here.flip

theorem Negate.public (g : Negate c l v p t) :
    Crypto.BlsG1Neg.RISCV64Actual.SamePublic h.child g.child := by
  have src := h.args.1.trans g.args.1.symm
  have dst := h.args.2.trans g.args.2.symm
  have stack := h.active.bank.sp.trans g.active.bank.sp.symm
  have ret := h.active.ret.trans g.active.ret.symm
  exact ⟨src,dst,stack,ret⟩

theorem Negate.paired (g : Negate c l v p t) :
    ∃ log u w, Neg.Serial h.child log u ∧ Neg.Serial g.child log w ∧ log.length ≤ Neg.cost := by
  obtain ⟨u,xs,left⟩ := Neg.run h.child
  obtain ⟨w,ys,right⟩ := Neg.run g.child
  have same := Neg.Route.public left.path right.path (h.public g)
  subst ys
  exact ⟨_,_,_,left,right,Neg.Route.length left.path⟩

theorem Negate.returned (r : Neg.Serial h.child xs u) :
    u.pc = c.base + 1246#64 ∧ Bank l p u ∧
    u.reg 26 = Assembly.pairs (l.scratch v) := by
  have k := r.kept
  have a := h.active
  have b := a.bank
  refine ⟨k.pc.trans a.ret,⟨k.stack.trans b.sp,k.vals.trans b.key,
    k.stride.trans b.work,k.index.trans b.out⟩,?_⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := r.path
  exact (Crypto.BlsG1Neg.RISCV64Actual.native_result h.child).saved 11 |>.trans a.packet

theorem Negate.value (r : Neg.Serial h.child xs u) :
    BlsG1Neg.Result (readPoint h.child.cpu.mem (slot (l.scratch v) 268704 144).base)
      (readPoint u.mem (Assembly.pairs (l.scratch v) + 584#64)) := by
  rw [← h.args.1,← h.args.2]
  exact r.value

theorem Negate.outside (r : Neg.Serial h.child xs u) (q : Address)
    (free : ¬(Crypto.BlsG1Neg.RISCV64Actual.frameRegion h.child.cpu).Contains q)
    (away : ¬(slot (l.scratch v) 269576 144).Contains q) :
    u.mem.cells q = h.child.cpu.mem.cells q := by
  apply r.outside q free
  change ¬(⟨h.child.cpu.reg 11,144⟩ : Region).Contains q
  rw [h.args.2,Assembly.addr _ 584 144]
  exact away

#print axioms Negate.active
#print axioms Negate.args
#print axioms Negate.public
#print axioms Negate.paired
#print axioms Negate.returned
#print axioms Negate.value
#print axioms Negate.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing

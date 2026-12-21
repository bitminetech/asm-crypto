import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketBridge
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketAmbient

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

open Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
open Crypto.BlsG2Neg (pointAt)
variable {p : Address} {xs : Events}

theorem Here.twist (h : Here c .twist l v p s) :
    let t := entered c .twist s
    t.reg 10 = l.settings + 1179648#64 ∧
    t.reg 11 = Assembly.pairs (l.scratch v) + 584#64 := by
  obtain ⟨_,_,_,_,_,_,_,a,b,_⟩ := launch_regs c .twist (args .twist s)
  obtain ⟨_,_,_,_,d,e⟩ := twistArgs_effect s
  rw [h.bank.key] at d
  rw [h.packet] at e
  dsimp only [entered]
  rw [a,b]
  exact ⟨d,e⟩

attribute [local irreducible] entered target

structure Twist (c : Context) (l : Layout) (v : Input) (p : Address) (s : CPU) where
  here : Here c .twist l v p s
  child : Crypto.BlsG2Neg.RISCV64.AmbientInvocation (target c .twist)
  cpu : child.cpu = entered c .twist s

structure Twisted (h : Twist c l v p s) (xs : Events) (u : CPU) : Prop where
  serial : Flip.Serial (Crypto.BlsG2Neg.RISCV64.clipped h.child) xs
  frame : Flip.Resumed h.child u
  path : Flip.FullPath (target c .twist) h.child.cpu xs u

variable (h : Twist c l v p s)
include h

theorem Twist.active : Active c .twist l v p h.child.cpu := by
  rw [h.cpu]
  exact h.here.active (by intro e;cases e)

theorem Twist.args :
    h.child.cpu.reg 10 = l.settings + 1179648#64 ∧
    h.child.cpu.reg 11 = Assembly.pairs (l.scratch v) + 584#64 := by
  rw [h.cpu]
  exact h.here.twist

theorem Twist.paired (g : Twist c l v p t) :
    ∃ log u w, Twisted h log u ∧ Twisted g log w ∧ log.length ≤ 359 := by
  obtain ⟨e,u,r,m,path⟩ := Flip.restore h.child
  obtain ⟨f,w,d,n,other⟩ := Flip.restore g.child
  have first := h.args.1.trans g.args.1.symm
  have second := h.args.2.trans g.args.2.symm
  have sp := h.active.bank.sp.trans g.active.bank.sp.symm
  have ret := h.active.ret.trans g.active.ret.symm
  have eq := r.same d ⟨first,second,sp,ret⟩
  subst f
  exact ⟨_,_,_,⟨r,m,path⟩,⟨d,n,other⟩,r.bound⟩

theorem Twist.returned (r : Twisted h xs u) :
    u.pc = c.base + 1310#64 ∧ Bank l p u ∧
    u.reg 26 = Assembly.pairs (l.scratch v) := by
  have z := h.active
  have b := z.bank
  have d := r.frame.result
  refine ⟨d.returns.trans z.ret,⟨?_,d.saved 2 |>.trans b.key,d.saved 7 |>.trans b.work,
    d.saved 8 |>.trans b.out⟩,d.saved 11 |>.trans z.packet⟩
  exact d.stack.trans b.sp

theorem Twist.value (r : Twisted h xs u) :
    BlsG2Neg.EthLibResult (pointAt h.child.cpu.mem (l.settings + 1179648#64))
      (pointAt u.mem (Assembly.pairs (l.scratch v) + 584#64)) := by
  rw [← h.args.1,← h.args.2]
  exact r.frame.negation

#print axioms Here.twist
#print axioms Twist.active
#print axioms Twist.args
#print axioms Twist.paired
#print axioms Twist.returned
#print axioms Twist.value
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing

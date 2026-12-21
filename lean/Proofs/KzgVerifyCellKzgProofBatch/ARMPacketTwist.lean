import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketBridge
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketAmbient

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

open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
open Crypto.BlsG2Neg (pointAt)
variable {p : Address} {xs : Events}

theorem Here.twist (h : Here c .twist l v p s) :
    let t := entered c .twist s
    t.readReg64 .x0 = l.settings + 1179648#64 ∧
    t.readReg64 .x1 = Assembly.pairs (l.scratch v) + 584#64 := by
  obtain ⟨_,_,_,_,_,_,_,a,b,_⟩ := launch_regs c .twist (args .twist s)
  obtain ⟨_,_,_,_,d,e⟩ := twistArgs_effect s
  rw [h.bank.key] at d
  rw [h.packet] at e
  dsimp only [entered]
  rw [a,b]
  exact ⟨d,e⟩

attribute [local irreducible] entered target

structure Twist (c : Context) (l : Layout) (v : Input) (p : Address) (s : State) where
  here : Here c .twist l v p s
  child : Crypto.BlsG2Neg.ARM64.AmbientInvocation (target c .twist)
  cpu : child.cpu = entered c .twist s

structure Twisted (h : Twist c l v p s) (xs : Events) (u : State) : Prop where
  serial : Flip.Serial (Crypto.BlsG2Neg.ARM64.clipped h.child) xs
  frame : Flip.Resumed h.child u
  path : Flip.FullPath (target c .twist) h.child.cpu xs u

variable (h : Twist c l v p s)
include h

theorem Twist.active : Active c .twist l v p h.child.cpu := by
  rw [h.cpu]
  exact h.here.active

theorem Twist.args :
    h.child.cpu.readReg64 .x0 = l.settings + 1179648#64 ∧
    h.child.cpu.readReg64 .x1 = Assembly.pairs (l.scratch v) + 584#64 := by
  rw [h.cpu]
  exact h.here.twist

theorem Twist.paired (g : Twist c l v p t) :
    ∃ log u w, Twisted h log u ∧ Twisted g log w ∧ log.length ≤ 107 := by
  obtain ⟨e,u,r,m,path⟩ := Flip.restore h.child
  obtain ⟨f,w,d,n,other⟩ := Flip.restore g.child
  have first := h.args.1.trans g.args.1.symm
  have second := h.args.2.trans g.args.2.symm
  have sp := h.active.bank.sp.trans g.active.bank.sp.symm
  have ret := h.active.ret.trans g.active.ret.symm
  have eq := r.same d ⟨sp,first,second,ret⟩
  subst f
  exact ⟨_,_,_,⟨r,m,path⟩,⟨d,n,other⟩,r.bound⟩

theorem Twist.returned (r : Twisted h xs u) :
    u.pc = c.base + 1816#64 ∧ Bank l p u ∧
    u.readReg64 .x28 = Assembly.pairs (l.scratch v) := by
  have z := h.active
  have b := z.bank
  have d := r.frame.result
  refine ⟨d.returns.trans z.ret,⟨?_,d.saved 2 |>.trans b.key,d.saved 7 |>.trans b.work,
    d.saved 8 |>.trans b.out,d.live⟩,d.saved 11 |>.trans z.packet⟩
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing

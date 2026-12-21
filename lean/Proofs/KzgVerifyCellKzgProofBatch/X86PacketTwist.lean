import Proofs.KzgVerifyCellKzgProofBatch.X86PacketBridge
import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketSerial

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

open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
open Crypto.BlsG2Neg (pointAt)
variable {p : Address} {xs : Events}

theorem Here.twist (h : Here c .twist l v p s) :
    let t := entered c .twist s
    t.regs.get .rdi = l.settings + 1179648#64 ∧
    t.regs.get .rsi = Assembly.pairs (l.scratch v) + 584#64 := by
  obtain ⟨_,_,_,_,_,_,a,b,_⟩ := launch_regs c .twist (args .twist s)
  obtain ⟨_,_,_,_,d,e⟩ := twistArgs_effect s h.bank.live
  rw [h.bank.key] at d
  rw [h.packet] at e
  dsimp only [entered]
  rw [a,b]
  exact ⟨d,e⟩

attribute [local irreducible] entered target

structure Twist (c : Context) (l : Layout) (v : Input) (p : Address) (s : Cpu) where
  here : Here c .twist l v p s
  child : Crypto.BlsG2Neg.X86_64.Invocation (target c .twist)
  cpu : child.cpu = entered c .twist s
  auth : child.callerAuthority = c.auth

structure Twisted (h : Twist c l v p s) (xs : Events) (u : Cpu) : Prop where
  serial : Flip.Serial h.child xs
  frame : Flip.ReturnedFrame h.child u
  path : u = Crypto.BlsG2Neg.X86_64.complete h.child.cpu

variable (h : Twist c l v p s)
include h

theorem Twist.active : Active c .twist l v p h.child.cpu := by
  rw [h.cpu]
  exact h.here.active

theorem Twist.args :
    h.child.cpu.regs.get .rdi = l.settings + 1179648#64 ∧
    h.child.cpu.regs.get .rsi = Assembly.pairs (l.scratch v) + 584#64 := by
  rw [h.cpu]
  exact h.here.twist

theorem Twist.paired (g : Twist c l v p t) :
    ∃ log u w, Twisted h log u ∧ Twisted g log w ∧ log.length ≤ 217 := by
  obtain ⟨e,r,m⟩ := Flip.execute h.child
  obtain ⟨f,d,n⟩ := Flip.execute g.child
  have first := h.args.1.trans g.args.1.symm
  have second := h.args.2.trans g.args.2.symm
  have sp := h.active.bank.sp.trans g.active.bank.sp.symm
  have ret := h.active.ret.trans g.active.ret.symm
  have eq := r.same d ⟨first,second,sp,ret⟩
  subst f
  exact ⟨_,_,_,⟨r,m,rfl⟩,⟨d,n,rfl⟩,r.bound⟩

theorem Twist.returned (r : Twisted h xs u) :
    u.rip = c.base + 2299#64 ∧ Bank l p u ∧
    u.regs.get .r12 = Assembly.pairs (l.scratch v) := by
  have z := h.active
  have b := z.bank
  have d := r.frame.result
  refine ⟨d.returns.trans z.ret,⟨?_,d.saved 0 |>.trans b.key,d.saved 5 |>.trans b.work,
    d.live⟩,d.saved 2 |>.trans z.packet⟩
  have sp : u.regs.get .rsp = h.child.cpu.regs.get .rsp + 8#64 := d.stack
  rw [sp,b.sp];bv_omega

theorem Twist.value (r : Twisted h xs u) :
    BlsG2Neg.EthLibResult (pointAt (byteView h.child.cpu.mem) (l.settings + 1179648#64))
      (pointAt (byteView u.mem) (Assembly.pairs (l.scratch v) + 584#64)) := by
  rw [← h.args.1,← h.args.2]
  exact r.frame.result.ethlib

#print axioms Here.twist
#print axioms Twist.active
#print axioms Twist.args
#print axioms Twist.paired
#print axioms Twist.returned
#print axioms Twist.value
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing

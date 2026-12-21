import Proofs.KzgVerifyCellKzgProofBatch.X86PacketNative
import Proofs.KzgG1Fft.X86NegRun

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

open Crypto.Kzg.G1Fft.X86_64.Session
open Crypto.BlsG1Double (readPoint)
variable {p : Address} {xs ys : Events}
attribute [local irreducible] entered target

structure Negate (c : Context) (l : Layout) (v : Input) (p : Address) (s : Cpu) where
  here : Here c .flip l v p s
  child : Crypto.BlsG1Neg.X86Profiles.Caller c.adx (target c .flip)
  cpu : child.cpu = entered c .flip s
  subscope : ∀ {sc : Crypto.Baseline.BorrowScope}, Crypto.HMACSHA256.X86_64.ScopedAuthority sc c.auth →
    Crypto.HMACSHA256.X86_64.ScopedAuthority sc child.authority

variable (h : Negate c l v p s)
include h

theorem Negate.active : Active c .flip l v p h.child.cpu := by
  rw [h.cpu]
  exact h.here.active

theorem Negate.args :
    h.child.cpu.regs.get .rdi = (slot (l.scratch v) 268704 144).base ∧
    h.child.cpu.regs.get .rsi = Assembly.pairs (l.scratch v) + 584#64 := by
  rw [h.cpu]
  exact h.here.flip

theorem Negate.public (g : Negate c l v p t) :
    Crypto.BlsG1Neg.X86Profiles.SamePublic (Neg.restrict h.child) (Neg.restrict g.child) := by
  have src := h.args.1.trans g.args.1.symm
  have dst := h.args.2.trans g.args.2.symm
  have stack := h.active.bank.sp.trans g.active.bank.sp.symm
  exact ⟨src,dst,stack⟩

theorem Negate.paired (g : Negate c l v p t) :
    ∃ log u w, Neg.Serial h.child log u ∧ Neg.Serial g.child log w ∧ log.length ≤ Neg.cost := by
  obtain ⟨u,xs,left⟩ := Neg.run h.child
  obtain ⟨w,ys,right⟩ := Neg.run g.child
  have same := Neg.Route.public left.path right.path (h.public g)
  subst ys
  exact ⟨_,_,_,left,right,Neg.Route.length left.path⟩

theorem Negate.returned (r : Neg.Serial h.child xs u) :
    u.rip = c.base + 2223#64 ∧ Bank l p u ∧
    u.regs.get .r12 = Assembly.pairs (l.scratch v) := by
  have k := r.kept
  have a := h.active
  have b := a.bank
  refine ⟨k.pc.trans a.ret,⟨by rw [k.stack,b.sp];bv_omega,k.vals.trans b.key,
    k.stride.trans b.work,k.live⟩,?_⟩
  exact k.roots.trans a.packet

theorem Negate.value (r : Neg.Serial h.child xs u) :
    BlsG1Neg.Result (readPoint (byteView h.child.cpu.mem) (slot (l.scratch v) 268704 144).base)
      (readPoint (byteView u.mem) (Assembly.pairs (l.scratch v) + 584#64)) := by
  rw [← h.args.1,← h.args.2]
  exact r.value

theorem Negate.outside (r : Neg.Serial h.child xs u) (q : Address)
    (free : ¬(Crypto.BlsG1Neg.X86Profiles.frameRegion h.child.cpu).Contains q)
    (away : ¬(slot (l.scratch v) 269576 144).Contains q) :
    (byteView u.mem).cells q = (byteView h.child.cpu.mem).cells q := by
  apply r.outside q free
  change ¬(⟨h.child.cpu.regs.get .rsi,144⟩ : Region).Contains q
  rw [h.args.2,Assembly.addr _ 584 144]
  exact away

#print axioms Negate.active
#print axioms Negate.args
#print axioms Negate.public
#print axioms Negate.paired
#print axioms Negate.returned
#print axioms Negate.value
#print axioms Negate.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing

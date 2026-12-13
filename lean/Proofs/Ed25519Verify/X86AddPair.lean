import Proofs.Ed25519Verify.X86AddStage
import Proofs.Ed25519PointMul.X86PairedChildren

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (savedReg)
open Crypto.Ed25519.Sign.X86_64 (Replay)
open Crypto.Ed25519.PointAdd.X86_64 (SerialResult SamePublic pairedResult)


structure AddCompleted {base scope root before child physical}
    (r : AddStage base scope root before child physical) (out : Cpu) : Prop where
  result : SerialResult r.native.toInvocation out
  pc : out.rip = Stage.add.continuation base
  stack : out.regs.get .rsp = before.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = before.regs.get (savedReg i)
  frame : ∀ p, ¬(regionSlice (frame root) 456 712).Contains p →
    ¬(regionSlice (frame root) 1560 128).Contains p → out.mem.read p = child.mem.read p

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem add_pair {base scope root other s t u v left right}
    (a : AddStage base scope root s u left)
    (b : AddStage base scope other t v right)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ l r events, Replay scope u events l ∧ Replay scope v events r ∧
      events.length ≤ 1772 ∧ AddCompleted a l ∧ AddCompleted b r := by
  have arg1 : u.regs.get .rdi = v.regs.get .rdi := by
    change (args u).1 = (args v).1
    rw [congrArg Prod.fst a.call.args, congrArg Prod.fst b.call.args]
    simp only [Stage.args, sp]
  have arg2 : u.regs.get .rsi = v.regs.get .rsi := by
    change (args u).2.1 = (args v).2.1
    rw [congrArg (fun x => x.2.1) a.call.args, congrArg (fun x => x.2.1) b.call.args]
    simp only [Stage.args, sp]
  have arg3 : u.regs.get .rdx = v.regs.get .rdx := by
    change (args u).2.2.1 = (args v).2.2.1
    rw [congrArg (fun x => x.2.2.1) a.call.args, congrArg (fun x => x.2.2.1) b.call.args]
    simp only [Stage.args, sp]
  have common : SamePublic a.native.toInvocation b.native.toInvocation :=
    ⟨by change u.regs.get .rsp = v.regs.get .rsp; rw [a.call.sp, b.call.sp, sp],
      arg1, arg2, arg3, a.call.link.trans b.call.link.symm⟩
  obtain ⟨l, r, events, ls, rs, cost, lr, rr⟩ := pairedResult common a.native.scoped b.native.scoped
  have widen {subs : BorrowScope} {auth : Authority} (rights : ScopedAuthority subs auth)
      (owned : ∀ p, subs.protected p → scope.protected p)
      (write : ∀ p, subs.exclusive p → scope.exclusive p) : ScopedAuthority scope auth :=
    ⟨fun p h => owned p (rights.read p h), fun p h => write p (rights.write p h),
      fun p h => owned p (rights.exec p h)⟩
  have liftedA : Crypto.Ed25519.PointMul.X86_64.NativePath (multiplyBase base)
      a.native.borrowed u events l := .ofAdd (by rw [add_rebase]; exact ls)
  have liftedB : Crypto.Ed25519.PointMul.X86_64.NativePath (multiplyBase base)
      b.native.borrowed v events r := .ofAdd (by rw [add_rebase]; exact rs)
  have replayA := Replay.ofPointMul liftedA (widen a.native.scoped a.scopeRefines.1 a.scopeRefines.2)
    (fun p h => .inl (a.text.owned p (multiply_rebase base ▸ h)))
  have replayB := Replay.ofPointMul liftedB (widen b.native.scoped b.scopeRefines.1 b.scopeRefines.2)
    (fun p h => .inl (b.text.owned p (multiply_rebase base ▸ h)))
  have ga := addRegions a.call a.outerSP
  have gb := addRegions b.call b.outerSP
  refine ⟨l, r, events, replayA, replayB, cost,
    ⟨lr, lr.link.trans a.call.link, ?_, fun i => (lr.saved i).trans (a.call.saved i), ?_⟩,
    ⟨rr, rr.link.trans b.call.link, ?_, fun i => (rr.saved i).trans (b.call.saved i), ?_⟩⟩
  · rw [lr.stack, show a.native.toInvocation.cpu.regs.get .rsp = _ from a.call.sp, BitVec.sub_add_cancel]
  · intro p work dest
    exact liftedA.keepsNonWritable p (fun h => h.2.elim
      (fun h => work (ga.1 ▸ h)) (fun h => dest (ga.2.2.2.2 ▸ h)))
  · rw [rr.stack, show b.native.toInvocation.cpu.regs.get .rsp = _ from b.call.sp, BitVec.sub_add_cancel]
  · intro p work dest
    exact liftedB.keepsNonWritable p (fun h => h.2.elim
      (fun h => work (gb.1 ▸ h)) (fun h => dest (gb.2.2.2.2 ▸ h)))

#print axioms add_pair

end Crypto.Ed25519.Verify.X86_64

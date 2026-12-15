import Proofs.Secp256k1PointMul.X86Loop
import Proofs.Secp256k1PointMul.X86ChildTrace
import Proofs.Secp256k1PointMul.X86LocalTrace

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (dataEvents)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

theorem Child.public_head (c : Child) {base : Val} {a b : Authority} {s t : Cpu}
    (w : Work base a s) (v : Work base b t) (pcS : s.rip = base + BitVec.ofNat 64 c.offset)
    (pcT : t.rip = base + BitVec.ofNat 64 c.offset) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    c.callerTrace s = c.callerTrace t := by
  have start := c.args pcS w.live
  have finish := c.args pcT v.live
  have checked : checkFragment c.offset c.arguments = true := by cases c <;> decide +kernel
  have data : dataEvents c.arguments s = dataEvents c.arguments t := by
    cases c
    · rw [Child.arguments, argument_code.1]
      rfl
    · rw [Child.arguments, argument_code.2]
      rfl
  have argumentTrace := fragment_public checked (pcS.trans pcT.symm) start.live finish.live
    (c.arguments_granted a s) (c.arguments_granted b t) data
  simp only [Child.callerTrace, argumentTrace, start.pc, finish.pc, stack]

private theorem Child.shared_double {base : Val} {a b : Authority} {s t : Cpu}
    (w : Work base a s) (v : Work base b t) (pcS : s.rip = base + 286#64)
    (pcT : t.rip = base + 286#64) (same : RegisterFrame s t) :
    PointDouble.X86_64.SamePublic (Child.double.entered s) (Child.double.entered t) := by
  have left := Child.double.entry pcS w.live (w.addr _ (by decide))
  have right := Child.double.entry pcT v.live (v.addr _ (by decide))
  exact ⟨left.stack.trans ((congrArg (· - 8#64) same.stack.symm).trans right.stack.symm),
    left.first.trans ((congrArg (· + 0#64) same.stack.symm).trans right.first.symm),
    left.result.trans ((congrArg (· + BitVec.ofNat 64 Child.double.outOffset) same.stack.symm).trans right.result.symm),
    left.link.trans right.link.symm⟩

private theorem Child.shared_add {base : Val} {a b : Authority} {s t : Cpu}
    (w : Work base a s) (v : Work base b t) (pcS : s.rip = base + 300#64)
    (pcT : t.rip = base + 300#64) (same : RegisterFrame s t) :
    PointAdd.X86_64.SamePublic (Child.add.entered s) (Child.add.entered t) := by
  have left := Child.add.entry pcS w.live (w.addr _ (by decide))
  have right := Child.add.entry pcT v.live (v.addr _ (by decide))
  exact ⟨left.stack.trans ((congrArg (· - 8#64) same.stack.symm).trans right.stack.symm),
    left.first.trans ((congrArg (· + 96#64) same.stack.symm).trans right.first.symm),
    (left.second rfl).trans ((congrArg (· + 192#64) same.stack.symm).trans (right.second rfl).symm),
    left.result.trans ((congrArg (· + BitVec.ofNat 64 Child.add.outOffset) same.stack.symm).trans right.result.symm),
    left.link.trans right.link.symm⟩

private theorem Returned.shared {base : Val} {c : Child} {s t u v : Cpu}
    (l : Returned base c s u) (r : Returned base c t v) (same : RegisterFrame s t) : RegisterFrame u v :=
  ⟨r.stack.trans (same.stack.trans l.stack.symm), r.output.trans (same.output.trans l.output.symm),
    r.scalar.trans (same.scalar.trans l.scalar.symm), r.pool.trans (same.pool.trans l.pool.symm)⟩

theorem CycleTranscript.public {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {x y : List Event} {n : Nat} (left : CycleTranscript base a s outS x n)
    (right : CycleTranscript base b t outT y n) (same : RegisterFrame s t) :
    x = y ∧ RegisterFrame outS outT := by
  obtain ⟨ls, le, lf, lg, lp, lq, lr, lu, ⟨_, ld⟩, ⟨_, la⟩, rfl, rfl⟩ := left.body
  obtain ⟨rs, re, rf, rg, rp, rq, rr, ru, ⟨_, rd⟩, ⟨_, ra⟩, rfl, rfl⟩ := right.body
  have doubleShape := Child.shared_double left.start right.start left.pc right.pc same
  have doubleTrace := PointDouble.X86_64.linked_trace_public ld.invocation rd.invocation doubleShape
    ld.grants rd.grants ld.arithmetic rd.arithmetic ld.exit rd.exit ld.live rd.live ld.returnedLive rd.returnedLive
  have ldWork := left.start.after_replay lp lr.stack lr.live
  have rdWork := right.start.after_replay rp rr.stack rr.live
  have afterDouble := lr.shared rr same
  have addShape := Child.shared_add ldWork rdWork lr.pc rr.pc afterDouble
  have addTrace := PointAdd.X86_64.linked_trace_public la.invocation ra.invocation addShape
    la.grants ra.grants la.arithmetic ra.arithmetic la.exit ra.exit la.live ra.live la.returnedLive ra.returnedLive
  have afterAdd := lu.shared ru afterDouble
  have lw := ldWork.after_replay lq lu.stack lu.live
  have rwk := rdWork.after_replay rq ru.stack ru.live
  have lScalar := (left.scalar.after_frame ((lr.loopFrame left.start).trans (lu.loopFrame ldWork))).1
  have rScalar := (right.scalar.after_frame ((rr.loopFrame right.start).trans (ru.loopFrame rdWork))).1
  let i : Fin 256 := ⟨n, left.bound⟩
  have lIndex := lu.index.trans (lr.index.trans left.index)
  have rIndex := ru.index.trans (rr.index.trans right.index)
  have selectTrace := selection_trace_public lw rwk lScalar rScalar i lu.pc ru.pc lIndex rIndex
    afterAdd.stack.symm afterAdd.scalar.symm
  have lst := (select_round lw lScalar i lu.pc lIndex).2.frame
  have rst := (select_round rwk rScalar i ru.pc rIndex).2.frame
  refine ⟨?_, ⟨rst.stack.trans (afterAdd.stack.trans lst.stack.symm),
    rst.output.trans (afterAdd.output.trans lst.output.symm),
    rst.scalar.trans (afterAdd.scalar.trans lst.scalar.symm), rst.pool.trans (afterAdd.pool.trans lst.pool.symm)⟩⟩
  rw [Child.public_head .double left.start right.start left.pc right.pc same.stack.symm, doubleTrace,
    Child.public_head .add ldWork rdWork lr.pc rr.pc afterDouble.stack.symm, addTrace, selectTrace]

theorem Rounds.public {base : Val} {a b : Authority} {s t outS outT : Cpu} {n : Nat} {x y : List Event}
    (left : Rounds base a s outS n x) (right : Rounds base b t outT n y) (same : RegisterFrame s t) :
    x = y ∧ RegisterFrame outS outT := by
  induction left generalizing t outT y with
  | complete => cases right; exact ⟨rfl, same⟩
  | next current rest ih =>
    cases right with
    | next other tail =>
      obtain ⟨first, nearby⟩ := current.public other same
      obtain ⟨second, final⟩ := ih tail nearby
      exact ⟨congrArg₂ List.append first second, final⟩

end Crypto.Secp256k1.PointMul.X86_64

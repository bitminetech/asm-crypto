import Proofs.Secp256k1PointMul.RISCVLoop
import Proofs.Secp256k1PointMul.RISCVChildTrace
import Proofs.Secp256k1PointMul.RISCVLocalTrace

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations execute)
open Crypto.BlsFp6Mul.RISCV64 (view view_register)
open Crypto.Secp256k1.PointAdd.RISCV64 (SamePublic)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)

attribute [local irreducible] execute

set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

theorem Child.public_head (c : Child) {s t : CPU} (pc : s.pc = t.pc) :
    observations c.prefix s = observations c.prefix t := by
  cases c <;> simp (config := {decide := true}) [Child.prefix, double_code, add_code, callDouble,
    callAdd, observations, Op.accesses, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.aesCall, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, pc]

private theorem Child.shared_double {base : Addr} {s t : CPU} (a : s.pc = base + 156#64)
    (b : t.pc = base + 156#64) (same : RegisterFrame s t) :
    let sa := Child.double.entered s
    let sb := Child.double.entered t
    PointDouble.RISCV64.SamePublic
      (view (PointDouble.RISCV64.borrowScope (doubleBase base) sa) sa)
      (view (PointDouble.RISCV64.borrowScope (doubleBase base) sb) sb) := by
  have aEntry := Child.double.entry base s a
  have bEntry := Child.double.entry base t b
  constructor <;> simp only [view_register]
  · exact aEntry.stack.trans (same.stack.symm.trans bEntry.stack.symm)
  · exact aEntry.first.trans ((congrArg (· + 0#64) same.stack.symm).trans bEntry.first.symm)
  · exact aEntry.output.trans ((congrArg (· + BitVec.ofNat 64 Child.double.outOffset) same.stack.symm).trans bEntry.output.symm)
  · exact aEntry.link.trans bEntry.link.symm

private theorem Child.shared_add {base : Addr} {s t : CPU} (a : s.pc = base + 164#64)
    (b : t.pc = base + 164#64) (same : RegisterFrame s t) :
    let sa := Child.add.entered s
    let sb := Child.add.entered t
    PointAdd.RISCV64.SamePublic
      (view (PointAdd.RISCV64.borrowScope (addBase base) sa) sa)
      (view (PointAdd.RISCV64.borrowScope (addBase base) sb) sb) := by
  have aEntry := Child.add.entry base s a
  have bEntry := Child.add.entry base t b
  constructor <;> simp only [view_register]
  · exact aEntry.stack.trans (same.stack.symm.trans bEntry.stack.symm)
  · exact aEntry.first.trans ((congrArg (· + 96#64) same.stack.symm).trans bEntry.first.symm)
  · exact (aEntry.second rfl).trans ((congrArg (· + 192#64) same.stack.symm).trans (bEntry.second rfl).symm)
  · exact aEntry.output.trans ((congrArg (· + BitVec.ofNat 64 Child.add.outOffset) same.stack.symm).trans bEntry.output.symm)
  · exact aEntry.link.trans bEntry.link.symm

theorem CycleTranscript.public {base : Addr} {s t a b : CPU} {x y : List (List Access)} {n : Nat}
    (left : CycleTranscript base s a x n) (right : CycleTranscript base t b y n)
    (same : RegisterFrame s t) : x = y ∧ RegisterFrame a b := by
  obtain ⟨ls, le, lf, lg, lp, lq, lr, lu, ld, la, rfl, rfl⟩ := left.parts
  obtain ⟨rs, re, rf, rg, rp, rq, rr, ru, rd, ra, rfl, rfl⟩ := right.parts
  have doubleShape := Child.shared_double left.pc right.pc same
  have doubleTrace := PointDouble.RISCV64.linked_trace_public ld.invocation rd.invocation
    doubleShape ld.body rd.body ld.exit rd.exit
  have afterDouble : RegisterFrame ls rs :=
    ⟨rr.stack.trans (same.stack.trans lr.stack.symm),
     rr.scalar.trans (same.scalar.trans lr.scalar.symm),
     rr.output.trans (same.output.trans lr.output.symm),
     rr.pool.trans (same.pool.trans lr.pool.symm)⟩
  have addShape := Child.shared_add lr.pc rr.pc afterDouble
  have addTrace := PointAdd.RISCV64.linked_trace_public la.invocation ra.invocation
    addShape la.body ra.body la.exit ra.exit
  have afterAdd : RegisterFrame le re :=
    ⟨ru.stack.trans (afterDouble.stack.trans lu.stack.symm),
     ru.scalar.trans (afterDouble.scalar.trans lu.scalar.symm),
     ru.output.trans (afterDouble.output.trans lu.output.symm),
     ru.pool.trans (afterDouble.pool.trans lu.pool.symm)⟩
  have lw := (left.work.after_child lp lr).after_child lq lu
  have rwork := (right.work.after_child rp rr).after_child rq ru
  have lframe := lr.loopFrame left.work
  have rframe := rr.loopFrame right.work
  have lsecond := lu.loopFrame (left.work.after_child lp lr)
  have rsecond := ru.loopFrame (right.work.after_child rp rr)
  have lScalar := (left.scalar.after_replay (lp.append lq) (lsecond.regs.stack.trans lframe.regs.stack)
    (lsecond.regs.scalar.trans lframe.regs.scalar) (lframe.trans lsecond).outside).1
  have rScalar := (right.scalar.after_replay (rp.append rq) (rsecond.regs.stack.trans rframe.regs.stack)
    (rsecond.regs.scalar.trans rframe.regs.scalar) (rframe.trans rsecond).outside).1
  let i : Fin 256 := ⟨n, left.bound⟩
  have lIndex := lu.counter.trans (lr.counter.trans left.index)
  have rIndex := ru.counter.trans (rr.counter.trans right.index)
  have selectTrace := selection_trace_public lw rwork lScalar rScalar i lu.pc ru.pc lIndex rIndex
    afterAdd.stack.symm afterAdd.scalar.symm
  have lst := (select_round lw lScalar i lu.pc lIndex).2.frame
  have rst := (select_round rwork rScalar i ru.pc rIndex).2.frame
  refine ⟨?_, ⟨rst.stack.trans (afterAdd.stack.trans lst.stack.symm),
    rst.scalar.trans (afterAdd.scalar.trans lst.scalar.symm),
    rst.output.trans (afterAdd.output.trans lst.output.symm), rst.pool.trans (afterAdd.pool.trans lst.pool.symm)⟩⟩
  rw [Child.public_head .double (left.pc.trans right.pc.symm), doubleTrace,
    Child.public_head .add (lr.pc.trans rr.pc.symm), addTrace, selectTrace]

theorem Rounds.public {base : Addr} {s t a b : CPU} {n : Nat} {x y : List (List Access)}
    (left : Rounds base s a n x) (right : Rounds base t b n y) (same : RegisterFrame s t) :
    x = y ∧ RegisterFrame a b := by
  induction left generalizing t b y with
  | complete => cases right; exact ⟨rfl, same⟩
  | next current rest ih =>
    cases right with
    | next other tail =>
      obtain ⟨first, nearby⟩ := current.public other same
      obtain ⟨second, final⟩ := ih tail nearby
      exact ⟨congrArg₂ List.append first second, final⟩

end Crypto.Secp256k1.PointMul.RISCV64

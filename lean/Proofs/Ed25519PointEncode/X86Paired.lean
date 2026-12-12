import Proofs.Ed25519PointEncode.X86WrapperPaired

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)

set_option maxRecDepth 12000 in
theorem powerPaired {base : Val} {c d : Call base} (same : SamePublic c.toInvocation d.toInvocation) :
    ∃ p q events, PowerStage c.toInvocation c.powerAlignment p events ∧
      PowerStage d.toInvocation d.powerAlignment q events := by
  have publicPower : (powerCaller c.toInvocation c.powerAlignment).PubliclyAgrees
      (powerCaller d.toInvocation d.powerAlignment) := by
    constructor
    · exact (powerEntry_sp c.toInvocation).trans
        ((congrArg (· - 160#64) same.stack).trans (powerEntry_sp d.toInvocation).symm)
    · exact (powerEntry_source c.toInvocation).trans
        ((congrArg (· + 64#64) same.input).trans (powerEntry_source d.toInvocation).symm)
    · exact (powerEntry_exponent c.toInvocation).trans (powerEntry_exponent d.toInvocation).symm
    · exact (powerEntry_output c.toInvocation).trans
        ((congrArg (· - 152#64) same.stack).trans (powerEntry_output d.toInvocation).symm)
    · exact (powerReturnWord c.toInvocation).trans (powerReturnWord d.toInvocation).symm
    · exact (powerExponentValue c.toInvocation).trans (powerExponentValue d.toInvocation).symm
  obtain ⟨events, count, left, right⟩ :=
    Crypto.Ed25519.FePow.X86_64.serial_paired publicPower.clipped
  exact ⟨_, _, events, chosenPower c.toInvocation c.powerAlignment count left
      (Crypto.Ed25519.FePow.X86_64.run_serial (powerCaller c.toInvocation c.powerAlignment).clipped),
    chosenPower d.toInvocation d.powerAlignment count right
      (Crypto.Ed25519.FePow.X86_64.run_serial (powerCaller d.toInvocation d.powerAlignment).clipped)⟩

theorem multiplyPaired {base : Val} {c d : Call base} {s t : Cpu} (x : Bool)
    (same : SamePublic c.toInvocation d.toInvocation)
    (a : FieldTail c.toInvocation (multiplyStage x) s) (b : FieldTail d.toInvocation (multiplyStage x) t) :
    publicEvents Crypto.Ed25519.FeMul.X86_64.program ((multiplyStage x).called s) =
    publicEvents Crypto.Ed25519.FeMul.X86_64.program ((multiplyStage x).called t) := by
  let ca := multiplyCaller c.powerAlignment x a
  let cb := multiplyCaller d.powerAlignment x b
  have regs := callSites a b same
  have p := a.calledView
  have q := b.calledView
  have agree : Crypto.X25519.Mul.X86_64.SamePublic ca.cpu cb.cpu := by
    refine ⟨p.pc.trans q.pc.symm, p.stack.trans ((congrArg (· - 8#64) regs.2.1).trans q.stack.symm),
      ?_, ?_, ?_⟩
    · change ((multiplyStage x).called s).regs.get .rsi = ((multiplyStage x).called t).regs.get .rsi
      rw [p.right, q.right]
      cases x <;> simp [multiplyStage, FieldStage.right, regs.2.1]
    · cases x
      · exact (p.destinationY rfl).trans ((congrArg (· + 64#64) regs.2.1).trans (q.destinationY rfl).symm)
      · exact (p.destinationX rfl).trans ((congrArg (· + 32#64) regs.2.1).trans (q.destinationX rfl).symm)
    · change ((multiplyStage x).called s).regs.get .rdi = ((multiplyStage x).called t).regs.get .rdi
      rw [p.left, q.left]
      cases x <;> simp [multiplyStage, FieldStage.left, regs.2.2]
  exact Crypto.Ed25519.FeMul.X86_64.serial_public_ed agree ca.live cb.live
    ca.actualLeft ca.actualRight cb.actualLeft cb.actualRight

theorem freezePaired {base : Val} {c d : Invocation base} {s t : Cpu} {a b e f : List Event}
    (x : Bool) (same : SamePublic c d)
    (p : FieldTail c (freezeStage x) s) (q : FieldTail d (freezeStage x) t)
    (u : Crypto.Ed25519.Freeze.X86_64.Path (base := freezeBase base) (authority := c.auth) ((freezeStage x).called s) a b)
    (v : Crypto.Ed25519.Freeze.X86_64.Path (base := freezeBase base) (authority := d.auth) ((freezeStage x).called t) f e) :
    a ++ b = f ++ e := by
  have regs := callSites p q same
  have lhs := p.calledView
  have rhs := q.calledView
  apply Crypto.Ed25519.Freeze.X86_64.public_trace u v lhs.live rhs.live
  refine ⟨lhs.pc.trans rhs.pc.symm, ?_, ?_, lhs.stack.trans ((congrArg (· - 8#64) regs.2.1).trans rhs.stack.symm)⟩
  · intro _
    change ((freezeStage x).called s).regs.get .rdi = ((freezeStage x).called t).regs.get .rdi
    rw [lhs.left, rhs.left]
    cases x <;> simp [freezeStage, FieldStage.left, regs.2.1]
  · change ((freezeStage x).called s).regs.get .rsi = ((freezeStage x).called t).regs.get .rsi
    rw [lhs.right, rhs.right]
    cases x <;> simp [freezeStage, FieldStage.right, regs.2.1]

set_option maxRecDepth 12000 in
theorem serialPairedBounded {base : Val} {c d : Call base} (same : SamePublic c.toInvocation d.toInvocation) :
    ∃ outC outD events, NativePath base c.borrowed c.cpu events outC ∧ NativePath base d.borrowed d.cpu events outD ∧
      events.length ≤ instructionBound ∧ EncoderResult c.toInvocation outC ∧ EncoderResult d.toInvocation outD := by
  obtain ⟨p, q, pe, cp, dp⟩ := powerPaired same
  obtain ⟨outC, ec, runC, bound, resultC, s, x, y, fx, xe, ye, fxe, fye, tailC, left, eqC⟩ :=
    chosenEncoder c.toInvocation c.powerAlignment cp
  obtain ⟨outD, ed, runD, _, resultD, t, u, v, gx, ue, ve, gxe, gye, tailD, right, eqD⟩ :=
    chosenEncoder d.toInvocation d.powerAlignment dp
  obtain ⟨_, _, freezeXc, e1⟩ := left.freezeX
  obtain ⟨_, _, freezeXd, e2⟩ := right.freezeX
  obtain ⟨_, _, freezeYc, e3⟩ := left.freezeY
  obtain ⟨_, _, freezeYd, e4⟩ := right.freezeY
  obtain ⟨packing, returning⟩ := finishPaired tailC tailD same
  have equal : ec = ed := by
    rw [eqC, eqD, prefixPaired same, packing, returning]
    unfold fieldEvents
    rw [dispatchPaired left.first right.first same, dispatchPaired left.second right.second same,
      dispatchPaired left.third right.third same, dispatchPaired left.fourth right.fourth same,
      left.multiplyX, right.multiplyX, left.multiplyY, right.multiplyY,
      multiplyPaired true same left.first right.first,
      multiplyPaired false same left.second right.second,
      e1, e2, e3, e4,
      freezePaired true same left.third right.third freezeXc freezeXd,
      freezePaired false same left.fourth right.fourth freezeYc freezeYd]
  exact ⟨outC, outD, ec, runC, equal.symm ▸ runD, bound, resultC, resultD⟩

theorem serialPairedResult {base : Val} {c d : Call base} (same : SamePublic c.toInvocation d.toInvocation) :
    ∃ outC outD events, NativePath base c.borrowed c.cpu events outC ∧ NativePath base d.borrowed d.cpu events outD ∧
      EncoderResult c.toInvocation outC ∧ EncoderResult d.toInvocation outD := by
  obtain ⟨u, v, events, left, right, _, resultC, resultD⟩ := serialPairedBounded same
  exact ⟨u, v, events, left, right, resultC, resultD⟩

theorem serialPaired {base : Val} {c d : Call base} (same : SamePublic c.toInvocation d.toInvocation) :
    ∃ outC outD events, NativePath base c.borrowed c.cpu events outC ∧ NativePath base d.borrowed d.cpu events outD := by
  obtain ⟨u, v, events, left, right, _, _⟩ := serialPairedResult same
  exact ⟨u, v, events, left, right⟩

theorem actualPaired {base : Val} {c d : Call base} (same : SamePublic c.toInvocation d.toInvocation)
    (ec : c.Environment) (ed : d.Environment) :
    ∃ outC outD events, ScheduledPath base c.auth ec 0 c.cpu events outC ∧
      ScheduledPath base d.auth ed 0 d.cpu events outD := by
  obtain ⟨u, v, events, left, right⟩ := serialPaired same
  obtain ⟨mu, lu, _⟩ := left.scheduled c.toInvocation ec 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  obtain ⟨mv, lv, _⟩ := right.scheduled d.toInvocation ed 0 d.cpu.mem (KeepsBorrowed.refl _ _)
  have sameC : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  have sameD : ({d.cpu with mem := d.cpu.mem} : Cpu) = d.cpu := by cases d.cpu; rfl
  have actualC : ScheduledPath base c.borrowed ec 0 {c.cpu with mem := c.cpu.mem} events
      {u with mem := mu} := lu
  have actualD : ScheduledPath base d.borrowed ed 0 {d.cpu with mem := d.cpu.mem} events
      {v with mem := mv} := lv
  rw [sameC] at actualC
  rw [sameD] at actualD
  exact ⟨_, _, events, c.ambientSchedule actualC, d.ambientSchedule actualD⟩

end Crypto.Ed25519.PointEncode.X86_64

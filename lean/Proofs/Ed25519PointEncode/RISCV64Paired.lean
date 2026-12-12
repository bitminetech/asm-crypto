import Proofs.Ed25519PointEncode.RISCV64Ambient
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePoly_eq scalarReturn_observedPublic)

structure SamePublic {base : Addr} (c d : Invocation base) : Prop where
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  input : c.cpu.reg 10#5 = d.cpu.reg 10#5
  output : c.cpu.reg 11#5 = d.cpu.reg 11#5
  returnAddress : c.cpu.reg 1#5 = d.cpu.reg 1#5

private theorem observed {code : List Op} {regs : List Reg} {s t : CPU}
    (ready : PublicFlow regs s t) (someFlow : (publicPath code regs).isSome = true) :
    observePolyCode code s = observePolyCode code t := by
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp someFlow
  rw [observePoly_eq, observePoly_eq]
  exact (public_path flow ready).1

private def entryRegisters : List Reg := [0, 2, 10, 11]
private def savedRegisters := (publicPath encodeEntryCode entryRegisters).getD []

theorem prefixPaired {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    observePolyCode encodeEntryCode c.cpu ++ observePolyCode encodePowerCall (saved c.cpu) =
    observePolyCode encodeEntryCode d.cpu ++ observePolyCode encodePowerCall (saved d.cpu) := by
  have initial : PublicFlow entryRegisters c.cpu d.cpu := by
    refine ⟨c.entry.trans d.entry.symm, ?_⟩
    intro r h
    simp only [entryRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact same.stack
    · exact same.input
    · exact same.output
  obtain ⟨head, before⟩ := public_path
    (show publicPath encodeEntryCode entryRegisters = some savedRegisters by decide +kernel) initial
  have first := (observePoly_eq encodeEntryCode c.cpu).trans (head.trans (observePoly_eq encodeEntryCode d.cpu).symm)
  have second : observePolyCode encodePowerCall (saved c.cpu) =
      observePolyCode encodePowerCall (saved d.cpu) := observed before (by decide +kernel)
  rw [first, second]

set_option maxHeartbeats 2000000 in
theorem powerPaired {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    Crypto.Ed25519.FePow.RISCV64.completeEvents (powerCaller c).clipped 255 =
      Crypto.Ed25519.FePow.RISCV64.completeEvents (powerCaller d).clipped 255 := by
  apply Crypto.Ed25519.FePow.RISCV64.events_paired (n := 255) ?_ (by decide)
  apply Crypto.Ed25519.FePow.RISCV64.paired_clipped
  let a := powerArguments (saved c.cpu)
  let b := powerArguments (saved d.cpu)
  have exponent (v : Invocation base) : Crypto.Ed25519.FePow.RISCV64.fieldAt (powerEntry v.cpu)
      ((powerEntry v.cpu).reg 11#5) = inverseExponent := by
    change Crypto.Ed25519.FePow.RISCV64.fieldAt (powerEntry v.cpu)
      (Crypto.Ed25519.FePow.RISCV64.exponentRegion (powerEntry v.cpu)).base = _
    rw [powerExponentIdentity v]
    unfold Crypto.Ed25519.FePow.RISCV64.fieldAt
    rw [powerExponentWords v, v.literal]
  have src : (powerEntry c.cpu).reg 10#5 = (powerEntry d.cpu).reg 10#5 :=
    a.source.trans ((congrArg (· + 64#64)
      (((saved_effect c.cpu).2.2.2).trans (same.input.trans ((saved_effect d.cpu).2.2.2).symm))).trans b.source.symm)
  have constAddr (v : Invocation base) : (powerEntry v.cpu).reg 11#5 = (exponentRegion base).base :=
    congrArg Crypto.Baseline.Region.base (powerExponentIdentity v)
  have output (v : Invocation base) : (powerEntry v.cpu).reg 12#5 = v.cpu.reg 2#5 - 208#64 :=
    (powerArguments (saved v.cpu)).inverse.trans (saved_effect v.cpu).2.1
  exact ⟨(powerEntryStack c.cpu).trans ((congrArg (· - 208#64) same.stack).trans (powerEntryStack d.cpu).symm),
    src, (constAddr c).trans (constAddr d).symm,
    (output c).trans ((congrArg (· - 208#64) same.stack).trans (output d).symm),
    (powerEntryLink c).trans (powerEntryLink d).symm, (exponent c).trans (exponent d).symm⟩

private theorem sameSub {u v : CPU} (pc : u.pc = v.pc) (stack : u.reg 2#5 = v.reg 2#5) :
    PublicFlow [0, 2] u v := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
  · exact stack

private theorem callSites {base : Addr} {c d : Invocation base} {stage : FieldStage} {u v : CPU}
    (a : FieldTail c stage u) (b : FieldTail d stage v) (same : SamePublic c d) :
    u.pc = v.pc ∧ u.reg 2#5 = v.reg 2#5 ∧ u.reg 9#5 = v.reg 9#5 :=
  ⟨a.pc.trans b.pc.symm, a.stack.trans ((congrArg (· - 208#64) same.stack).trans b.stack.symm),
    a.point.trans (same.input.trans b.point.symm)⟩

theorem dispatchPaired {base : Addr} {c d : Invocation base} {stage : FieldStage} {u v : CPU}
    (a : FieldTail c stage u) (b : FieldTail d stage v) (same : SamePublic c d) :
    observePolyCode stage.code u = observePolyCode stage.code v := by
  have coords := callSites a b same
  have exposed : PublicFlow [0, 2, 9] u v := by
    refine ⟨coords.1, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact coords.2.1
    · exact coords.2.2
  apply observed exposed
  cases stage <;> decide +kernel

theorem multiplyPaired {base : Addr} {c d : Invocation base} {u v t w : CPU}
    {es fs : List (List Access)} (x : Bool) (same : SamePublic c d)
    (a : FieldTail c (multiplyStage x) u) (b : FieldTail d (multiplyStage x) v)
    (one : Replay Crypto.Ed25519.FeMul.RISCV64.instructions (multiplyBase base)
      (execute (multiplyStage x).code u) Crypto.Ed25519.FeMul.RISCV64.program es t)
    (two : Replay Crypto.Ed25519.FeMul.RISCV64.instructions (multiplyBase base)
      (execute (multiplyStage x).code v) Crypto.Ed25519.FeMul.RISCV64.program fs w) : es = fs := by
  have coords := callSites a b same
  have e := (multiplyStage x).argumentEffect u
  have f := (multiplyStage x).argumentEffect v
  apply Crypto.Ed25519.FeMul.RISCV64.public_trace one two
  refine ⟨a.enterPC.trans b.enterPC.symm, ?_⟩
  intro r h
  simp only [Crypto.Ed25519.FeMul.RISCV64.publicRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
  · exact e.stack.trans (coords.2.1.trans f.stack.symm)
  · change (execute (multiplyStage x).code u).reg 10#5 = (execute (multiplyStage x).code v).reg 10#5
    rw [e.left, f.left]
    cases x <;> simp [multiplyStage, FieldStage.left, coords.2.2]
  · change (execute (multiplyStage x).code u).reg 11#5 = (execute (multiplyStage x).code v).reg 11#5
    rw [e.right, f.right]
    cases x <;> simp [multiplyStage, FieldStage.right, coords.2.1]
  · cases x
    · exact (e.destinationY rfl).trans ((congrArg (· + 64#64) coords.2.1).trans (f.destinationY rfl).symm)
    · exact (e.destinationX rfl).trans ((congrArg (· + 32#64) coords.2.1).trans (f.destinationX rfl).symm)
  · exact a.enterLink.trans b.enterLink.symm

theorem freezePaired {base : Addr} {c d : Invocation base} {u v : CPU}
    {es fs gs hs : List (List Access)} (x : Bool) (same : SamePublic c d)
    (a : FieldTail c (freezeStage x) u) (b : FieldTail d (freezeStage x) v)
    (one : Crypto.Ed25519.Freeze.RISCV64.Path (freezeBase base) (execute (freezeStage x).code u) es fs)
    (two : Crypto.Ed25519.Freeze.RISCV64.Path (freezeBase base) (execute (freezeStage x).code v) gs hs) :
    es ++ fs = gs ++ hs := by
  have coords := callSites a b same
  have e := (freezeStage x).argumentEffect u
  have f := (freezeStage x).argumentEffect v
  apply Crypto.Ed25519.Freeze.RISCV64.path_public one two
  refine ⟨a.enterPC.trans b.enterPC.symm, a.enterLink.trans b.enterLink.symm,
    e.stack.trans (coords.2.1.trans f.stack.symm), ?_, ?_⟩
  · change (execute (freezeStage x).code u).reg 11#5 = (execute (freezeStage x).code v).reg 11#5
    rw [e.right, f.right]
    cases x <;> simp [freezeStage, FieldStage.right, coords.2.1]
  · change (execute (freezeStage x).code u).reg 10#5 = (execute (freezeStage x).code v).reg 10#5
    rw [e.left, f.left]
    cases x <;> simp [freezeStage, FieldStage.left, coords.2.1]

theorem finishPaired {base : Addr} {c d : Invocation base} {u v : CPU}
    (a : FinishTail c u) (b : FinishTail d v) (same : SamePublic c d) :
    observePolyCode encodeFinishCode u = observePolyCode encodeFinishCode v ∧
      observePolyCode encodeReturnCode (encodedPointStored u) = observePolyCode encodeReturnCode (encodedPointStored v) := by
  have pc := a.pc.trans b.pc.symm
  have stack := a.stack.trans ((congrArg (· - 208#64) same.stack).trans b.stack.symm)
  have target := a.destination.trans (same.output.trans b.destination.symm)
  have finish : PublicFlow [0, 2, 8] u v := by
    refine ⟨pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact stack
    · exact target
  have sx := (finishRegisters u (a.separation c.stack.ram.noWrap c.outputRAM.noWrap)).2.1
  have sy := (finishRegisters v (b.separation d.stack.ram.noWrap d.outputRAM.noWrap)).2.1
  have endPc := (finishPC u).trans ((congrArg (· + 38#64) pc).trans (finishPC v).symm)
  refine ⟨observed finish (by decide +kernel), ?_⟩
  rw [show encodeReturnCode = encodeReturnCode.dropLast ++ [scalar .ret 2] by decide +kernel]
  exact scalarReturn_observedPublic (sameSub endPc (sx.trans (stack.trans sy.symm))) (by decide +kernel)

set_option maxRecDepth 12000 in
theorem serialPairedResult {base : Addr} {c d : Call base} (same : SamePublic c.toInvocation d.toInvocation) :
    ∃ outC outD events, BorrowedSailTrace (borrow base c.toInvocation.cpu).protected c.toInvocation.cpu events outC ∧
      BorrowedSailTrace (borrow base d.toInvocation.cpu).protected d.toInvocation.cpu events outD ∧
      events.length ≤ instructionBound ∧ EncoderResult c.toInvocation outC ∧ EncoderResult d.toInvocation outD := by
  obtain ⟨outC, ec, runC, boundC, resultC, s, p, x, y, fx, pe, xe, ye, fxe, fye, tailC, left, eqC⟩ :=
    serialEncoder c.toInvocation c.addressAlignment
  obtain ⟨outD, ed, runD, _, resultD, t, q, u, v, gx, qe, ue, ve, gxe, gye, tailD, right, eqD⟩ :=
    serialEncoder d.toInvocation d.addressAlignment
  obtain ⟨_, mulXc⟩ := left.multiplyX
  obtain ⟨_, mulXd⟩ := right.multiplyX
  obtain ⟨_, mulYc⟩ := left.multiplyY
  obtain ⟨_, mulYd⟩ := right.multiplyY
  obtain ⟨_, _, freezeXc, e1⟩ := left.freezeX
  obtain ⟨_, _, freezeXd, e2⟩ := right.freezeX
  obtain ⟨_, _, freezeYc, e3⟩ := left.freezeY
  obtain ⟨_, _, freezeYd, e4⟩ := right.freezeY
  obtain ⟨packing, returning⟩ := finishPaired tailC tailD same
  have equal : ec = ed := by
    rw [eqC, eqD, prefixPaired same, packing, returning]
    unfold fieldEvents
    rw [left.power, right.power, powerPaired same,
      dispatchPaired left.first right.first same, dispatchPaired left.second right.second same,
      dispatchPaired left.third right.third same, dispatchPaired left.fourth right.fourth same,
      multiplyPaired true same left.first right.first mulXc mulXd,
      multiplyPaired false same left.second right.second mulYc mulYd,
      e1, e2, e3, e4,
      freezePaired true same left.third right.third freezeXc freezeXd,
      freezePaired false same left.fourth right.fourth freezeYc freezeYd]
  exact ⟨outC, outD, ec, runC, equal.symm ▸ runD, boundC, resultC, resultD⟩

theorem serialPaired {base : Addr} {c d : Call base} (same : SamePublic c.toInvocation d.toInvocation) :
    ∃ outC outD events, BorrowedSailTrace (borrow base c.toInvocation.cpu).protected c.toInvocation.cpu events outC ∧
      BorrowedSailTrace (borrow base d.toInvocation.cpu).protected d.toInvocation.cpu events outD := by
  obtain ⟨outC, outD, events, left, right, _, _, _⟩ := serialPairedResult same
  exact ⟨outC, outD, events, left, right⟩

theorem actualPaired {base : Addr} {c d : Call base} (same : SamePublic c.toInvocation d.toInvocation)
    (ec : c.Environment) (ed : d.Environment) :
    ∃ outC outD events, Scheduled c ec events outC ∧ Scheduled d ed events outD := by
  obtain ⟨_, _, events, left, right⟩ := serialPaired same
  obtain ⟨_, left, _, _⟩ := c.restore left
  obtain ⟨_, right, _, _⟩ := d.restore right
  obtain ⟨m, u, lu, gu, _, su⟩ := left.schedule ec.schedule 0 c.cpu (BorrowAgreement.refl _ _) ec.machine ec.board ec.initial
  obtain ⟨n, v, lv, gv, _, sv⟩ := right.schedule ed.schedule 0 d.cpu (BorrowAgreement.refl _ _) ed.machine ed.board ed.initial
  exact ⟨u, v, events, ⟨m, lu, gu, su⟩, ⟨n, lv, gv, sv⟩⟩

end Crypto.Ed25519.PointEncode.RISCV64

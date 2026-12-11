import Proofs.Ed25519PointAdd.X86Result
import Proofs.Ed25519PointEncode.X86WrapperPaired

namespace Crypto.Ed25519.PointAdd.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Block.X86_64 (blockObservation seedCall seedCallAccess)
open Crypto.Ed25519.PointEncode.X86_64 (blockObservation_eq_scalar encoderMov)
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode callerEnter_tracePublic callerReturn_tracePublic
  snapshotWords_tracePublic snapshotWords)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

structure SamePublic {base : Val} (c d : Invocation base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  input : (inputRegion c.cpu).base = (inputRegion d.cpu).base
  right : (rightRegion c.cpu).base = (rightRegion d.cpu).base
  output : (outputRegion c.cpu).base = (outputRegion d.cpu).base
  returnAddress : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) =
    d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

private theorem observationsAppend (a b : List Instr) (s : Cpu) :
    observeScalarCode (a ++ b) s = observeScalarCode a s ++ observeScalarCode b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append, observeScalarCode, run, ih, List.foldl_cons]

theorem capturePublic {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    blockObservation saveCode c.cpu ++ blockObservation pointerCode (saved c.cpu) =
      blockObservation saveCode d.cpu ++ blockObservation pointerCode (saved d.cpu) := by
  have head : blockObservation saveCode c.cpu = blockObservation saveCode d.cpu := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 584#64 7 (c.entry.trans d.entry.symm) same.stack c.live d.live
  rw [head, blockObservation_eq_scalar pointerCode, blockObservation_eq_scalar pointerCode]
  have a := pointersLayout c
  have b := pointersLayout d
  have sp := a.2.2.1.trans ((congrArg (· - 632#64) same.stack).trans b.2.2.1.symm)
  have left := snapshotWords_tracePublic (s := pointersSet c.cpu) (t := pointersSet d.cpu) .rdi 0 (by decide)
    (a.1.trans b.1.symm) sp
    ((a.2.2.2.2.2 false).trans (same.input.trans (b.2.2.2.2.2 false).symm)) a.2.1 b.2.1 16
  let l := (leftGrant c).2
  let r := (leftGrant d).2
  have last := snapshotWords_tracePublic (s := copiedLeft c.cpu) (t := copiedLeft d.cpu) .rsi 128 (by decide)
    left.2.1 (l.stack.trans (sp.trans r.stack.symm))
    ((rightSource c).trans (same.right.trans (rightSource d).symm)) l.running r.running 16
  have pca := (saved_layout c).1
  have pcb := (saved_layout d).1
  change _ ++ ((_, _, _) :: observeScalarCode (snapshotWords .rdi 0 16 ++ snapshotWords .rsi 128 16) (pointersSet c.cpu)) =
    _ ++ ((_, _, _) :: observeScalarCode (snapshotWords .rdi 0 16 ++ snapshotWords .rsi 128 16) (pointersSet d.cpu))
  have tail : observeScalarCode (snapshotWords .rsi 128 16)
      (run (snapshotWords .rdi 0 16) (pointersSet c.cpu)) =
    observeScalarCode (snapshotWords .rsi 128 16)
      (run (snapshotWords .rdi 0 16) (pointersSet d.cpu)) := last.1
  rw [pca, pcb, observationsAppend, observationsAppend, left.1, tail]
  rfl

def pureEvents : List Instr → Val → List Event
  | [], _ => []
  | i :: rest, pc => (pc, i, []) :: pureEvents rest (pc + BitVec.ofNat 64 i.len)

theorem argsObserved (i : Cursor) (s : Cpu) (live : s.ms = none) :
    blockObservation (argumentCode i) s = pureEvents (argumentCode i) s.rip := by
  fin_cases i <;> simp (config := {decide := true}) [argumentCode, setup, stage, stages, pureEvents,
    blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Ea.addr, Ea.offset]

def dispatchEvents (i : Cursor) (s : Cpu) :=
  blockObservation (argumentCode i) s ++
    [((run (argumentCode i) s).rip, seedCall (displacement i), seedCallAccess (run (argumentCode i) s))]

theorem publicStage {base : Val} {c d : Invocation base} {s t : Cpu} (same : SamePublic c d)
    (i : Cursor) (a : StageBoundary c s i) (b : StageBoundary d t i) :
    dispatchEvents i s = dispatchEvents i t ∧
      Crypto.X25519.Mul.X86_64.SamePublic (called i s) (called i t) := by
  have pc := a.pc.trans b.pc.symm
  have sp := a.stack.trans ((congrArg (· - 632#64) same.stack).trans b.stack.symm)
  have dst := a.out.trans (same.output.trans b.out.symm)
  have address (slot : Slot) : slotAddress base s slot = slotAddress base t slot := by
    cases slot <;> simp only [slotAddress, sp, dst]
  have left := a.callEffect
  have right := b.callEffect
  refine ⟨?_, ⟨left.pc.trans right.pc.symm, by rw [left.stack, right.stack, sp],
    left.right.trans ((address _).trans right.right.symm),
    left.destination.trans ((address _).trans right.destination.symm),
    left.left.trans ((address _).trans right.left.symm)⟩⟩
  unfold dispatchEvents
  rw [argsObserved _ _ a.live, argsObserved _ _ b.live, pc, argumentPC i a.pc a.live,
    argumentPC i b.pc b.live, seedCallAccess, seedCallAccess, (arguments i s a.pc a.live).stack,
    (arguments i t b.pc b.live).stack, sp]

theorem childPublic {base : Val} {c d : Invocation base} {s t outS outT : Cpu} {i : Cursor}
    (ha : StageBoundary c s i) (hb : StageBoundary d t i)
    (a : ChildTrace c s outS i) (b : ChildTrace d t outT i)
    (same : Crypto.X25519.Mul.X86_64.SamePublic (called i s) (called i t)) :
    a.events = b.events := by
  have left := a.replay
  have right := b.replay
  cases op : (stage i).operation <;> rw [op] at left right
  · let x := mulCall ha op
    let y := mulCall hb op
    have pair := Crypto.Ed25519.FeMul.X86_64.serial_public_ed same x.live y.live
      x.actualLeft x.actualRight y.actualLeft y.actualRight
    exact (Crypto.Ed25519.FeMul.X86_64.Standard.observes left).trans
      (pair.trans (Crypto.Ed25519.FeMul.X86_64.Standard.observes right).symm)
  · exact Crypto.Ed25519.Add.X86_64.public_trace left right ⟨same.pc, same.dest, same.left, same.right, same.stack⟩
  · exact Crypto.Ed25519.Sub.X86_64.public_trace left right ⟨same.pc, same.dest, same.left, same.right, same.stack⟩

structure TraceProgress {base : Val} (c : Invocation base) (n : Nat) (s : Cpu) (events : List Event) : Prop where
  index : AtIndex c (boundaryOffset n) s
  saved : ∀ p, (saveArea c.cpu).Contains p → s.mem.read p = (saved c.cpu).mem.read p
  status : 0 < n → s.regs.get .rax = 0
  path : NativePath base c.auth c.cpu events s

theorem pairedPrefix {base : Val} {c d : Invocation base} (same : SamePublic c d)
    (grantC : ScopedAuthority (borrow base c.cpu) c.auth) (grantD : ScopedAuthority (borrow base d.cpu) d.auth)
    (n : Nat) (within : n ≤ 18) :
    ∃ s t events, TraceProgress c n s events ∧ TraceProgress d n t events := by
  induction n with
  | zero =>
    obtain ⟨a, pa, _, ea, ha⟩ := capturePath c grantC
    obtain ⟨b, pb, _, eb, hb⟩ := capturePath d grantD
    have e : a = b := ha.trans ((capturePublic same).trans hb.symm)
    exact ⟨_, _, a, ⟨ea, snapshotKeepsSave c, fun h => (by omega : False).elim, pa⟩,
      ⟨eb, snapshotKeepsSave d, fun h => (by omega : False).elim, e.symm ▸ pb⟩⟩
  | succ n ih =>
    obtain ⟨s, t, head, pa, pb⟩ := ih (by omega)
    let i : Cursor := ⟨n, by omega⟩
    obtain ⟨s', a, ea', ea, sa, _, fa⟩ := nextStage i pa.index grantC
    obtain ⟨t', b, eb', eb, sb, _, fb⟩ := nextStage i pb.index grantD
    have common := publicStage same i pa.index pb.index
    have dispatch : ea = eb := fa.trans (common.1.trans fb.symm)
    have child := childPublic pa.index pb.index a b common.2
    rw [← dispatch, ← child] at sb
    exact ⟨s', t', _, ⟨ea', fun p held => (a.keepsSave pa.index p held).trans (pa.saved p held),
      fun _ => a.status, pa.path.append sa⟩,
      ⟨eb', fun p held => (b.keepsSave pb.index p held).trans (pb.saved p held),
        fun _ => b.status, pb.path.append sb⟩⟩

theorem serialPaired {base : Val} {c d : Invocation base} (same : SamePublic c d)
    (grantC : ScopedAuthority (borrow base c.cpu) c.auth) (grantD : ScopedAuthority (borrow base d.cpu) d.auth) :
    ∃ outC outD events, NativePath base c.auth c.cpu events outC ∧ NativePath base d.auth d.cpu events outD := by
  obtain ⟨s, t, events, a, b⟩ := pairedPrefix same grantC grantD 18 (by decide)
  have ta := returnTailOf a.index a.saved (a.status (by decide)) a.path grantC
  have tb := returnTailOf b.index b.saved (b.status (by decide)) b.path grantD
  obtain ⟨e, pa, _, ea⟩ := returnTrace ta
  obtain ⟨f, pb, _, eb⟩ := returnTrace tb
  have pc := ta.pc.trans tb.pc.symm
  have sp := ta.stack.trans ((congrArg (· - 632#64) same.stack).trans tb.stack.symm)
  have last : e = f := ea.trans ((callerReturn_tracePublic 584#64 7 pc sp ta.live tb.live).trans eb.symm)
  exact ⟨_, _, _, a.path.append pa, b.path.append (last.symm ▸ pb)⟩

#print axioms serialPaired
end Crypto.Ed25519.PointAdd.X86_64

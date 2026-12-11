import Proofs.BlsFp12Conjugate.ARMPath
import Proofs.BlsG1Neg.ARM64CopyTrace
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay run_append addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events restore_code_events
  frameEnterEvents frameReturnEvents enter_code enteredState frameMem restoreCode writeWords_canRead writeWords_canWrite)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)

private theorem observes {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Replay image s code seen out) : seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

private def noAccess (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private def setupEvents (pc sp : Word) : List InstructionObservation :=
  [noAccess pc sp, noAccess (pc + 4#64) sp, noAccess (pc + 8#64) sp, noAccess (pc + 12#64) sp]

private def argsEvents (pc sp : Word) : List InstructionObservation :=
  [noAccess pc sp, noAccess (pc + 4#64) sp]

private theorem setup_events (s : Arm64.State) :
    decodedEvents [move .x19 .x1, move .x20 .x0, addImm .x11 .x20 0, addImm .x12 .x19 0] s =
      setupEvents s.pc s.sp := by
  simp (config := {decide := true}) [setupEvents, noAccess, decodedEvents, instructionObservation, dataAccesses,
    move, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    BitVec.add_assoc]

private theorem args_events (s : Arm64.State) : decodedEvents highArgs s = argsEvents s.pc s.sp := by
  simp (config := {decide := true}) [highArgs, argsEvents, noAccess, decodedEvents, instructionObservation,
    dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem wrapper_setup {base : Word} (c : Invocation base) :
    decodedEvents prepare c.cpu = frameEnterEvents base c.cpu.sp 96#64 ++
      setupEvents (base + 28#64) (stackBase c.cpu) := by
  rw [prepare, decodedEvents_append, save_code_events _ _ c.stackAligned c.frameAligned c.writes_frame,
    enter_code _ _ c.stackAligned c.frameAligned c.writes_frame, setup_events, c.pc]
  have pc : (enteredState c.cpu 96#64).pc = base + 28#64 :=
    congrArg (· + 28#64) c.pc
  have sp : (enteredState c.cpu 96#64).sp = stackBase c.cpu := rfl
  rw [pc, sp]

private theorem copy_shape : copy = Crypto.BlsG1Neg.ARM64.pairCode 18 := by decide +kernel

private def prefixEvents (base sp src dst : Word) : List InstructionObservation :=
  frameEnterEvents base sp 96#64 ++ setupEvents (base + 28#64) (sp - 96#64) ++
    Crypto.BlsG1Neg.ARM64.pairEventsSeries 18 (base + 44#64) (sp - 96#64) src dst ++
    argsEvents (base + 188#64) (sp - 96#64)

section
attribute [local irreducible] runDecoded

set_option maxRecDepth 14000 in
private theorem prefix_events {base : Word} (c : Invocation base) :
    decodedEvents beforeCall c.cpu = prefixEvents base c.cpu.sp (sourceAddr c.cpu) (targetAddr c.cpu) := by
  let start := runDecoded prepare c.cpu
  let copied := runDecoded copy start
  have entered : Entered c.cpu start := enter_effect c.cpu c.stackAligned c.frameAligned c.writes_frame
  have permits : Crypto.BlsG1Neg.ARM64.WordGrants start.mem (start.readReg64 .x11) (start.readReg64 .x12) 36 := by
    intro i inside
    change start.mem.canRead (pairSource start + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      start.mem.canWrite (pairTarget start + BitVec.ofNat 64 (8 * i)) 8 = true
    rw [entered.memory, entered.source, entered.target]
    exact ⟨writeWords_canRead _ _ _ _ _ _ (c.reads_low ⟨i, inside⟩),
      by rw [frameMem, writeWords_canWrite]; exact c.writes_low ⟨i, inside⟩⟩
  have copyTrace := Crypto.BlsG1Neg.ARM64.series_events 18 start permits
  rw [← copy_shape] at copyTrace
  have copyEffects : Copied start copied 18 := copy_prefix start
    (by rw [entered.target]; exact low_valid c.targetValid)
    (by rw [entered.source]; exact low_valid c.sourceValid)
    (by
      rw [entered.target, entered.source]
      rcases c.shares with same | apart
      · exact Or.inl same
      · exact Or.inr fun addr both => apart addr ⟨held_low both.1, held_low both.2⟩)
    (fun i => (permits _ i.isLt).1) (fun i => (permits _ i.isLt).2) 18 (by decide)
  have startPc : start.pc = base + 44#64 := entered.cursor.trans (congrArg (· + 44#64) c.pc)
  change decodedEvents copy start =
      Crypto.BlsG1Neg.ARM64.pairEventsSeries 18 start.pc start.sp (pairSource start) (pairTarget start) at copyTrace
  rw [beforeCall, decodedEvents_append, decodedEvents_append, run_append]
  change (decodedEvents prepare c.cpu ++ decodedEvents copy start) ++ decodedEvents highArgs copied = _
  rw [wrapper_setup, copyTrace, args_events, copyEffects.pc, copyEffects.stack, entered.source,
    entered.target, entered.stack, startPc]
  simp only [prefixEvents, stackBase, BitVec.add_assoc]
  rfl

end

private theorem suffix_events {base : Word} {c : Invocation base}
    (p : Prepared c.cpu (prepared c.cpu)) (ready : CalleeReady c) (done : Returned c) :
    decodedEvents (restoreCode 96#64) (afterNeg c.cpu) =
      frameReturnEvents (base + 200#64) (stackBase c.cpu) 96#64 (c.cpu.readReg64 .lr) := by
  have aligned : (afterNeg c.cpu).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [done.stack, c.frameAligned]
    decide
  have link := saved_words p ready done 1
  change (afterNeg c.cpu).mem.read64 ((afterNeg c.cpu).sp + 8#64) = c.cpu.readReg64 .lr at link
  rw [restore_code_events _ _ aligned (readable_words p ready done), link, done.pc, done.stack]

structure SamePublic {base : Word} (a b : Invocation base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  source : sourceAddr a.cpu = sourceAddr b.cpu
  target : targetAddr a.cpu = targetAddr b.cpu
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

theorem public_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    {a₀ a₁ a₂ b₀ b₁ b₂ : List InstructionObservation} (one : Path a a₀ a₁ a₂) (two : Path b b₀ b₁ b₂) :
    a₀ ++ [instructionObservation call (prepared a.cpu)] ++ a₁ ++ a₂ =
      b₀ ++ [instructionObservation call (prepared b.cpu)] ++ b₁ ++ b₂ := by
  have p := prepared_effect a
  have q := prepared_effect b
  have x := ready_callee a p
  have y := ready_callee b q
  have frame : stackBase a.cpu = stackBase b.cpu := congrArg (· - 96#64) same.stack
  have start : a₀ = b₀ := by rw [observes one.prefixRun, observes two.prefixRun, prefix_events a, prefix_events b,
    same.stack, same.source, same.target]
  have jump : instructionObservation call (prepared a.cpu) = instructionObservation call (prepared b.cpu) :=
    call_observation_public _ (p.cursor.trans ((congrArg (· + 196#64) (a.pc.trans b.pc.symm)).trans q.cursor.symm))
      (p.stack.trans (frame.trans q.stack.symm))
  have callee : a₁ = b₁ := by
    apply Crypto.BlsFp6NegStandard.ARM64.public_trace one.calleeRun two.calleeRun
    refine ⟨x.pc.trans y.pc.symm, x.stack.trans (frame.trans y.stack.symm), ?_⟩
    intro r seen
    simp [Crypto.BlsFpNeg.ARM64.publicArgs] at seen
    rcases seen with rfl | rfl | rfl
    · exact x.source.trans ((congrArg highAddress same.source).trans y.source.symm)
    · exact x.target.trans ((congrArg highAddress same.target).trans y.target.symm)
    · exact x.link.trans y.link.symm
  have finish : a₂ = b₂ := by
    rw [observes one.suffixRun, observes two.suffixRun, suffix_events p x (return_from_callee x),
      suffix_events q y (return_from_callee y), frame, same.link]
  rw [start, jump, callee, finish]

end Crypto.BlsFp12Conjugate.ARM64

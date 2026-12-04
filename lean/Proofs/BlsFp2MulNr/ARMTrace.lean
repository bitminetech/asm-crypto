import Proofs.BlsFp2MulNr.ARMPath
import Proofs.BlsG1Neg.ARM64CopyTrace
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsFp2MulNr.ARM64

open Crypto.X25519.Add (Word)
open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move pairSource pairTarget)
open Crypto.Poly1305.ARM64 (Replay run_append addImm subImm callerEnter callerLeave reserveLocals reserve_locals
  releaseLocals release_locals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append save_code_events restore_code_events
  frameEnterEvents frameReturnEvents enter_code enteredState frameMem restoreCode writeWords_canRead writeWords_canWrite)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)

set_option maxRecDepth 18000

private theorem observes {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Replay image s code seen out) : seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

private def quiet (pc sp : Word) : InstructionObservation := ⟨pc, pc + 4#64, sp, sp, []⟩

private def setupSub : List Arm64.Instr := [move .x19 .x0, move .x20 .x1,
  addImm .x0 .sp 0, addImm .x1 .x20 0, addImm .x2 .x20 48]

private theorem setup_events (s : Arm64.State) :
    decodedEvents setupSub s = [quiet s.pc s.sp, quiet (s.pc + 4#64) s.sp,
      quiet (s.pc + 8#64) s.sp, quiet (s.pc + 12#64) s.sp, quiet (s.pc + 16#64) s.sp] := by
  simp (config := {decide := true}) [setupSub, quiet, decodedEvents, instructionObservation, dataAccesses,
    move, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    BitVec.add_assoc]

private theorem reserve_event (s : Arm64.State) :
    instructionObservation (subImm .sp .sp 48) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 48#64, []⟩ := by
  change InstructionObservation.mk s.pc
    (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 48) s).pc s.sp
    (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 48) s).sp (dataAccesses (subImm .sp .sp 48) s) = _
  rw [reserve_locals]
  rfl

private theorem release_event (s : Arm64.State) :
    instructionObservation (addImm .sp .sp 48) s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 48#64, []⟩ := by
  change InstructionObservation.mk s.pc
    (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 48) s).pc s.sp
    (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 48) s).sp (dataAccesses (addImm .sp .sp 48) s) = _
  rw [release_locals]
  rfl

private theorem entry_events (s : Arm64.State) (align : s.spAligned = true)
    (frameAlign : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents beforeSub s = frameEnterEvents s.pc s.sp 96#64 ++
      [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, temporary s, []⟩,
       quiet (s.pc+32#64) (temporary s), quiet (s.pc+36#64) (temporary s),
       quiet (s.pc+40#64) (temporary s), quiet (s.pc+44#64) (temporary s), quiet (s.pc+48#64) (temporary s)] := by
  change decodedEvents (callerEnter 48 ++ setupSub) s = _
  rw [callerEnter, List.append_assoc, decodedEvents_append, save_code_events _ _ align frameAlign writes,
    enter_code _ _ align frameAlign writes]
  change _ ++ (instructionObservation (subImm .sp .sp 48) (enteredState s 96#64) ::
    decodedEvents setupSub (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 48) (enteredState s 96#64))) = _
  rw [reserve_event, reserve_locals, setup_events]
  simp [enteredState, reserveLocals, temporary, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_sub]

private theorem add_args_events (s : Arm64.State) :
    decodedEvents beforeAdd s = [quiet s.pc s.sp, quiet (s.pc+4#64) s.sp, quiet (s.pc+8#64) s.sp] := by
  simp (config := {decide := true}) [beforeAdd, quiet, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem copy_args_events (s : Arm64.State) :
    decodedEvents copyStart s = [quiet s.pc s.sp, quiet (s.pc+4#64) s.sp] := by
  simp (config := {decide := true}) [copyStart, quiet, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, BitVec.add_assoc]

private theorem copy_events (s : Arm64.State) (a : CopyAccess s) (p : Added s) :
    decodedEvents copy (atCopy s) =
      Crypto.BlsG1Neg.ARM64.pairEventsSeries 3 (s.pc + 80#64) (temporary s) (temporary s) (output s) := by
  obtain ⟨src, dst, mem, time, _, sp⟩ := copy_args (afterAdd s)
  have ss : pairSource (atCopy s) = temporary s := src.trans p.stack
  have dd : pairTarget (atCopy s) = output s := dst.trans p.savedDst
  have hh : (atCopy s).mem = (afterAdd s).mem := mem
  have grants : Crypto.BlsG1Neg.ARM64.WordGrants (atCopy s).mem (pairSource (atCopy s)) (pairTarget (atCopy s)) 6 := by
    intro i fits
    rw [hh, ss, dd, p.memory]
    constructor
    · rw [Nat.mul_comm]
      exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
        (writeWords_canRead _ _ _ _ _ _ (a.readTemp ⟨i, fits⟩)))
    · rw [Nat.mul_comm, Crypto.BlsFpNeg.ARM64.writeWords, writeWords_canWrite,
        Crypto.BlsFpNeg.ARM64.writeWords, writeWords_canWrite, frameMem, writeWords_canWrite]
      exact a.writeLow ⟨i, fits⟩
  have seen := Crypto.BlsG1Neg.ARM64.series_events 3 (atCopy s) grants
  have now : (atCopy s).pc = s.pc + 80#64 := by
    change (runDecoded copyStart (afterAdd s)).pc = _
    rw [time, p.cursor, BitVec.add_assoc]
    rfl
  have stack : (atCopy s).sp = temporary s := sp.trans p.stack
  change decodedEvents copy (atCopy s) =
    Crypto.BlsG1Neg.ARM64.pairEventsSeries 3 (atCopy s).pc (atCopy s).sp (pairSource (atCopy s)) (pairTarget (atCopy s)) at seen
  rw [seen, now, stack, ss, dd]

private theorem finish_copy_state (s : Arm64.State) : runDecoded copy (atCopy s) = afterCopy s := rfl

attribute [local irreducible] afterCopy afterAdd

set_option maxHeartbeats 2400000 in
private theorem finish_events (s : Arm64.State) (b : Boundary s) (a : CopyAccess s)
    (access : ReturnAccess s) (p : Added s) (c : CopiedResult s) :
    decodedEvents finalCode (afterAdd s) =
      [quiet (s.pc+72#64) (temporary s), quiet (s.pc+76#64) (temporary s)] ++
      Crypto.BlsG1Neg.ARM64.pairEventsSeries 3 (s.pc+80#64) (temporary s) (temporary s) (output s) ++
      [⟨s.pc+104#64, s.pc+108#64, temporary s, s.sp - 96#64, []⟩] ++
      frameReturnEvents (s.pc+108#64) (s.sp - 96#64) 96#64 (s.readReg64 .lr) := by
  rw [finalCode, decodedEvents_append, decodedEvents_append, run_append]
  rw [show runDecoded copyStart (afterAdd s) = atCopy s from rfl, finish_copy_state]
  rw [copy_args_events, p.cursor, p.stack, copy_events s a p]
  let ready := releaseLocals (afterCopy s) 48
  have sp : ready.sp = s.sp - 96#64 := release_stack s c
  have pc : ready.pc = s.pc + 108#64 := by change (afterCopy s).pc + 4#64 = _; rw [c.cursor, BitVec.add_assoc]; rfl
  have align : ready.spAligned = true := by unfold Arm64.State.spAligned; rw [sp]; exact access.align
  have readable (i : Fin 12) : ready.mem.canRead (ready.sp + BitVec.ofNat 64 (8*i.val)) 8 = true := by
    have mem : ready.mem = (afterCopy s).mem := rfl
    rw [sp, mem, c.memory, p.memory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _
      (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (access.reads i))))
  have link : ready.mem.read64 (ready.sp + 8#64) = s.readReg64 .lr := by
    rw [sp]
    exact saved_word s b p c 1
  change _ ++ (instructionObservation (addImm .sp .sp 48) (afterCopy s) ::
    decodedEvents (restoreCode 96#64) (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 48) (afterCopy s))) = _
  rw [release_event, release_locals, restore_code_events _ _ align readable, link, sp, pc,
    c.cursor, c.stack]
  simp [List.append_assoc, temporary, BitVec.add_assoc, BitVec.sub_eq_add_neg, show -144#64 + 48#64 = -96#64 by decide]

structure SamePublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  source : input s = input t
  target : output s = output t
  link : s.readReg64 .lr = t.readReg64 .lr

private theorem subtract_public {s t : Arm64.State} (same : SamePublic s t)
    (p : Prepared s (subArgs s)) (q : Prepared t (subArgs t)) :
    PublicRegisters (Crypto.Kzg.FrSub.ARM64.publicArgsFor 16 false) (subEntry s) (subEntry t) := by
  have bs := subtract_branch s
  have bt := subtract_branch t
  have temp : temporary s = temporary t := congrArg (· - 144#64) same.stack
  have pc : (subArgs s).pc = (subArgs t).pc := by rw [p.cursor, q.cursor, same.pc]
  refine ⟨?_, ?_, ?_⟩
  · rw [bs.target, bt.target, pc]
  · rw [bs.sp, bt.sp, p.sp, q.sp, temp]
  · intro r seen
    change r ∈ ([0,1,2,30] : List (BitVec 5)) at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact (bs.registers .x0 (by decide)).trans (p.target.trans
        (temp.trans ((bt.registers .x0 (by decide)).trans q.target).symm))
    · exact (bs.registers .x1 (by decide)).trans (p.left.trans
        (same.source.trans ((bt.registers .x1 (by decide)).trans q.left).symm))
    · exact (bs.registers .x2 (by decide)).trans (p.right.trans
        ((congrArg (· + 48#64) same.source).trans ((bt.registers .x2 (by decide)).trans q.right).symm))
    · exact bs.link.trans ((congrArg (· + 4#64) pc).trans bt.link.symm)

private theorem addition_public {s t : Arm64.State} (same : SamePublic s t)
    (p : Subtracted s) (q : Subtracted t) :
    PublicRegisters (Crypto.Kzg.FrSub.ARM64.publicArgsFor 16 false) (addEntry s) (addEntry t) := by
  have argS : AdditionArgs (afterSub s) (addArgs s) := addition_args _
  have argT : AdditionArgs (afterSub t) (addArgs t) := addition_args _
  have bs := addition_branch s
  have bt := addition_branch t
  have temp : temporary s = temporary t := congrArg (· - 144#64) same.stack
  have pc : (addArgs s).pc = (addArgs t).pc := by rw [argS.cursor, argT.cursor, p.cursor, q.cursor, same.pc]
  have outs : (afterSub s).readReg64 .x19 = (afterSub t).readReg64 .x19 := p.savedDst.trans (same.target.trans q.savedDst.symm)
  have ins : (afterSub s).readReg64 .x20 = (afterSub t).readReg64 .x20 := p.savedSrc.trans (same.source.trans q.savedSrc.symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [bs.target, bt.target, pc]
  · rw [bs.sp, bt.sp, argS.sp, argT.sp, p.stack, q.stack, temp]
  · intro r seen
    change r ∈ ([0,1,2,30] : List (BitVec 5)) at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact (bs.registers .x0 (by decide)).trans (argS.target.trans
        ((congrArg (· + 48#64) outs).trans ((bt.registers .x0 (by decide)).trans argT.target).symm))
    · exact (bs.registers .x1 (by decide)).trans (argS.left.trans
        (ins.trans ((bt.registers .x1 (by decide)).trans argT.left).symm))
    · exact (bs.registers .x2 (by decide)).trans (argS.right.trans
        ((congrArg (· + 48#64) ins).trans ((bt.registers .x2 (by decide)).trans argT.right).symm))
    · exact bs.link.trans ((congrArg (· + 4#64) pc).trans bt.link.symm)

set_option maxHeartbeats 5600000 in
theorem public_trace {s t : Arm64.State} (same : SamePublic s t)
    (bs : Boundary s) (bt : Boundary t) (cs : CopyAccess s) (ct : CopyAccess t)
    (rs : ReturnAccess s) (rt : ReturnAccess t)
    (alignS : s.spAligned = true) (alignT : t.spAligned = true)
    (alignFrameS : (s.sp - 96#64) &&& 15#64 = 0#64) (alignFrameT : (t.sp - 96#64) &&& 15#64 = 0#64)
    (writeS : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true)
    (writeT : ∀ i : Fin 12, t.mem.canWrite (t.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true)
    {base : Word} {x y : Trace} (one : Route base s x) (two : Route base t y) :
    x.events s = y.events t := by
  have ps := prepared s alignS alignFrameS writeS
  have pt := prepared t alignT alignFrameT writeT
  have fs := subtract_effect s bs ps
  have ft := subtract_effect t bt pt
  have gs := add_effect s bs fs
  have gt := add_effect t bt ft
  have temp : temporary s = temporary t := congrArg (· - 144#64) same.stack
  have prologue : x.startEvents = y.startEvents := by
    rw [observes one.start, observes two.start, entry_events s alignS alignFrameS writeS,
      entry_events t alignT alignFrameT writeT, same.pc, same.stack, temp]
  have subCall : instructionObservation subtractCall (subArgs s) = instructionObservation subtractCall (subArgs t) :=
    call_observation_public _ (by rw [ps.cursor, pt.cursor, same.pc]) (by rw [ps.sp, pt.sp, temp])
  have sub := Crypto.BlsFpSub.ARM64.public_trace one.subPath two.subPath (subtract_public same ps pt)
  have mid : x.arguments = y.arguments := by
    rw [observes one.args, observes two.args, add_args_events, add_args_events, fs.cursor, ft.cursor,
      fs.stack, ft.stack, same.pc, temp]
  have argsS : AdditionArgs (afterSub s) (addArgs s) := addition_args _
  have argsT : AdditionArgs (afterSub t) (addArgs t) := addition_args _
  have addCall : instructionObservation additionCall (addArgs s) = instructionObservation additionCall (addArgs t) :=
    call_observation_public _ (by rw [argsS.cursor, argsT.cursor, fs.cursor, ft.cursor, same.pc])
      (by rw [argsS.sp, argsT.sp, fs.stack, ft.stack, temp])
  have add := Crypto.BlsFpAdd.ARM64.public_trace one.addPath two.addPath (addition_public same fs ft)
  have endTrace : x.finish = y.finish := by
    rw [observes one.finish, observes two.finish,
      finish_events s bs cs rs gs (copy_effect s bs cs gs), finish_events t bt ct rt gt (copy_effect t bt ct gt),
      same.pc, same.target, temp, same.stack, same.link]
  simp only [Trace.events, prologue, subCall, sub, mid, addCall, add, endTrace]

end Crypto.BlsFp2MulNr.ARM64

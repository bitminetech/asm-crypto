import Proofs.SHA512Block.ARM64BlockReplay
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (InstructionObservation DataAccess instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

private def scheduleWordEvents (pc sp cursor : Word) : List InstructionObservation :=
  (List.range 14).map fun i =>
    let atPC := pc + BitVec.ofNat 64 (4 * i)
    let access : List DataAccess := match i with
      | 0 => [⟨false, cursor - 16#64, 8⟩]
      | 4 => [⟨false, cursor - 120#64, 8⟩]
      | 9 => [⟨false, cursor - 56#64, 8⟩]
      | 11 => [⟨false, cursor - 128#64, 8⟩]
      | 13 => [⟨true, cursor, 8⟩]
      | _ => []
    ⟨atPC, atPC + 4#64, sp, sp, access⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem scheduleWord_observes (s : Arm64.State) (a : ScheduleGrants s) :
    decodedEvents scheduleWordCode s = scheduleWordEvents s.pc s.sp (scheduleCursor s) := by
  obtain ⟨late, early, other, first, output⟩ := a
  simp (config := {decide := true}) [scheduleCursor, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.sub_eq_add_neg] at late early other first output
  simp (config := {decide := true}) [decodedEvents, scheduleWordEvents, scheduleWordCode,
    lateSigma, earlySigma, scheduleWrite, scheduleCursor, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execLogicalShift, Arm64.execAddSubShift,
    Arm64.evalLogical, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, late, early, other, first, output,
    BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rw [show List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] from rfl]
  simp (config := {decide := true}) [BitVec.add_zero]

private theorem scheduleLatch_observed (s : Arm64.State) :
    decodedEvents scheduleLatch s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + (if s.readReg64 .x15 = 1#64 then 8#64 else -56#64), s.sp, s.sp, []⟩] := by
  let op : Arm64.Instr := .addSubImm .W64 .SUBS .x15 .x15 1#12 false
  let mid := Arm64.execInstWithSvc Arm64.noSyscalls op s
  let out := runDecoded scheduleLatch s
  change ([⟨s.pc, mid.pc, s.sp, mid.sp, []⟩, ⟨mid.pc, out.pc, mid.sp, out.sp, []⟩] : List InstructionObservation) = _
  have step := scheduleLatch_effect s
  rw [show mid.pc = s.pc + 4#64 from rfl, show mid.sp = s.sp from rfl,
    show out.pc = _ from step.2.1, show out.sp = _ from step.2.2.2.2.stack]

private theorem scheduleIteration_public {s t : Arm64.State} (a : ScheduleGrants s) (b : ScheduleGrants t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (cursor : scheduleCursor s = scheduleCursor t)
    (count : s.readReg64 .x15 = t.readReg64 .x15) :
    decodedEvents scheduleIteration s = decodedEvents scheduleIteration t := by
  have split := (fun (u : Arm64.State) => decodedEvents_append scheduleWordCode scheduleLatch u)
  have frame (u : Arm64.State) (ready : ScheduleGrants u) :
      (runDecoded scheduleWordCode u).sp = u.sp ∧
        (runDecoded scheduleWordCode u).readReg64 .x15 = u.readReg64 .x15 := by
    exact ⟨(scheduleFrame u ready).stack, (scheduleFrame u ready).count⟩
  have atS := frame s a
  have atT := frame t b
  have sameSP := atS.1.trans (sp.trans atT.1.symm)
  have sameCount := atS.2.trans (count.trans atT.2.symm)
  have samePC := (scheduleWord_effect s a).pc.trans
    ((congrArg (· + 56#64) pc).trans (scheduleWord_effect t b).pc.symm)
  unfold scheduleIteration
  rw [split s, split t, scheduleWord_observes s a, scheduleWord_observes t b,
    scheduleLatch_observed, scheduleLatch_observed, sameSP, sameCount, samePC, pc, sp, cursor]

def scheduleLoopCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => scheduleIteration ++ scheduleLoopCode n

theorem scheduleLoopCode_local (n : Nat) :
    (scheduleLoopCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have valid : scheduleIteration.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simp [scheduleLoopCode, valid, ih]

set_option maxRecDepth 8192 in
theorem scheduleLoop_tracePublic (n : Nat) {base : Word} {s t : Arm64.State}
    (fit : n ≤ 64) (a : ScheduleAccess s n) (b : ScheduleAccess t n)
    (ca : s.readReg64 .x15 = BitVec.ofNat 64 n) (cb : t.readReg64 .x15 = BitVec.ofNat 64 n)
    (pcA : s.pc = base + 40#64) (pcB : t.pc = base + 40#64)
    (textA : (blockProgram base).CodeLoaded s.mem) (textB : (blockProgram base).CodeLoaded t.mem)
    (awakeA : s.status = .Running) (awakeB : t.status = .Running)
    (sp : s.sp = t.sp) (cursor : scheduleCursor s = scheduleCursor t) :
    ∃ e, Replay (blockProgram base) s (scheduleLoopCode n) e (extendScheduleRun n s) ∧
      Replay (blockProgram base) t (scheduleLoopCode n) e (extendScheduleRun n t) := by
  induction n generalizing s t with
  | zero => exact ⟨[], .nil _ awakeA, .nil _ awakeB⟩
  | succ n ih =>
    let u := runDecoded scheduleIteration s
    let v := runDecoded scheduleIteration t
    have ra := initialAccess s n a
    have rb := initialAccess t n b
    have left := scheduleIteration_effect s ra
    have right := scheduleIteration_effect t rb
    have check : checkStraightLine blockProgram 40 scheduleIteration = true := by decide +kernel
    obtain ⟨x, first⟩ := fragment_replay check pcA textA (left.status.trans awakeA)
    obtain ⟨y, second⟩ := fragment_replay check pcB textB (right.status.trans awakeB)
    have same := first.decoded_events.trans
      ((scheduleIteration_public ra rb (pcA.trans pcB.symm) sp cursor (ca.trans cb.symm)).trans second.decoded_events.symm)
    have fixed : Replay (blockProgram base) t scheduleIteration x v := same.symm ▸ second
    by_cases last : n = 0
    · subst n
      simpa [scheduleLoopCode, extendScheduleRun] using
        (show ∃ e, Replay (blockProgram base) s scheduleIteration e u ∧ Replay (blockProgram base) t scheduleIteration e v
          from ⟨x, first, fixed⟩)
    · have residual : ∀ i : Fin 64, (BitVec.ofNat 64 (i.val + 1) = 1#64 ↔ i.val = 0) := by decide +kernel
      have more : BitVec.ofNat 64 (n + 1) ≠ 1#64 := fun h => last ((residual ⟨n, by omega⟩).mp h)
      have uPC : u.pc = base + 40#64 := by rw [show u.pc = _ from left.pc, ca, if_neg more, BitVec.add_zero, pcA]
      have vPC : v.pc = base + 40#64 := by rw [show v.pc = _ from right.pc, cb, if_neg more, BitVec.add_zero, pcB]
      have ctrA : u.readReg64 .x15 = BitVec.ofNat 64 n := by
        rw [show u.readReg64 .x15 = _ from left.count, ca, BitVec.ofNat_add, BitVec.add_sub_cancel]
      have ctrB : v.readReg64 .x15 = BitVec.ofNat 64 n := by
        rw [show v.readReg64 .x15 = _ from right.count, cb, BitVec.ofNat_add, BitVec.add_sub_cancel]
      have allow := checkStraightLine_permitted check
      obtain ⟨tail, x', y'⟩ := ih (by omega) (movedAccess s u n a left) (movedAccess t v n b right)
        ctrA ctrB uPC vPC (first.keeps_code allow textA) (fixed.keeps_code allow textB)
        (left.status.trans awakeA) (right.status.trans awakeB)
        (left.frame.stack.trans (sp.trans right.frame.stack.symm))
        (left.pointer.trans ((congrArg (· + 8#64) cursor).trans right.pointer.symm))
      exact ⟨x ++ tail, first.append x', fixed.append y'⟩

end Crypto.SHA512Block.ARM64

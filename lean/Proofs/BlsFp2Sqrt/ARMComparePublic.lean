import Proofs.BlsFp2Sqrt.ARMCompareStage

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm)

private theorem head_public (stage : Comparison) {s t : State}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (a : s.spAligned = true) (b : t.spAligned = true) :
    decodedEvents stage.head s = decodedEvents stage.head t := by
  cases stage <;>
    simp (config := {decide := true}) [Comparison.head, Comparison.first, addImm,
      setZero, initializeCounter, decodedEvents, instructionObservation, dataAccesses,
      execInstWithSvc, execAddSubImm, evalAddSub, execMoveWide, checkRegSPAligned,
      State.writeReg, State.writeReg64, State.setPC, State.advancePC, State.readReg,
      State.readReg64, RegFile.read, RegFile.write, addWithCarry64_add,
      pc, stack, a, b, BitVec.add_assoc]

private theorem tail_public (stage : Comparison) {s t : State}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents stage.tail s = decodedEvents stage.tail t := by
  cases stage <;>
    simp (config := {decide := true}) [Comparison.tail, Comparison.flag, compareZero, setIfEqual,
      decodedEvents, instructionObservation, dataAccesses, execInstWithSvc,
      execAddSubImm, evalAddSub, execCondSelect, ConditionHolds, checkRegSPAligned,
      State.writeReg, State.writeReg64, State.setPState, State.setPC,
      State.advancePC, State.readReg, State.readReg64, RegFile.read, RegFile.write,
      pc, stack, BitVec.add_assoc]

theorem compare_paired {base : Address} (c d : Invocation base) (stage : Comparison) {s t : State}
    (left : Cursor base c.cpu s stage.begin) (right : Cursor base d.cpu t stage.begin)
    (same : SameLayout c.cpu d.cpu) :
    ∃ events, events.length ≤ 48 ∧ LinkedExecution (imageAt base) s events (stage.done s) ∧
      LinkedExecution (imageAt base) t events (stage.done t) ∧ CompareDone c stage s ∧ CompareDone d stage t := by
  obtain ⟨ls, lp, lr, le⟩ := compare_stage c stage left
  obtain ⟨rs, rp, rr, re⟩ := compare_stage d stage right
  have samePC := left.pc.trans right.pc.symm
  have sameSP : s.sp = t.sp := by rw [left.pointers.work, right.pointers.work, work_base, work_base, same.stack]
  have a := work_aligned c left.pointers
  have b := work_aligned d right.pointers
  have initS := compare_head stage s a
  have initT := compare_head stage t b
  have readable (p : Invocation base) (v : State) (cursor : Cursor base p.cpu v stage.begin)
      (setup : CompareHead stage v (stage.state v)) :
      readableWords (stage.state v).mem 6 ((stage.state v).readReg64 .x13) ∧
      readableWords (stage.state v).mem 6 ((stage.state v).readReg64 .x14) := by
    have first : v.sp + BitVec.ofNat 64 (48 * stage.first.val) = (slot p.cpu stage.first).base :=
      cursor.pointers.address (.work stage.first)
    have second : v.sp + 48#64 = (slot p.cpu 1).base := cursor.pointers.address (.work 1)
    rw [setup.first, setup.second, setup.memory, first, second]
    exact ⟨read_words_six _ _ (operand_readable p cursor.context (.work stage.first)).read,
      read_words_six _ _ (operand_readable p cursor.context (.work 1)).read⟩

  have grantsS := readable c s left initS
  have grantsT := readable d t right initT
  have scanS := check_loop 6 (stage.state s) (by decide) initS.count grantsS.1 grantsS.2
  have scanT := check_loop 6 (stage.state t) (by decide) initT.count grantsT.1 grantsT.2
  have pc : (runDecoded (compareLoop 6) (stage.state s)).pc =
      (runDecoded (compareLoop 6) (stage.state t)).pc := by
    rw [scanS.pc, scanT.pc, initS.pc, initT.pc, samePC]
  have sp : (runDecoded (compareLoop 6) (stage.state s)).sp =
      (runDecoded (compareLoop 6) (stage.state t)).sp := by
    rw [scanS.sp, scanT.sp, initS.sp, initT.sp, sameSP]
  have agree : ls = rs := by
    rw [le, re, head_public stage samePC sameSP a b, tail_public stage pc sp, samePC, sameSP]
    have first := same_arg same base (.work stage.first)
    have second := same_arg same base (.work 1)
    change (slot c.cpu stage.first).base = (slot d.cpu stage.first).base at first
    change (slot c.cpu 1).base = (slot d.cpu 1).base at second
    rw [first, second]
  have middle (pc sp left right : Address) : (compareEvents pc sp 6 left right).length = 36 := rfl
  have bound : ls.length ≤ 48 := by
    rw [le, List.length_append, List.length_append, middle,
      Crypto.HMACSHA256.ARM64.decodedEvents_length, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    cases stage <;> decide +kernel
  exact ⟨ls, bound, lp, agree.symm ▸ rp, lr, rr⟩

end Crypto.BlsFp2Sqrt.ARM64

import Proofs.BlsFp2Sqrt.ARMOutputLoop
import Proofs.BlsFp2Sqrt.ARMBranch

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)

def outputBeforeBranch : List Instr := outputPrefix ++ [decrement]

theorem output_code : checkStraightLine wrapperImage 416 outputBeforeBranch = true ∧
    decodeAt wrapperImage 452 = some (repeatLoop (-36#64)) := by decide +kernel

def outputEvents (pc sp input output : Address) (last : Bool) : List InstructionObservation :=
  [checkEvent pc sp [⟨false, input, 8⟩], checkEvent (pc+4#64) sp [⟨false, input+48#64, 8⟩],
    checkEvent (pc+8#64) sp, checkEvent (pc+12#64) sp,
    checkEvent (pc+16#64) sp [⟨true, output, 8⟩], checkEvent (pc+20#64) sp [⟨true, output+48#64, 8⟩],
    checkEvent (pc+24#64) sp, checkEvent (pc+28#64) sp, checkEvent (pc+32#64) sp,
    ⟨pc+36#64, if last then pc+40#64 else pc, sp, sp, []⟩]

private theorem output_prefix_trace (s : State) (permit : CoefficientPermits s) :
    decodedEvents outputPrefix s =
      (outputEvents s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) false).take 8 := by
  obtain ⟨real, imag, realOut, imagOut⟩ := permit
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at real imag realOut imagOut
  cases flag : s.pstate.z <;>
    simp (config := {decide := true}) [outputPrefix, selectResult, outputEvents, checkEvent,
      loadAt, decodedEvents, instructionObservation, dataAccesses, MemWidth.bytes, addImm,
      execInstWithSvc, execLdr, execStr, execCondSelect, ConditionHolds, execAddSubImm, evalAddSub,
      addWithCarry64_add, checkRegSPAligned, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.setPC, State.advancePC, State.setMem, RegFile.read, RegFile.write, real, imag, realOut, imagOut,
      flag, BitVec.add_assoc]

theorem output_iteration_trace (s : State) (permit : CoefficientPermits s) :
    decodedEvents selectResult s =
      outputEvents s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) (s.readReg64 .x16 == 1#64) := by
  rw [show selectResult = outputPrefix ++ tail (-36#64) by decide +kernel,
    decodedEvents_append, output_prefix_trace s permit, coefficient_step s permit]
  let middle := coefficientsWritten s
  let dec := execute decrement middle
  have cnt := decrement_state middle
  have pc : dec.pc = s.pc + 36#64 := by
    change (execute decrement middle).pc = _
    rw [cnt]
    change s.pc + 32#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have stack : dec.sp = s.sp := by rw [show dec = _ from cnt]; rfl
  have sp : (execute (repeatLoop (-36#64)) dec).sp = s.sp := by rw [branch_state]; exact stack
  have branch : (execute (repeatLoop (-36#64)) dec).pc =
      if s.readReg64 .x16 = 1#64 then s.pc + 40#64 else s.pc := by
    have endpoint : execute (repeatLoop (-36#64)) dec = runDecoded selectResult s := by
      rw [show selectResult = outputPrefix ++ tail (-36#64) by decide +kernel,
        run_append, coefficient_step s permit]
      rfl
    rw [endpoint]
    exact congrArg State.pc (output_step s permit)
  change _ ++ ([⟨s.pc+32#64, dec.pc, s.sp, dec.sp, []⟩,
    ⟨dec.pc, (execute (repeatLoop (-36#64)) dec).pc, dec.sp,
      (execute (repeatLoop (-36#64)) dec).sp, []⟩] : List InstructionObservation) = _
  rw [pc, stack, sp, branch]
  by_cases last : s.readReg64 .x16 = 1#64 <;> simp [last, outputEvents, checkEvent, BitVec.add_assoc]

theorem output_iteration {base : Address} {s : State}
    (pc : s.pc = base + 416#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (permit : CoefficientPermits s) :
    LinkedExecution (imageAt base) s (decodedEvents selectResult s) (runDecoded selectResult s) := by
  let mid := runDecoded outputBeforeBranch s
  have setup : mid = execute decrement (coefficientsWritten s) := by
    unfold mid outputBeforeBranch
    rw [run_append, coefficient_step s permit]
    rfl
  have awake : mid.status = .Running := by rw [setup, decrement_state]; exact live
  have atBranch : mid.pc = base + 452#64 := by
    rw [setup, decrement_state]
    change s.pc + 32#64 + 4#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨trace, replay⟩ := fragment_replay output_code.1 pc loaded awake
  have path : LinkedExecution (imageAt base) s trace mid :=
    replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted output_code.1)
  have branch := branch_at true Reg.x16 (-36#64) atBranch (by decide : 452 < 2^64)
    awake (path.keeps_code loaded) output_code.2
  change LinkedExecution (imageAt base) mid [instructionObservation (repeatLoop (-36#64)) mid]
    (execute (repeatLoop (-36#64)) mid) at branch
  have code : selectResult = outputBeforeBranch ++ [repeatLoop (-36#64)] := by decide +kernel
  rw [code, run_append, decodedEvents_append, ← replay.decoded_events]
  exact path.append branch

def outputSchedule (pc sp input output : Address) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => outputSchedule pc sp input output n ++ outputEvents pc sp
    (input + BitVec.ofNat 64 (8*n)) (output + BitVec.ofNat 64 (8*n)) (n == 5)

theorem output_linked {base : Address} (s : State) (rights : OutputRights s)
    (aligned : s.pc = base + 416#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x16 = 6#64)
    (n : Nat) (bound : n ≤ 6) :
    LinkedExecution (imageAt base) s (outputSchedule s.pc s.sp (sourceArea s).base (destinationArea s).base n)
      (outLoop s n) := by
  induction n with
  | zero => exact .nil s live
  | succ n ih =>
    let t := outLoop s n
    have progress := output_loop s rights counter n (by omega)
    have head := ih (by omega)
    have stays : t.pc = s.pc := by rw [progress.pc, if_neg (by omega : n ≠ 6)]
    have permit := output_rights rights progress (by omega)
    have step := output_iteration (stays.trans aligned) (head.keeps_code loaded) (progress.live.trans live) permit
    rw [output_iteration_trace t permit, progress.source, progress.destination, progress.sp, stays] at step
    have isLast : (t.readReg64 .x16 == 1#64) = (n == 5) := by
      rw [progress.counter]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change 6-n = 1 ↔ n = 5
      omega
    rw [isLast] at step
    exact head.append step

end Crypto.BlsFp2Sqrt.ARM64

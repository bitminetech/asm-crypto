import Proofs.BlsFp2Sqrt.ARMDeltaLoop
import Proofs.BlsFp2Sqrt.ARMBranch

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)

def deltaBeforeBranch : List Instr := deltaPrefix ++ [decrement]

theorem delta_code : checkStraightLine wrapperImage 248 deltaBeforeBranch = true ∧
    decodeAt wrapperImage 268 = some (repeatLoop (-20#64)) := by decide +kernel

def deltaEvents (pc sp input output : Address) (last : Bool) : List InstructionObservation :=
  [checkEvent pc sp [⟨false, input, 8⟩], checkEvent (pc+4#64) sp [⟨false, output, 8⟩],
    checkEvent (pc+8#64) sp, checkEvent (pc+12#64) sp [⟨true, output, 8⟩], checkEvent (pc+16#64) sp,
    ⟨pc+20#64, if last then pc+24#64 else pc, sp, sp, []⟩]

private theorem delta_prefix_trace (s : State)
    (source : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (target : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (store : s.mem.canWrite (s.readReg64 .x14) 8 = true) :
    decodedEvents deltaPrefix s =
      (deltaEvents s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) false).take 4 := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at source target store
  cases flag : s.pstate.z <;>
    simp (config := {decide := true}) [deltaPrefix, selectDelta, deltaEvents, checkEvent,
      loadAdvance, loadAt, decodedEvents, instructionObservation, dataAccesses, MemWidth.bytes,
      execInstWithSvc, execLdr, execStr, execCondSelect, ConditionHolds, checkRegSPAligned,
      checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPC, State.advancePC,
      State.setMem, RegFile.read, RegFile.write, source, target, store, flag, BitVec.add_assoc]

theorem delta_iteration_trace (s : State)
    (source : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (target : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (store : s.mem.canWrite (s.readReg64 .x14) 8 = true) :
    decodedEvents selectDelta s =
      deltaEvents s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) (s.readReg64 .x16 == 1#64) := by
  rw [show selectDelta = deltaPrefix ++ tail (-20#64) by decide +kernel,
    decodedEvents_append, delta_prefix_trace s source target store, delta_prefix_state s source target store]
  let middle := deltaSelected s
  let dec := execute decrement middle
  have counter := decrement_state middle
  have pc : dec.pc = s.pc + 20#64 := by
    change (execute decrement middle).pc = _
    rw [counter]
    change s.pc + 16#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have stack : dec.sp = s.sp := by rw [show dec = _ from counter]; rfl
  have sp : (execute (repeatLoop (-20#64)) dec).sp = s.sp := by rw [branch_state]; exact stack
  have branch : (execute (repeatLoop (-20#64)) dec).pc =
      if s.readReg64 .x16 = 1#64 then s.pc + 24#64 else s.pc := by
    have endpoint : execute (repeatLoop (-20#64)) dec = runDecoded selectDelta s := by
      rw [show selectDelta = deltaPrefix ++ tail (-20#64) by decide +kernel, run_append,
        delta_prefix_state s source target store]
      rfl
    rw [endpoint]
    exact congrArg State.pc (delta_step s source target store)
  change _ ++ ([⟨s.pc+16#64, dec.pc, s.sp, dec.sp, []⟩,
    ⟨dec.pc, (execute (repeatLoop (-20#64)) dec).pc, dec.sp,
      (execute (repeatLoop (-20#64)) dec).sp, []⟩] : List InstructionObservation) = _
  rw [pc, stack, sp, branch]
  by_cases last : s.readReg64 .x16 = 1#64 <;> simp [last, deltaEvents, checkEvent, BitVec.add_assoc]

theorem delta_iteration {base : Address} {s : State}
    (pc : s.pc = base + 248#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running)
    (source : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (target : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (store : s.mem.canWrite (s.readReg64 .x14) 8 = true) :
    LinkedExecution (imageAt base) s (decodedEvents selectDelta s) (runDecoded selectDelta s) := by
  let mid := runDecoded deltaBeforeBranch s
  have setup : mid = execute decrement (deltaSelected s) := by
    unfold mid deltaBeforeBranch
    rw [run_append, delta_prefix_state s source target store]
    rfl
  have awake : mid.status = .Running := by rw [setup, decrement_state]; exact live
  have atBranch : mid.pc = base + 268#64 := by
    rw [setup, decrement_state]
    change s.pc + 16#64 + 4#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨trace, replay⟩ := fragment_replay delta_code.1 pc loaded awake
  have path : LinkedExecution (imageAt base) s trace mid :=
    replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted delta_code.1)
  have branch := branch_at true Reg.x16 (-20#64) atBranch (by decide : 268 < 2^64)
    awake (path.keeps_code loaded) delta_code.2
  change LinkedExecution (imageAt base) mid [instructionObservation (repeatLoop (-20#64)) mid]
    (execute (repeatLoop (-20#64)) mid) at branch
  have code : selectDelta = deltaBeforeBranch ++ [repeatLoop (-20#64)] := by decide +kernel
  rw [code, run_append, decodedEvents_append, ← replay.decoded_events]
  exact path.append branch

def deltaSchedule (pc sp input output : Address) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => deltaSchedule pc sp input output n ++ deltaEvents pc sp
    (input + BitVec.ofNat 64 (8*n)) (output + BitVec.ofNat 64 (8*n)) (n == 5)

theorem delta_linked {base : Address} (s : State) (rights : DeltaRights s)
    (aligned : s.pc = base + 248#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x16 = 6#64)
    (n : Nat) (bound : n ≤ 6) :
    LinkedExecution (imageAt base) s (deltaSchedule s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) n)
      (deltaLoop s n) := by
  induction n with
  | zero => exact .nil s live
  | succ n ih =>
    let t := deltaLoop s n
    have progress := delta_loop_effect s n (by omega) counter rights
    have head := ih (by omega)
    obtain ⟨left, right, write⟩ := delta_rights rights progress (by omega)
    have stays : t.pc = s.pc := by rw [progress.pc, if_neg (by omega : n ≠ 6)]
    have step := delta_iteration (stays.trans aligned) (head.keeps_code loaded)
      (progress.live.trans live) left right write
    rw [delta_iteration_trace t left right write, progress.source, progress.target, progress.sp, stays] at step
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

import Proofs.BlsFp2Sqrt.ARMImag
import Proofs.BlsFp2Sqrt.ARMOutputLinked
import Proofs.BlsFp2Sqrt.ARMOutputValue
import Proofs.BlsFp2Sqrt.ARMReject

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (LinkedExecution PureOperation replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsFp6Mul (fromFp fromFp2)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.ARM64 (boolWord)

def acceptHead : List Instr := [compareZero .x22, addImm .x13 .sp 96, move .x14 .x19, initializeCounter]
def acceptStart (s : State) : State := runDecoded acceptHead (s.setPC (s.pc + 4#64))
def acceptWritten (s : State) : State := outLoop (acceptStart s) 6
def acceptStatus : Instr := setZero .x0

def acceptedExit (s : State) : State :=
  ((acceptWritten s).writeReg64 .x0 0#64).setPC ((acceptWritten s).pc + 12#64)

theorem acceptance_code :
    checkStraightLine wrapperImage 400 acceptHead = true ∧
    checkStraightLine wrapperImage 456 [acceptStatus] = true ∧
    decodeAt wrapperImage 460 = some (.b 8#64) := by decide +kernel

private theorem acceptance_branch (s : State) (nonzero : s.readReg64 .x21 ≠ 0#64) :
    execute rejectBranch s = s.setPC (s.pc+4#64) := by
  rw [rejectBranch, compare_branch_state]
  simp [nonzero]
  rfl

private theorem accepted_jump (s : State) (disp : Address) :
    execute (.b disp) s = s.setPC (s.pc + disp) := rfl

private theorem jump_pure (disp : Address) : PureOperation (.b disp) where
  noAccess := by intro s; rfl
  keepsMemory := by intro s; rfl
  projects := by intro s; cases s; rfl
  keepsPlatform := by intro s; cases s; rfl

private theorem accepted_status (s : State) :
    execute (.b 8#64) (execute acceptStatus s) =
      (s.writeReg64 .x0 0#64).setPC (s.pc + 12#64) := by
  rw [accepted_jump]
  change (s.writeReg64 .x0 0#64).setPC (s.pc + 4#64 + 8#64) = _
  rw [BitVec.add_assoc]
  rfl

structure AcceptSetup (s t : State) : Prop where
  source : t.readReg64 .x13 = s.sp + 96#64
  destination : t.readReg64 .x14 = s.readReg64 .x19
  counter : t.readReg64 .x16 = 6#64
  orientation : t.pstate.z = (s.readReg64 .x22 == 0#64)
  pc : t.pc = s.pc + 20#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status

theorem accept_setup (s : State) : AcceptSetup s (acceptStart s) := by
  have zero (x : BitVec 64) : (AddWithCarry64 x (~~~0#64) true).2.z = (x == 0#64) := by
    change ((AddWithCarry64 x (~~~0#64) true).1 == 0#64) = _
    rw [addWithCarry64_sub, BitVec.sub_zero]
  constructor <;>
    simp (config := {decide := true}) [acceptStart, acceptHead, compareZero, addImm, move,
      initializeCounter, execInstWithSvc, runDecoded, execAddSubImm, evalAddSub, addWithCarry64_add,
      execLogicalShift, evalLogical, shiftVal, shift64, execMoveWide, checkRegSPAligned,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setPState,
      State.setPC, State.advancePC, RegFile.read, RegFile.write, BitVec.add_assoc]
  exact zero _

theorem accepted_eq (s : State) : accepted s = rootExists s := by
  unfold accepted reference rootExists sqrtNorm norm
  rw [← input_of_bytes]
  simp only [Option.isSome_map, status_eq]

theorem accepted_pair_value (s : State) (h : accepted s = true) :
    reference (inputValue s) = some (fromFp2 (orientedRoot (delta s) (realCandidate s) (imaginaryCandidate s))) := by
  rw [← encode_schedule, ← input_of_bytes]
  unfold fixedSchedule
  dsimp only
  have ok : (power (normValue (inputPair s)) * power (normValue (inputPair s))).beq
      (normValue (inputPair s)) = true := by
    exact (accepted_eq s).symm.trans h
  rw [if_pos ok]
  rfl

theorem accept_enter {base : Address} (c : Invocation base) {s : State}
    (ready : Candidates c s) (h : accepted c.cpu = true) :
    ∃ events, LinkedExecution (imageAt base) s events (acceptStart s) ∧
      events = checkEvent s.pc s.sp :: decodedEvents acceptHead (s.setPC (s.pc+4#64)) := by
  have norm : s.readReg64 .x21 = 1#64 := by
    rw [ready.success, ← accepted_eq, h]
    rfl
  have notZero : s.readReg64 .x21 ≠ 0#64 := norm ▸ (by decide : (1#64 : BitVec 64) ≠ 0#64)
  have edge := branch_at false Reg.x21 68#64 ready.next.pc (by decide : 396 < 2^64) ready.next.live
    (ready.next.context.loaded .wrapper) reject_branch_code
  change LinkedExecution (imageAt base) s [instructionObservation rejectBranch s] (execute rejectBranch s) at edge
  rw [acceptance_branch s notZero] at edge
  have setup := accept_setup s
  have pc : (s.setPC (s.pc + 4#64)).pc = base + 400#64 := by
    change s.pc + 4#64 = _
    rw [ready.next.pc, BitVec.add_assoc]
    rfl
  obtain ⟨events, replay⟩ := fragment_replay acceptance_code.1 pc
    (edge.keeps_code (ready.next.context.loaded .wrapper)) (setup.live.trans ready.next.live)
  have front : LinkedExecution (imageAt base) (s.setPC (s.pc+4#64)) events (acceptStart s) :=
    replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted acceptance_code.1)
  have observation : instructionObservation rejectBranch s = checkEvent s.pc s.sp := by
    change (⟨s.pc, (execute rejectBranch s).pc, s.sp, (execute rejectBranch s).sp,
      dataAccesses rejectBranch s⟩ : InstructionObservation) = _
    rw [acceptance_branch s notZero]
    rfl
  exact ⟨_, edge.append front, by rw [replay.decoded_events, observation]; rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem accept_leave {base : Address} {s : State}
    (pc : s.pc = base + 456#64) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base) s events ((s.writeReg64 .x0 0#64).setPC (s.pc+12#64)) ∧
      events = [checkEvent s.pc s.sp, ⟨s.pc + 4#64, s.pc + 12#64, s.sp, s.sp, []⟩] := by
  let u := execute acceptStatus s
  have upc : u.pc = base + 460#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨events, fragment⟩ := fragment_replay acceptance_code.2.1 pc loaded live
  have front : LinkedExecution (imageAt base) s events u :=
    replay_linked (routine := Image.wrapper) fragment (checkStraightLine_permitted acceptance_code.2.1)
  have dec : (imageAt base .wrapper).fetch u.pc = some (.b 8#64) := by
    have off : (u.pc - base).toNat = 460 := by rw [upc, address_delta]; rfl
    change (((imageAt base .wrapper).readWordOff (u.pc - base).toNat).bind Arm64.decode) = _
    rw [off]
    change decodeAt wrapperImage 460 = some (.b 8#64)
    exact acceptance_code.2.2
  have awake : u.status = .Running := live
  have branchLive : (execute (.b 8#64) u).status = .Running := awake
  have jump : LinkedExecution (imageAt base) u [instructionObservation (.b 8#64) u] (execute (.b 8#64) u) :=
    .step (routine := .wrapper) (.pure (jump_pure 8#64)) awake dec
      (loaded_fetch_of_fetch (front.keeps_code loaded) dec) (.nil _ branchLive)
  change LinkedExecution (imageAt base) u _ (execute (.b 8#64) (execute acceptStatus s)) at jump
  rw [accepted_status] at jump
  have head : instructionObservation acceptStatus s = checkEvent s.pc s.sp := rfl
  have last : instructionObservation (.b 8#64) u = ⟨s.pc+4#64, s.pc+12#64, s.sp, s.sp, []⟩ := by
    change (⟨u.pc, (execute (.b 8#64) u).pc, u.sp, (execute (.b 8#64) u).sp, []⟩ : InstructionObservation) = _
    rw [accepted_jump]
    change (⟨s.pc+4#64, s.pc+4#64+8#64, s.sp, s.sp, []⟩ : InstructionObservation) = _
    rw [BitVec.add_assoc]
    rfl
  refine ⟨_, front.append jump, ?_⟩
  rw [fragment.decoded_events]
  change [instructionObservation acceptStatus s, instructionObservation (.b 8#64) u] = _
  rw [head, last]

end Crypto.BlsFp2Sqrt.ARM64

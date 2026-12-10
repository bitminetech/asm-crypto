import Models.Ed25519ScalarAddImage
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.Ed25519.ScalarAdd.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay linear_pc)
open Crypto.AES128CTR.ARM64 (PublicRegisters publicRegister preservesRegisters instruction_register_frame)

def program (base : BitVec 64) := routineImage instructions base

def code : List Arm64.Instr := (instructions.mapM Crypto.Keccak256.ARM64.decodeChunk).getD []

def publicRegisters : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 30#5]

def publicKeep (r : Nat) : Bool := r < 4 || r == 30

private def extraObservation : Arm64.Instr → Bool
  | .addSubCarry _ _ dst .. | .condSelect _ _ dst .. => decide (dst ≠ .sp)
  | _ => false

private theorem extra_obs {i : Arm64.Instr} {s t : Arm64.State} (extra : extraObservation i = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (liveS : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running)
    (liveT : (Arm64.execInstWithSvc Arm64.noSyscalls i t).status = .Running) :
    instructionObservation i s = instructionObservation i t := by
  have linear : Crypto.Poly1305.ARM64.sequential i = true := by
    cases i <;> simp_all [extraObservation, Crypto.Poly1305.ARM64.sequential, Crypto.Poly1305.ARM64.extraScalar]
  have nextSp (u : Arm64.State) : (Arm64.execInstWithSvc Arm64.noSyscalls i u).sp = u.sp := by
    cases i <;> simp only [extraObservation, Bool.false_eq_true, decide_eq_true_eq] at extra
    all_goals
      simp only [Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execCondSelect]
      repeat' split
      all_goals simp [extra]
  have noMemory (u : Arm64.State) : dataAccesses i u = [] := by
    cases i <;> simp_all [extraObservation, dataAccesses]
  simp only [instructionObservation, linear_pc i linear s liveS, linear_pc i linear t liveT, nextSp, noMemory, pc, sp]

def checkedStep (i : Arm64.Instr) : Bool :=
  (ordinaryObservationForm i || extraObservation i) &&
  (accessRegisters i).all (publicRegister publicRegisters) &&
  (match i with
   | .ret reg => publicRegister publicRegisters reg
   | .bCond .. | .cbz .. => false
   | _ => true) &&
  (preservesRegisters publicKeep i || decide (i = .moveWide .W64 .MOVZ .x0 0 0))

private theorem knownKeep (r : BitVec 5) (known : r ∈ publicRegisters) : publicKeep r.toNat = true := by
  simp only [publicRegisters, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with (rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem observe_step {i : Arm64.Instr} {s t : Arm64.State} (checked : checkedStep i = true)
    (same : PublicRegisters publicRegisters s t)
    (liveS : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running)
    (liveT : (Arm64.execInstWithSvc Arm64.noSyscalls i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧
    PublicRegisters publicRegisters (Arm64.execInstWithSvc Arm64.noSyscalls i s)
      (Arm64.execInstWithSvc Arm64.noSyscalls i t) := by
  simp only [checkedStep, Bool.and_eq_true, Bool.or_eq_true] at checked
  obtain ⟨⟨⟨form, addresses⟩, control⟩, frame⟩ := checked
  have obs : instructionObservation i s = instructionObservation i t := by
    rcases form with ordinary | extra
    · apply ordinary_observation_eq i s t ordinary same.pc same.stack _ _ liveS liveT
      · intro r used
        exact same.agrees r (List.all_eq_true.mp addresses r used)
      · cases i <;> try trivial
        exact same.agrees _ control
    · exact extra_obs extra same.pc same.stack liveS liveT
  refine ⟨obs, ⟨congrArg InstructionObservation.nextPC obs, congrArg InstructionObservation.nextSP obs, ?_⟩⟩
  intro r known
  simp only [Bool.or_eq_true, decide_eq_true_eq] at frame
  rcases frame with frame | rfl
  · rw [(instruction_register_frame publicKeep s i frame).regs r (knownKeep r known),
      (instruction_register_frame publicKeep t i frame).regs r (knownKeep r known)]
    exact same.values r known
  · simp only [publicRegisters, List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with (rfl | rfl | rfl | rfl | rfl) <;>
      simp [Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg,
        Arm64.State.readReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
        Arm64.Reg.lr]
    all_goals exact same.values _ (by simp [publicRegisters])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem verified_code : code.length = 24 ∧ checkStraightLine program 0 code = true ∧
    code.all checkedStep = true := by decide +kernel

theorem actual_run (base : BitVec 64) (s : Arm64.State) (entry : s.pc = base)
    (loaded : (program base).CodeLoaded s.mem) (done : (runDecoded code s).status = .Running) :
    ∃ events, Replay (program base) s code events (runDecoded code s) :=
  fragment_replay verified_code.2.1 (by simpa using entry) loaded done

theorem paired_events {linked : Arm64.Program} {ops : List Arm64.Instr}
    {s t outS outT : Arm64.State} {eventsA eventsB : List InstructionObservation}
    (a : Replay linked s ops eventsA outS) (b : Replay linked t ops eventsB outT)
    (same : PublicRegisters publicRegisters s t) (checked : ops.all checkedStep = true) :
    eventsA = eventsB := by
  induction a generalizing t outT eventsB with
  | nil _ _ => cases b; rfl
  | step _ _ _ later ih =>
    cases b with
    | step _ _ _ other =>
      simp only [List.all_cons, Bool.and_eq_true] at checked
      obtain ⟨event, ready⟩ := observe_step checked.1 same later.running other.running
      exact congrArg₂ List.cons event (ih other ready checked.2)

theorem public_trace {base : BitVec 64} {s t : Arm64.State} {eventsA eventsB : List InstructionObservation}
    (a : Replay (program base) s code eventsA (runDecoded code s))
    (b : Replay (program base) t code eventsB (runDecoded code t))
    (same : PublicRegisters publicRegisters s t) : eventsA = eventsB :=
  paired_events a b same verified_code.2.2

end Crypto.Ed25519.ScalarAdd.ARM64

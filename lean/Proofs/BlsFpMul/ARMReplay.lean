import Proofs.BlsFpMul.ARMSerial
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsFpMul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine routineImage fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public nativeSaved)

def image (base : BitVec 64) : Arm64.Program := routineImage arm64Instructions base

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem image_decodes : checkStraightLine image 0 code = true := by decide +kernel

open Crypto.AES128CTR.ARM64 (publicRegister preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)

inductive Phase
  | entry
  | rounds
  | restore
  deriving DecidableEq

def publicArgs : Phase → List (BitVec 5)
  | .entry => [0, 1, 2, 30]
  | .rounds => [0, 2, 20, 30]
  | .restore => [0, 2, 30]

def publicKeep (phase : Phase) (r : Nat) : Bool :=
  (publicArgs phase).contains (BitVec.ofNat 5 r)

private theorem public_saved (phase : Phase) (r : BitVec 5)
    (h : r ∈ publicArgs phase) : publicKeep phase r.toNat = true := by
  simpa [publicKeep] using (List.contains_iff_mem.mpr h)

def publicControl (constants : Phase) : Arm64.Instr → Bool
  | .ret r => publicRegister (publicArgs constants) r
  | .bCond .. | .cbz .. => false
  | _ => true

private def publicScalar : Arm64.Instr → Bool
  | .addSubCarry _ _ dst _ _ | .dataProc3 _ _ dst _ _ _ | .condSelect _ _ dst _ _ _ =>
    decide (dst ≠ .sp)
  | _ => false

set_option maxRecDepth 12000 in
private theorem scalar_sp (i : Arm64.Instr) (valid : publicScalar i = true) (s : Arm64.State) :
    (execute i s).sp = s.sp := by
  cases i <;> simp only [publicScalar, Bool.false_eq_true, decide_eq_true_eq] at valid
  all_goals cases ‹Arm64.Reg› <;> simp_all [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execCondSelect, Arm64.execDataProc3, Arm64.State.writeReg]
  all_goals repeat' split <;> simp_all

private theorem scalar_sequential (i : Arm64.Instr) (valid : publicScalar i = true) :
    Crypto.Poly1305.ARM64.sequential i = true := by
  cases i <;> simp only [publicScalar, Bool.false_eq_true] at valid
  all_goals rfl

private def stackAdjustment : Arm64.Instr → Bool
  | .addSubImm .W64 _ .sp .sp _ _ => true
  | _ => false

private theorem adjustment_observation (i : Arm64.Instr) (valid : stackAdjustment i = true)
    (s t : Arm64.State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation i s = instructionObservation i t := by
  cases i <;> simp only [stackAdjustment, Bool.false_eq_true] at valid
  rename_i width op dst src imm shift
  cases width <;> cases dst <;> cases src <;> simp only [stackAdjustment, Bool.false_eq_true] at valid
  exact sp_immediate_observation_eq op imm shift s t pc sp

private theorem public_observation (i : Arm64.Instr) (s t : Arm64.State)
    (form : (ordinaryObservationForm i = true ∨ publicScalar i = true) ∨ stackAdjustment i = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (addresses : RegistersAgree (accessRegisters i) s t) (control : ControlAgree i s t)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t := by
  rcases form with (ordinary | extra) | adjustment
  · exact ordinary_observation_eq i s t ordinary pc sp addresses control liveS liveT
  · have linear := scalar_sequential i extra
    have pS := Crypto.Poly1305.ARM64.linear_pc i linear s liveS
    have pT := Crypto.Poly1305.ARM64.linear_pc i linear t liveT
    have sS := scalar_sp i extra s
    have sT := scalar_sp i extra t
    unfold execute at sS sT
    simp only [instructionObservation, pS, pT, sS, sT, pc, sp, dataAccesses_eq_of_registers i s t addresses]

  · exact adjustment_observation i adjustment s t pc sp

def publicInstruction (before after : Phase) (i : Arm64.Instr) : Bool :=
  (ordinaryObservationForm i || publicScalar i || stackAdjustment i) && (accessRegisters i).all (publicRegister (publicArgs before)) &&
    publicControl before i && preservesRegisters (publicKeep after) i

set_option maxRecDepth 12000 in
private theorem public_step {before after : Phase} (i : Arm64.Instr) (s t : Arm64.State)
    (same : PublicRegisters (publicArgs before) s t) (checked : publicInstruction before after i = true)
    (subset : ∀ r ∈ publicArgs after, r ∈ publicArgs before)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧ PublicRegisters (publicArgs after) (execute i s) (execute i t) := by
  simp only [publicInstruction, Bool.and_eq_true, Bool.or_eq_true] at checked
  obtain ⟨⟨⟨form, mem⟩, control⟩, kept⟩ := checked
  have addresses : RegistersAgree (accessRegisters i) s t :=
    fun r h => same.agrees r (List.all_eq_true.mp mem r h)
  have next : ControlAgree i s t := by
    cases i <;> simp only [ControlAgree, publicControl, Bool.false_eq_true] at control ⊢
    exact same.agrees _ control
  have obs := public_observation i s t form same.pc same.stack addresses next liveS liveT
  refine ⟨obs, ⟨congrArg InstructionObservation.nextPC obs, congrArg InstructionObservation.nextSP obs, ?_⟩⟩
  intro r used
  have left := instruction_register_frame (publicKeep after) s i kept
  have right := instruction_register_frame (publicKeep after) t i kept
  exact (left.regs r (public_saved after r used)).trans ((same.values r (subset r used)).trans
    (right.regs r (public_saved after r used)).symm)

private def establishesConstant : Arm64.Instr → Bool
  | .adr false (.gpr r) _ => decide (r = 20#5)
  | _ => false

private theorem transfer_never_reads_flags (i : Arm64.Instr) (h : establishesConstant i) :
    Crypto.AES128CTR.ARM64.needsFlags [i] = false := by
  cases i <;> simp_all [establishesConstant, Crypto.AES128CTR.ARM64.needsFlags]

private def endsConstant : Arm64.Instr → Bool
  | .ldp _ _ _ (.gpr r) _ => decide (r = 20#5)
  | _ => false

private def advancePublic (before : Phase) (i : Arm64.Instr) :=
  if endsConstant i then .restore else before

private theorem advance_subset (before : Phase) (i : Arm64.Instr) (r : BitVec 5)
    (held : r ∈ publicArgs (advancePublic before i)) : r ∈ publicArgs before := by
  unfold advancePublic at held
  split at held
  · cases before <;> simp [publicArgs] at held ⊢ <;> tauto
  · exact held

private def checkPublic : Phase → List Arm64.Instr → Bool
  | _, [] => true
  | phase, i :: tail =>
      if establishesConstant i then
        Crypto.AES128CTR.ARM64.checkPublicTransfer (publicArgs phase) (publicArgs .rounds) i false &&
          checkPublic .rounds tail
      else publicInstruction phase (advancePublic phase i) i && checkPublic (advancePublic phase i) tail

set_option maxRecDepth 12000 in
private theorem trace_of_public {img : Arm64.Program} {s t outS outT : Arm64.State}
    {ops : List Arm64.Instr} {eventsS eventsT : List InstructionObservation}
    (walkS : Replay img s ops eventsS outS) (walkT : Replay img t ops eventsT outT)
    {constants : Phase} (same : PublicRegisters (publicArgs constants) s t)
    (checked : checkPublic constants ops = true) : eventsS = eventsT := by
  induction walkS generalizing t outT eventsT constants with
  | nil => cases walkT; rfl
  | @step _ _ i _ _ _ _ _ restS ih =>
    cases walkT with
    | step _ _ _ restT =>
      by_cases transfer : establishesConstant i
      · simp only [checkPublic, if_pos transfer, Bool.and_eq_true] at checked
        obtain ⟨heads, after, _⟩ := Crypto.AES128CTR.ARM64.public_transfer (tail := [])
          same (fun h => by rw [transfer_never_reads_flags i transfer] at h; cases h) checked.1 restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2)
      · simp only [checkPublic, if_neg transfer, Bool.and_eq_true] at checked
        obtain ⟨heads, after⟩ := public_step _ _ _ same checked.1 (advance_subset constants i) restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem public_trace {base : BitVec 64} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (image base) s code eventsS outS)
    (walkT : Replay (image base) t code eventsT outT)
    (same : PublicRegisters (publicArgs .entry) s t) : eventsS = eventsT :=
  trace_of_public walkS walkT same (by decide +kernel)

end Crypto.BlsFpMul.ARM64

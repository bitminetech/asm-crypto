import Proofs.Ed25519FeMul.ARM64Replay

namespace Crypto.Ed25519.FeMul.ARM64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

open Crypto.AES128CTR.ARM64 (publicRegister preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)

def publicArgs : List (BitVec 5) := [0, 1, 2, 16, 30]

def publicKeep (r : Nat) : Bool := decide (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 16 ∨ r = 30)

private theorem public_saved (r : BitVec 5) (h : r ∈ publicArgs) : publicKeep r.toNat = true := by
  simp only [publicArgs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> subst r <;> decide

def publicControl : Arm64.Instr → Bool
  | .ret r => publicRegister publicArgs r
  | .bCond .. | .cbz .. => false
  | _ => true

private def publicScalar : Arm64.Instr → Bool
  | .addSubCarry _ _ dst _ _ | .dataProc3 _ _ dst _ _ _ | .condSelect _ _ dst _ _ _ =>
    decide (dst ≠ .sp)
  | _ => false

set_option maxRecDepth 16384 in
private theorem scalar_sp (i : Arm64.Instr) (valid : publicScalar i = true) (s : Arm64.State) :
    (execute i s).sp = s.sp := by
  cases i <;> simp only [publicScalar, Bool.false_eq_true, decide_eq_true_eq] at valid
  all_goals cases ‹Arm64.Reg› <;> simp_all [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execDataProc3, Arm64.execCondSelect, Arm64.State.writeReg]
  all_goals repeat' split <;> simp_all

private theorem scalar_sequential (i : Arm64.Instr) (valid : publicScalar i = true) :
    Crypto.Poly1305.ARM64.sequential i = true := by
  cases i <;> simp only [publicScalar, Bool.false_eq_true] at valid
  all_goals rfl

def publicStackImmediate : Arm64.Instr → Bool
  | .addSubImm .W64 _ .sp .sp _ _ => true
  | _ => false

private theorem stack_observation (i : Arm64.Instr) (h : publicStackImmediate i = true)
    (s t : Arm64.State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation i s = instructionObservation i t := by
  cases i <;> try contradiction
  rename_i w op dst src imm shift
  cases w <;> cases dst <;> cases src <;> try contradiction
  exact sp_immediate_observation_eq op imm shift s t pc sp

private theorem public_observation (i : Arm64.Instr) (s t : Arm64.State)
    (form : (ordinaryObservationForm i = true ∨ publicScalar i = true) ∨ publicStackImmediate i = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (addresses : RegistersAgree (accessRegisters i) s t) (control : ControlAgree i s t)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t := by
  rcases form with (ordinary | extra) | stack
  · exact ordinary_observation_eq i s t ordinary pc sp addresses control liveS liveT
  · have linear := scalar_sequential i extra
    have pS := Crypto.Poly1305.ARM64.linear_pc i linear s liveS
    have pT := Crypto.Poly1305.ARM64.linear_pc i linear t liveT
    have sS := scalar_sp i extra s
    have sT := scalar_sp i extra t
    unfold execute at sS sT
    simp only [instructionObservation, pS, pT, sS, sT, pc, sp, dataAccesses_eq_of_registers i s t addresses]
  · exact stack_observation i stack s t pc sp

def publicInstruction (i : Arm64.Instr) : Bool :=
  (ordinaryObservationForm i || publicScalar i || publicStackImmediate i) && (accessRegisters i).all (publicRegister publicArgs) &&
    publicControl i && preservesRegisters publicKeep i || (!Crypto.AES128CTR.ARM64.needsFlags [i] && Crypto.AES128CTR.ARM64.checkPublicStep publicArgs i false)

set_option maxRecDepth 16384 in
private theorem public_step (i : Arm64.Instr) (s t : Arm64.State)
    (same : PublicRegisters publicArgs s t) (checked : publicInstruction i = true)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧ PublicRegisters publicArgs (execute i s) (execute i t) := by
  simp only [publicInstruction, Bool.or_eq_true] at checked
  rcases checked with checked | general
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at checked
    obtain ⟨⟨⟨form, mem⟩, control⟩, kept⟩ := checked
    have addresses : RegistersAgree (accessRegisters i) s t :=
      fun r h => same.agrees r (List.all_eq_true.mp mem r h)
    have next : ControlAgree i s t := by
      cases i <;> simp only [ControlAgree, publicControl, Bool.false_eq_true] at control ⊢
      all_goals try trivial
      exact same.agrees _ control
    have obs := public_observation i s t form same.pc same.stack addresses next liveS liveT
    refine ⟨obs, ⟨congrArg InstructionObservation.nextPC obs, congrArg InstructionObservation.nextSP obs, ?_⟩⟩
    intro r used
    have left := instruction_register_frame publicKeep s i kept
    have right := instruction_register_frame publicKeep t i kept
    exact (left.regs r (public_saved r used)).trans ((same.values r used).trans
      (right.regs r (public_saved r used)).symm)

  · simp only [Bool.and_eq_true, Bool.not_eq_true] at general
    obtain ⟨obs, next, _⟩ := Crypto.AES128CTR.ARM64.public_transfer (tail := []) same
      (by intro h; simp_all) general.2 liveS liveT
    exact ⟨obs, next⟩

set_option maxRecDepth 16384 in
private theorem trace_of_public {img : Arm64.Program} {s t outS outT : Arm64.State}
    {ops : List Arm64.Instr} {eventsS eventsT : List InstructionObservation}
    (walkS : Replay img s ops eventsS outS) (walkT : Replay img t ops eventsT outT)
    (same : PublicRegisters publicArgs s t) (checked : ops.all publicInstruction = true) :
    eventsS = eventsT := by
  induction walkS generalizing t outT eventsT with
  | nil => cases walkT; rfl
  | step _ _ _ rest ih =>
    cases walkT with
    | step _ _ _ other =>
      simp only [List.all_cons, Bool.and_eq_true] at checked
      obtain ⟨heads, after⟩ := public_step _ _ _ same checked.1 rest.running other.running
      exact congrArg₂ List.cons heads (ih other after checked.2)

def initialArgs : List (BitVec 5) := [0, 1, 2, 30]

private theorem first_step (s t : Arm64.State) (same : PublicRegisters initialArgs s t)
    (liveS : (execute (.addSubImm .W64 .SUB .sp .sp 64#12 false) s).status = .Running)
    (liveT : (execute (.addSubImm .W64 .SUB .sp .sp 64#12 false) t).status = .Running) :
    let i := Arm64.Instr.addSubImm .W64 .SUB .sp .sp 64#12 false
    instructionObservation i s = instructionObservation i t ∧ PublicRegisters initialArgs (execute i s) (execute i t) := by
  have obs := stack_observation (.addSubImm .W64 .SUB .sp .sp 64#12 false) (by decide) s t same.pc same.stack
  refine ⟨obs, ⟨congrArg InstructionObservation.nextPC obs, congrArg InstructionObservation.nextSP obs, ?_⟩⟩
  intro r hr
  have left := instruction_register_frame (fun _ => true) s (.addSubImm .W64 .SUB .sp .sp 64#12 false) (by decide)
  have right := instruction_register_frame (fun _ => true) t (.addSubImm .W64 .SUB .sp .sp 64#12 false) (by decide)
  exact (left.regs r rfl).trans ((same.values r hr).trans (right.regs r rfl).symm)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem public_trace {base : BitVec 64} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (image base) s program eventsS outS)
    (walkT : Replay (image base) t program eventsT outT)
    (same : PublicRegisters initialArgs s t) : eventsS = eventsT := by
  unfold program at walkS walkT
  cases walkS with
  | step _ _ _ restS =>
    cases walkT with
    | step _ _ _ restT =>
      obtain ⟨first, after⟩ := first_step _ _ same restS.running restT.running
      cases restS with
      | step _ _ _ tailS =>
        cases restT with
        | step _ _ _ tailT =>
          obtain ⟨second, next, _⟩ := Crypto.AES128CTR.ARM64.public_transfer (tail := []) (outputs := publicArgs) after
            (by simp [Crypto.AES128CTR.ARM64.needsFlags, Crypto.X25519.Mul.ARM64.mov]) (by decide +kernel) tailS.running tailT.running
          have tail := trace_of_public tailS tailT next (by decide +kernel)
          exact congrArg₂ List.cons first (congrArg₂ List.cons second tail)

end Crypto.Ed25519.FeMul.ARM64

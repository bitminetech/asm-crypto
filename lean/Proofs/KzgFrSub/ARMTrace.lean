import Proofs.KzgFrSub.ARMSerial
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.Kzg.FrSub.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

def program (base : BitVec 64) : Arm64.Program := routineImage arm64Instructions base

open Crypto.AES128CTR.ARM64 (publicRegister preservesRegisters instruction_register_frame)

def publicArgsFor (constantReg : BitVec 5) (constants : Bool) : List (BitVec 5) :=
  if constants then [0, 1, 2, constantReg, 30] else [0, 1, 2, 30]

def publicKeep (constantReg : BitVec 5) (constants : Bool) (r : Nat) : Bool :=
  (publicArgsFor constantReg constants).contains (BitVec.ofNat 5 r)

private theorem public_saved (constantReg : BitVec 5) (constants : Bool) (r : BitVec 5)
    (h : r ∈ publicArgsFor constantReg constants) : publicKeep constantReg constants r.toNat = true := by
  simpa [publicKeep] using (List.contains_iff_mem.mpr h)

def publicControl (constantReg : BitVec 5) (constants : Bool) : Arm64.Instr → Bool
  | .ret r => publicRegister (publicArgsFor constantReg constants) r
  | .bCond .. | .cbz .. => false
  | _ => true

private def publicScalar : Arm64.Instr → Bool
  | .addSubCarry _ _ dst _ _ | .condSelect _ _ dst _ _ _ =>
    decide (dst ≠ .sp)
  | _ => false

set_option maxRecDepth 8192 in
private theorem scalar_sp (i : Arm64.Instr) (valid : publicScalar i = true) (s : Arm64.State) :
    (Crypto.ChaCha20.ARM64.execute i s).sp = s.sp := by
  cases i <;> simp only [publicScalar, Bool.false_eq_true, decide_eq_true_eq] at valid
  all_goals cases ‹Arm64.Reg› <;> simp_all [Crypto.ChaCha20.ARM64.execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execCondSelect, Arm64.State.writeReg]
  all_goals repeat' split <;> simp_all

private theorem scalar_sequential (i : Arm64.Instr) (valid : publicScalar i = true) :
    Crypto.Poly1305.ARM64.sequential i = true := by
  cases i <;> simp only [publicScalar, Bool.false_eq_true] at valid
  all_goals rfl

private theorem public_observation (i : Arm64.Instr) (s t : Arm64.State)
    (form : ordinaryObservationForm i = true ∨ publicScalar i = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (addresses : RegistersAgree (accessRegisters i) s t) (control : ControlAgree i s t)
    (liveS : (Crypto.ChaCha20.ARM64.execute i s).status = .Running) (liveT : (Crypto.ChaCha20.ARM64.execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t := by
  rcases form with ordinary | extra
  · exact ordinary_observation_eq i s t ordinary pc sp addresses control liveS liveT
  · have linear := scalar_sequential i extra
    have pS := Crypto.Poly1305.ARM64.linear_pc i linear s liveS
    have pT := Crypto.Poly1305.ARM64.linear_pc i linear t liveT
    have sS := scalar_sp i extra s
    have sT := scalar_sp i extra t
    unfold Crypto.ChaCha20.ARM64.execute at sS sT
    simp only [instructionObservation, pS, pT, sS, sT, pc, sp, dataAccesses_eq_of_registers i s t addresses]

def publicInstruction (constantReg : BitVec 5) (constants : Bool) (i : Arm64.Instr) : Bool :=
  (ordinaryObservationForm i || publicScalar i) && (accessRegisters i).all (publicRegister (publicArgsFor constantReg constants)) &&
    publicControl constantReg constants i && preservesRegisters (publicKeep constantReg constants) i

set_option maxRecDepth 8192 in
private theorem public_step {constantReg : BitVec 5} {constants : Bool} (i : Arm64.Instr) (s t : Arm64.State)
    (same : PublicRegisters (publicArgsFor constantReg constants) s t) (checked : publicInstruction constantReg constants i = true)
    (liveS : (Crypto.ChaCha20.ARM64.execute i s).status = .Running) (liveT : (Crypto.ChaCha20.ARM64.execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧ PublicRegisters (publicArgsFor constantReg constants) (Crypto.ChaCha20.ARM64.execute i s) (Crypto.ChaCha20.ARM64.execute i t) := by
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
  have left := instruction_register_frame (publicKeep constantReg constants) s i kept
  have right := instruction_register_frame (publicKeep constantReg constants) t i kept
  exact (left.regs r (public_saved constantReg constants r used)).trans ((same.values r used).trans
    (right.regs r (public_saved constantReg constants r used)).symm)

private def establishesConstant (constantReg : BitVec 5) : Arm64.Instr → Bool
  | .adr false (.gpr r) _ => decide (r = constantReg)
  | _ => false

private def resetsInput : Arm64.Instr → Bool
  | .moveWide .W64 .MOVZ (.gpr r) _ _ => decide (r = 0#5)
  | _ => false

private theorem transfer_never_reads_flags (constantReg : BitVec 5) (i : Arm64.Instr) (h : establishesConstant constantReg i = true ∨ resetsInput i = true) :
    Crypto.AES128CTR.ARM64.needsFlags [i] = false := by
  cases i <;> simp_all [establishesConstant, resetsInput, Crypto.AES128CTR.ARM64.needsFlags]

private def checkPublic (constantReg : BitVec 5) : Bool → List Arm64.Instr → Bool
  | _, [] => true
  | constants, i :: tail =>
      if establishesConstant constantReg i || resetsInput i then
        Crypto.AES128CTR.ARM64.checkPublicTransfer (publicArgsFor constantReg constants) (publicArgsFor constantReg true) i false &&
          checkPublic constantReg true tail
      else publicInstruction constantReg constants i && checkPublic constantReg constants tail

set_option maxRecDepth 8192 in
theorem trace_of_public_for {constantReg : BitVec 5} {img : Arm64.Program} {s t outS outT : Arm64.State}
    {ops : List Arm64.Instr} {eventsS eventsT : List InstructionObservation}
    (walkS : Replay img s ops eventsS outS) (walkT : Replay img t ops eventsT outT)
    {constants : Bool} (same : PublicRegisters (publicArgsFor constantReg constants) s t)
    (checked : checkPublic constantReg constants ops = true) : eventsS = eventsT := by
  induction walkS generalizing t outT eventsT constants with
  | nil => cases walkT; rfl
  | @step _ _ i _ _ _ _ _ restS ih =>
    cases walkT with
    | step _ _ _ restT =>
      by_cases transfer : establishesConstant constantReg i = true ∨ resetsInput i = true
      · simp only [checkPublic, Bool.or_eq_true_iff.mpr transfer, if_true, decide_true, Bool.and_eq_true] at checked
        obtain ⟨heads, after, _⟩ := Crypto.AES128CTR.ARM64.public_transfer (tail := [])
          same (fun h => by rw [transfer_never_reads_flags constantReg i transfer] at h; cases h) checked.1 restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2)
      · have disabled : (establishesConstant constantReg i || resetsInput i) = false := Bool.eq_false_iff.mpr (fun h => transfer (Bool.or_eq_true_iff.mp h))
        simp only [checkPublic, disabled, Bool.false_eq_true, if_false, Bool.and_eq_true] at checked
        obtain ⟨heads, after⟩ := public_step _ _ _ same checked.1 restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2)


abbrev publicArgs (constants : Bool) : List (BitVec 5) := publicArgsFor 12 constants

set_option maxRecDepth 8192 in
theorem trace_of_public {img : Arm64.Program} {s t outS outT : Arm64.State}
    {ops : List Arm64.Instr} {eventsS eventsT : List InstructionObservation}
    (walkS : Replay img s ops eventsS outS) (walkT : Replay img t ops eventsT outT)
    {constants : Bool} (same : PublicRegisters (publicArgs constants) s t)
    (checked : checkPublic 12 constants ops = true) : eventsS = eventsT :=
  trace_of_public_for walkS walkT same checked

set_option maxRecDepth 8192 in
theorem public_trace {base : BitVec 64} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (program base) s code eventsS outS)
    (walkT : Replay (program base) t code eventsT outT)
    (same : PublicRegisters (publicArgs false) s t) : eventsS = eventsT :=
  trace_of_public walkS walkT same (by decide +kernel)

end Crypto.Kzg.FrSub.ARM64

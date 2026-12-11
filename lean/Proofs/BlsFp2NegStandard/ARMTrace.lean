import Proofs.BlsFp2NegStandard.ARMCode
import Proofs.BlsFpNeg.ARM64Replay

namespace Crypto.BlsFp2NegStandard.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters publicRegister preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpNeg.ARM64 (publicArgs publicKeep publicControl publicInstruction)

private theorem public_saved (constants : Bool) (r : BitVec 5)
    (h : r ∈ publicArgs constants) : publicKeep constants r.toNat = true := by
  simpa [publicKeep] using (List.contains_iff_mem.mpr h)

private def publicScalar : Arm64.Instr → Bool
  | .addSubCarry _ _ dst _ _ | .condSelect _ _ dst _ _ _ =>
    decide (dst ≠ .sp)
  | _ => false

set_option maxRecDepth 8192 in
private theorem scalar_sp (i : Arm64.Instr) (valid : publicScalar i = true) (s : Arm64.State) :
    (execute i s).sp = s.sp := by
  cases i <;> simp only [publicScalar, Bool.false_eq_true, decide_eq_true_eq] at valid
  all_goals cases ‹Arm64.Reg› <;> simp_all [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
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
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t := by
  rcases form with ordinary | extra
  · exact ordinary_observation_eq i s t ordinary pc sp addresses control liveS liveT
  · have linear := scalar_sequential i extra
    have pS := Crypto.Poly1305.ARM64.linear_pc i linear s liveS
    have pT := Crypto.Poly1305.ARM64.linear_pc i linear t liveT
    have sS := scalar_sp i extra s
    have sT := scalar_sp i extra t
    unfold execute at sS sT
    simp only [instructionObservation, pS, pT, sS, sT, pc, sp, dataAccesses_eq_of_registers i s t addresses]

set_option maxRecDepth 8192 in
private theorem public_step {constants : Bool} (i : Arm64.Instr) (s t : Arm64.State)
    (same : PublicRegisters (publicArgs constants) s t) (checked : publicInstruction constants i = true)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧ PublicRegisters (publicArgs constants) (execute i s) (execute i t) := by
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
  have left := instruction_register_frame (publicKeep constants) s i kept
  have right := instruction_register_frame (publicKeep constants) t i kept
  exact (left.regs r (public_saved constants r used)).trans ((same.values r used).trans
    (right.regs r (public_saved constants r used)).symm)

private def establishesConstant : Arm64.Instr → Bool
  | .adr false (.gpr r) _ => decide (r = 16#5)
  | _ => false

private theorem transfer_never_reads_flags (i : Arm64.Instr) (h : establishesConstant i) :
    Crypto.AES128CTR.ARM64.needsFlags [i] = false := by
  cases i <;> simp_all [establishesConstant, Crypto.AES128CTR.ARM64.needsFlags]

private def checkPublic : Bool → List Arm64.Instr → Bool
  | _, [] => true
  | constants, i :: tail =>
      if establishesConstant i ∨ i = setStatus then
        Crypto.AES128CTR.ARM64.checkPublicTransfer (publicArgs constants) (publicArgs true) i false &&
          checkPublic true tail
      else publicInstruction constants i && checkPublic constants tail

set_option maxRecDepth 8192 in
private theorem trace_of_public {img : Arm64.Program} {s t outS outT : Arm64.State}
    {ops : List Arm64.Instr} {eventsS eventsT : List InstructionObservation}
    (walkS : Replay img s ops eventsS outS) (walkT : Replay img t ops eventsT outT)
    {constants : Bool} (same : PublicRegisters (publicArgs constants) s t)
    (checked : checkPublic constants ops = true) : eventsS = eventsT := by
  induction walkS generalizing t outT eventsT constants with
  | nil => cases walkT; rfl
  | @step _ _ i _ _ _ _ _ restS ih =>
    cases walkT with
    | step _ _ _ restT =>
      by_cases transfer : establishesConstant i ∨ i = setStatus
      · simp only [checkPublic, if_pos transfer, Bool.and_eq_true] at checked
        obtain ⟨heads, after, _⟩ := Crypto.AES128CTR.ARM64.public_transfer (tail := [])
          same (fun h => by
            have noFlags : Crypto.AES128CTR.ARM64.needsFlags [i] = false := by
              rcases transfer with address | rfl
              · exact transfer_never_reads_flags i address
              · decide +kernel
            rw [noFlags] at h
            cases h) checked.1 restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2)
      · simp only [checkPublic, if_neg transfer, Bool.and_eq_true] at checked
        obtain ⟨heads, after⟩ := public_step _ _ _ same checked.1 restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2)

theorem public_trace {img : Arm64.Program} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay img s code eventsS outS) (walkT : Replay img t code eventsT outT)
    (same : PublicRegisters (publicArgs false) s t) : eventsS = eventsT :=
  trace_of_public walkS walkT same (by decide +kernel)

end Crypto.BlsFp2NegStandard.ARM64

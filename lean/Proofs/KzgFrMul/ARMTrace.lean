import Proofs.KzgFrMul.ARMCode
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.Kzg.FrMul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

def program (base : BitVec 64) : Arm64.Program := routineImage arm64Instructions base

open Crypto.AES128CTR.ARM64 (publicRegister preservesRegisters instruction_register_frame)

def publicArgs (constants : Bool) : List (BitVec 5) :=
  if constants then [0, 2, 14, 30] else [0, 1, 2, 30]

def publicKeep (constants : Bool) (r : Nat) : Bool :=
  (publicArgs constants).contains (BitVec.ofNat 5 r)

private theorem public_saved (constants : Bool) (r : BitVec 5)
    (h : r ∈ publicArgs constants) : publicKeep constants r.toNat = true := by
  simpa [publicKeep] using (List.contains_iff_mem.mpr h)

def publicControl (constants : Bool) : Arm64.Instr → Bool
  | .ret r => publicRegister (publicArgs constants) r
  | .bCond .. | .cbz .. => false
  | _ => true

private def publicScalar : Arm64.Instr → Bool
  | .addSubCarry _ _ dst _ _ | .condSelect _ _ dst _ _ _ | .dataProc3 _ _ dst _ _ _ =>
    decide (dst ≠ .sp)
  | _ => false

set_option maxRecDepth 8192 in
private theorem scalar_sp (i : Arm64.Instr) (valid : publicScalar i = true) (s : Arm64.State) :
    (Crypto.ChaCha20.ARM64.execute i s).sp = s.sp := by
  cases i <;> simp only [publicScalar, Bool.false_eq_true, decide_eq_true_eq] at valid
  all_goals cases ‹Arm64.Reg› <;> simp_all [Crypto.ChaCha20.ARM64.execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
    Arm64.execCondSelect, Arm64.execDataProc3, Arm64.State.writeReg]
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

def publicInstruction (constants : Bool) (i : Arm64.Instr) : Bool :=
  (ordinaryObservationForm i || publicScalar i) && (accessRegisters i).all (publicRegister (publicArgs constants)) &&
    publicControl constants i && preservesRegisters (publicKeep constants) i

set_option maxRecDepth 8192 in
private theorem public_step {constants : Bool} (i : Arm64.Instr) (s t : Arm64.State)
    (same : PublicRegisters (publicArgs constants) s t) (checked : publicInstruction constants i = true)
    (liveS : (Crypto.ChaCha20.ARM64.execute i s).status = .Running) (liveT : (Crypto.ChaCha20.ARM64.execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧ PublicRegisters (publicArgs constants) (Crypto.ChaCha20.ARM64.execute i s) (Crypto.ChaCha20.ARM64.execute i t) := by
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
  | .adr false (.gpr r) _ => decide (r = 14#5)
  | _ => false

private theorem transfer_never_reads_flags (i : Arm64.Instr) (h : establishesConstant i) :
    Crypto.AES128CTR.ARM64.needsFlags [i] = false := by
  cases i <;> simp_all [establishesConstant, Crypto.AES128CTR.ARM64.needsFlags]

private def checkPublic : Bool → List Arm64.Instr → Bool
  | _, [] => true
  | constants, i :: tail =>
      if establishesConstant i then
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
      by_cases transfer : establishesConstant i
      · simp only [checkPublic, if_pos transfer, Bool.and_eq_true] at checked
        obtain ⟨heads, after, _⟩ := Crypto.AES128CTR.ARM64.public_transfer (tail := [])
          same (fun h => by rw [transfer_never_reads_flags i transfer] at h; cases h) checked.1 restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2)
      · simp only [checkPublic, if_neg transfer, Bool.and_eq_true] at checked
        obtain ⟨heads, after⟩ := public_step _ _ _ same checked.1 restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2)

theorem checkStack (s : Arm64.State) (ops : List Arm64.Instr)
    (safe : ops.all (fun i => stackPreservingInstruction i || publicScalar i) = true) :
    (runDecoded ops s).sp = s.sp := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at safe
    change (runDecoded tail (Arm64.execInstWithSvc Arm64.noSyscalls i s)).sp = s.sp
    rw [ih _ safe.2]
    rcases safe.1 with ordinary | extra
    · exact stack_preserving_sp i s ordinary
    · exact scalar_sp i extra s

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem stack_preserved (s : Arm64.State) : (runDecoded code s).sp = s.sp :=
  checkStack s code (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem public_trace {base : BitVec 64} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (program base) s code eventsS outS)
    (walkT : Replay (program base) t code eventsT outT)
    (same : PublicRegisters (publicArgs false) s t) : eventsS = eventsT :=
  trace_of_public walkS walkT same (by decide +kernel)

end Crypto.Kzg.FrMul.ARM64

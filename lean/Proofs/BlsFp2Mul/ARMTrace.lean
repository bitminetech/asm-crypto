import Proofs.BlsFp2Mul.ARMCode
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters publicRegister preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)

def image (base : BitVec 64) : Arm64.Program := Crypto.HMACSHA256.ARM64.programAt ⟨0, arm64Bytes⟩ base

def publicEntry : List (BitVec 5) := [0, 1, 2, 30]

private def straightControl : Arm64.Instr → Bool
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


private def isAddressTransfer : Arm64.Instr → Bool
  | .adr .. => true
  | .logicalShift _ _ (.gpr r) .. => decide (r = 25#5 ∨ r = 26#5 ∨ r = 28#5)
  | .addSubImm _ _ (.gpr r) .. => decide (r = 25#5)
  | _ => false

private def regList : List (BitVec 5) := [0, 1, 2, 25, 26, 27, 28, 30]

private def transferOutputs (known : List (BitVec 5)) (i : Arm64.Instr) : List (BitVec 5) :=
  regList.filter (fun r => ((resultSources i r).map (List.all · (publicRegister known))).getD false)

private def holds (keep : List (BitVec 5)) (i : Arm64.Instr) : List (BitVec 5) :=
  keep.filter fun r => preservesRegisters (fun n => decide (n = r.toNat)) i

private def keepMask (keep : List (BitVec 5)) (n : Nat) : Bool := keep.contains (BitVec.ofNat 5 n)

private theorem retained_mem (old : List (BitVec 5)) (i : Arm64.Instr) (r : BitVec 5)
    (h : r ∈ holds old i) : r ∈ old :=
  (List.mem_filter.mp h).1

private def returnPublic (known : List (BitVec 5)) : Arm64.Instr → Bool
  | .ret r => publicRegister known r
  | _ => true

def checkPublic : List (BitVec 5) → List Arm64.Instr → Bool
  | _, [] => true
  | known, i :: tail =>
      straightControl i &&
        if isAddressTransfer i then
          Crypto.AES128CTR.ARM64.checkPublicTransfer known (transferOutputs known i) i false &&
            checkPublic (transferOutputs known i) tail
        else
          (ordinaryObservationForm i || publicScalar i || stackAdjustment i) &&
            (accessRegisters i).all (publicRegister known) &&
            returnPublic known i &&
            preservesRegisters (keepMask (holds known i)) i &&
            checkPublic (holds known i) tail

private theorem no_flags (i : Arm64.Instr) (h : straightControl i = true) :
    Crypto.AES128CTR.ARM64.needsFlags [i] = false := by
  cases i <;> simp_all [straightControl, Crypto.AES128CTR.ARM64.needsFlags]

private theorem nonordinary_step (i : Arm64.Instr) (s t : Arm64.State) (known : List (BitVec 5))
    (same : PublicRegisters known s t) (control : straightControl i = true)
    (form : (ordinaryObservationForm i = true ∨ publicScalar i = true) ∨ stackAdjustment i = true)
    (mem : (accessRegisters i).all (publicRegister known) = true)
    (ret : returnPublic known i = true)
    (frame : preservesRegisters (keepMask (holds known i)) i = true)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧ PublicRegisters (holds known i) (execute i s) (execute i t) := by
  have addresses : RegistersAgree (accessRegisters i) s t :=
    fun r access => same.agrees r (List.all_eq_true.mp mem r access)
  have next : ControlAgree i s t := by
    cases i <;> simp only [ControlAgree, straightControl, returnPublic, Bool.false_eq_true] at control ret ⊢
    exact same.agrees _ ret
  have observed := public_observation i s t form same.pc same.stack addresses next liveS liveT
  refine ⟨observed, ⟨congrArg InstructionObservation.nextPC observed, congrArg InstructionObservation.nextSP observed, ?_⟩⟩
  intro r frozen
  have left := instruction_register_frame (keepMask (holds known i)) s i frame
  have right := instruction_register_frame (keepMask (holds known i)) t i frame
  have checked : keepMask (holds known i) r.toNat = true := by
    simpa [keepMask] using List.contains_iff_mem.mpr frozen
  exact (left.regs r checked).trans ((same.values r (retained_mem _ _ _ frozen)).trans
    (right.regs r checked).symm)

set_option maxRecDepth 12000 in
theorem trace_checked {img : Arm64.Program} {s t outS outT : Arm64.State}
    {ops : List Arm64.Instr} {eventsS eventsT : List InstructionObservation}
    (walkS : Replay img s ops eventsS outS) (walkT : Replay img t ops eventsT outT)
    {known : List (BitVec 5)} (same : PublicRegisters known s t)
    (checked : checkPublic known ops = true) : eventsS = eventsT := by
  induction walkS generalizing t outT eventsT known with
  | nil => cases walkT; rfl
  | @step _ _ i _ _ _ _ _ restS ih =>
    cases walkT with
    | step _ _ _ restT =>
      by_cases ordinary : isAddressTransfer i = true
      · simp only [checkPublic, if_pos ordinary, Bool.and_eq_true] at checked
        obtain ⟨heads, after, _⟩ := Crypto.AES128CTR.ARM64.public_transfer (tail := [])
          same (fun h => by rw [no_flags i checked.1] at h; cases h) checked.2.1 restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2.2)
      · simp only [checkPublic, if_neg ordinary, Bool.and_eq_true, Bool.or_eq_true] at checked
        obtain ⟨heads, after⟩ := nonordinary_step i _ _ _ same checked.1 checked.2.1.1.1.1
          checked.2.1.1.1.2 checked.2.1.1.2 checked.2.1.2 restS.running restT.running
        exact congrArg₂ List.cons heads (ih restT after checked.2.2)

def finalPublic : List (BitVec 5) → List Arm64.Instr → List (BitVec 5)
  | known, [] => known
  | known, i :: tail =>
      finalPublic (if isAddressTransfer i then transferOutputs known i else holds known i) tail

theorem check_append (known : List (BitVec 5)) (head tail : List Arm64.Instr) :
    checkPublic known (head ++ tail) =
      (checkPublic known head && checkPublic (finalPublic known head) tail) := by
  induction head generalizing known with
  | nil => rfl
  | cons i head ih =>
    by_cases transfer : isAddressTransfer i = true
    · simp only [List.cons_append, checkPublic, finalPublic, if_pos transfer, ih, Bool.and_assoc]
    · simp only [List.cons_append, checkPublic, finalPublic, if_neg transfer, ih, Bool.and_assoc]

end Crypto.BlsFp2Mul.ARM64

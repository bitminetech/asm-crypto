import Proofs.ChaCha20.ARM64BlockTrace
import Proofs.ChaCha20.ARM64XorLoop

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

private def copyGPR (r : BitVec 5) : Bool := decide (r = 9#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5)

private def copyReg : Arm64.Reg → Bool
  | .sp | .xzr => true
  | .gpr r => (r == 31#5) || copyGPR r

private def copyFlags (pos : Nat) : Bool := pos == 6

private def copyInputs (pos : Nat) (i : Arm64.Instr) : Bool :=
  ordinaryObservationForm i && (accessRegisters i).all copyReg &&
    (match i with
      | .bCond .. => copyFlags pos
      | .cbz _ _ r _ | .ret r => copyReg r
      | _ => true)

private def copyTransfer (pos : Nat) (i : Arm64.Instr) : Bool :=
  ([9#5, 22#5, 23#5, 24#5] : List (BitVec 5)).all (fun r =>
    ((resultSources i r).map (List.all · copyReg)).getD false) &&
  (!copyFlags (pos + 1) || ((flagSources i).map (List.all · copyReg)).getD false)

private def checkCopyTrace : Nat → List Arm64.Instr → Bool
  | _, [] => true
  | pos, i :: tail => copyInputs pos i && copyTransfer pos i && checkCopyTrace (pos + 1) tail

private theorem copy_trace_checked (w : CopyWidth) : checkCopyTrace 0 w.code = true := by
  cases w <;> decide +kernel

structure SameCopyState (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  index : s.readReg64 .x9 = t.readReg64 .x9
  source : s.readReg64 .x22 = t.readReg64 .x22
  target : s.readReg64 .x23 = t.readReg64 .x23
  count : s.readReg64 .x24 = t.readReg64 .x24

private theorem SameCopyState.reg {s t : Arm64.State} (h : SameCopyState s t) (r : BitVec 5)
    (visible : copyGPR r = true) : s.readReg64 (.gpr r) = t.readReg64 (.gpr r) := by
  unfold copyGPR at visible
  simp only [decide_eq_true_eq] at visible
  rcases visible with rfl | rfl | rfl | rfl
  · exact h.index
  · exact h.source
  · exact h.target
  · exact h.count

private theorem SameCopyState.read {s t : Arm64.State} (h : SameCopyState s t)
    (r : Arm64.Reg) (visible : copyReg r = true) : s.readReg64 r = t.readReg64 r := by
  cases r with
  | sp => exact h.stack
  | xzr => rfl
  | gpr r =>
    by_cases zero : r = 31#5
    · simp [zero, Arm64.State.readReg64]
    · exact h.reg r (by simpa [copyReg, zero] using visible)

private theorem copy_observation {s t : Arm64.State} {i : Arm64.Instr} {pos : Nat}
    (before : SameCopyState s t) (flags : copyFlags pos = true → s.pstate = t.pstate)
    (certified : copyInputs pos i = true) (sLive : (execute i s).status = .Running)
    (tLive : (execute i t).status = .Running) : instructionObservation i s = instructionObservation i t := by
  simp only [copyInputs, Bool.and_eq_true] at certified
  have regs : RegistersAgree (accessRegisters i) s t :=
    fun r used => before.read r (List.all_eq_true.mp certified.1.2 r used)
  have control : ControlAgree i s t := by
    cases i <;> try trivial
    · exact flags certified.2
    · exact before.read _ certified.2
    · exact before.read _ certified.2
  exact ordinary_observation_eq i s t certified.1.1 before.pc before.stack regs control sLive tLive

private theorem copy_transfer {s t : Arm64.State} {i : Arm64.Instr} {pos : Nat}
    (before : SameCopyState s t) (certified : copyTransfer pos i = true)
    (obs : instructionObservation i s = instructionObservation i t) :
    SameCopyState (execute i s) (execute i t) ∧
      (copyFlags (pos + 1) = true → (execute i s).pstate = (execute i t).pstate) := by
  simp only [copyTransfer, Bool.and_eq_true] at certified
  have preserve (r : BitVec 5) (member : r ∈ ([9#5, 22#5, 23#5, 24#5] : List (BitVec 5))) :
      (execute i s).readReg64 (.gpr r) = (execute i t).readReg64 (.gpr r) := by
    have inputs := List.all_eq_true.mp certified.1 r member
    apply result_sources_sound i r s t before.pc
    cases h : resultSources i r with
    | none => simp [h] at inputs
    | some regs =>
      rw [ResultInputsAgree, h]
      intro reg used
      exact before.read reg (List.all_eq_true.mp (by simpa only [h, Option.map_some, Option.getD_some] using inputs) reg used)
  refine ⟨⟨congrArg InstructionObservation.nextPC obs, congrArg InstructionObservation.nextSP obs,
    preserve _ (by decide), preserve _ (by decide), preserve _ (by decide), preserve _ (by decide)⟩, ?_⟩
  intro visible
  have needed := certified.2
  simp only [visible, Bool.not_true, Bool.false_or] at needed
  apply flag_sources_sound i s t
  cases source : flagSources i with
  | none => simp [source] at needed
  | some regs =>
    rw [FlagInputsAgree, source]
    intro r seen
    exact before.read r (List.all_eq_true.mp (by simpa only [source, Option.map_some, Option.getD_some] using needed) r seen)

set_option maxHeartbeats 3600000 in
private theorem copy_fragment_public {base : Address} {s t so endT : Arm64.State} {code : List Arm64.Instr}
    {a b : List InstructionObservation}
    (left : Replay base s code a so) (right : Replay base t code b endT)
    (pos : Nat) (certified : checkCopyTrace pos code = true) (before : SameCopyState s t)
    (flags : copyFlags pos = true → s.pstate = t.pstate) : a = b ∧ SameCopyState so endT := by
  induction left generalizing t endT b pos with
  | nil => cases right; exact ⟨rfl, before⟩
  | @step s out i tail obs _ _ rest ih =>
    cases right with
    | step _ _ other =>
      simp only [checkCopyTrace, Bool.and_eq_true] at certified
      have first := copy_observation before flags certified.1.1 rest.running other.running
      obtain ⟨next, flagsNext⟩ := copy_transfer before certified.1.2 first
      obtain ⟨later, final⟩ := ih other (pos + 1) certified.2 next flagsNext
      exact ⟨congrArg₂ List.cons first later, final⟩

theorem copy_public_trace {base : Address} (w : CopyWidth) (n : Nat) {s t so endT : Arm64.State}
    {a b : List InstructionObservation}
    (left : Replay base s (copyPath w n) a so) (right : Replay base t (copyPath w n) b endT)
    (same : SameCopyState s t) : a = b ∧ SameCopyState so endT := by
  induction n generalizing s t a b with
  | zero => cases left; cases right; exact ⟨rfl, same⟩
  | succ n ih =>
    simp only [copyPath, List.replicate_succ, List.flatten_cons] at left right
    obtain ⟨headA, tailA, shapeA, firstA, restA⟩ := left.split w.code
    obtain ⟨headB, tailB, shapeB, firstB, restB⟩ := right.split w.code
    obtain ⟨first, middle⟩ := copy_fragment_public firstA firstB 0 (copy_trace_checked w) same (by
      intro impossible
      contradiction)
    obtain ⟨tail, final⟩ := ih restA restB middle
    exact ⟨shapeA.trans ((congrArg₂ List.append first tail).trans shapeB.symm), final⟩

end Crypto.ChaCha20.ARM64

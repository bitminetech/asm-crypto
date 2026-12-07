import Proofs.Ed25519PublicKey.X86CallerExpandPrefix
import Proofs.Ed25519PublicKey.X86CallerPointFieldMemory

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.ChaCha20.X86_64 (execute)

theorem PointFieldLinked.follow {windows root auth op base s t}
    (m : PointFieldLinked op base auth s) (ran : LinkedPath windows root auth s t) :
    PointFieldLinked op base auth t := by
  obtain ⟨_, trace⟩ := ran
  refine ⟨trace.keepsText m.text m.code, m.code, ?_, m.fieldCode⟩
  intro f
  have cells := m.fields f
  rw [nativeLoaded] at cells ⊢
  exact trace.keepsText cells (m.fieldCode f)

private theorem PointFieldWindows.follow {windows root auth op base s t}
    (m : PointFieldWindows op base auth s) (ran : LinkedPath windows root auth s t)
    (stack : t.regs.get .rsp = s.regs.get .rsp) (target : t.regs.get .rbx = s.regs.get .rbx) :
    PointFieldWindows op base auth t := by
  refine ⟨m.linked.follow ran, stack.symm ▸ m.stackRead, stack.symm ▸ m.stackWrite, ?_, ?_,
    target.symm ▸ m.outputRead, target.symm ▸ m.outputWrite,
    target.trans (m.output.trans (congrArg (· + coreResultDelta op) stack.symm)), m.coefficient, ?_, ?_⟩
  · rw [stack]; exact m.scratchRead
  · rw [stack]; exact m.scratchWrite
  · intro h; rw [stack]; exact m.coefficientOutside h
  · intro h j; rw [stack]; exact m.coefficientOutsideLink h j

def pointCoreReturnPC : PointOperation → Nat
  | .addition => 837
  | .doubling => 524

def pointFieldStagePC (op : PointOperation) (n : Nat) : Nat :=
  if fit : n < (pointCallList op).length then pointCallArgsOffset op ⟨n, fit⟩ else pointCoreReturnPC op

private theorem firstPointFieldPC (op : PointOperation) :
    pointFieldStagePC op 0 = pointCoreArgumentPC op := by cases op <;> decide +kernel

private theorem nextPointFieldPC (op : PointOperation) :
    ∀ i : Fin (pointCallList op).length, callSite op i + 5 = pointFieldStagePC op (i.val + 1) := by
  cases op <;> decide +kernel

structure CallerPointFieldStage (op : PointOperation) (base : Val) (auth : Authority) (n : Nat) (s : Cpu) : Prop where
  memory : PointFieldWindows op base auth s
  pc : s.rip = base + BitVec.ofNat 64 (pointFieldStagePC op n)
  live : s.ms = none

private theorem initialPointFieldStage {op base auth s}
    (m : PointFieldWindows op base auth s)
    (pc : s.rip = base + BitVec.ofNat 64 (pointCoreArgumentPC op))
    (live : s.ms = none) : CallerPointFieldStage op base auth 0 s := by
  refine ⟨m, ?_, live⟩
  rw [firstPointFieldPC]
  exact pc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem callerPointFieldStep {windows root auth s} (op : PointOperation) (i : Fin (pointCallList op).length)
    (stage : CallerPointFieldStage op (imageBase windows root (pointRoutine op)) auth i.val s) :
    let base := imageBase windows root (pointRoutine op)
    PointCallAccess op i base auth s ∧
    PointOperandAccess (callAt op i) s (fieldCalled op i s) ∧
    LinkedPath windows root auth s (fieldCallReturned op i s) ∧
    CallerPointFieldStage op base auth (i.val + 1) (fieldCallReturned op i s) := by
  let base := imageBase windows root (pointRoutine op)
  let out := fieldCallReturned op i s
  have pc : s.rip = base + BitVec.ofNat 64 (pointCallArgsOffset op i) := by
    have h := stage.pc
    unfold pointFieldStagePC at h
    rw [dif_pos i.isLt] at h
    exact h
  obtain ⟨place, branch, input⟩ := pointField_fromWindows i stage.memory pc stage.live
  have result := field_result place.field input.ret
  obtain ⟨events, first, _⟩ := pointCall_linkedTracePublic op i place place rfl rfl rfl
  have ran : LinkedPath windows root auth s out := ⟨events, first⟩
  have sp : out.regs.get .rsp = s.regs.get .rsp := by
    rw [show out.regs.get .rsp = _ from result.stack, branch.operands.stack, BitVec.sub_add_cancel]
  have dst : out.regs.get .rbx = s.regs.get .rbx :=
    (result.regs ⟨0, by decide⟩).trans branch.operands.result
  have next : out.rip = base + BitVec.ofNat 64 (pointFieldStagePC op (i.val + 1)) := by
    rw [show out.rip = _ from result.link, branch.returnWord, nextPointFieldPC]
  exact ⟨place, input, ran, ⟨stage.memory.follow ran sp dst, next, result.live⟩⟩

def CallerPointFieldSequence (windows : Bool) (root : Val) (auth : Authority)
    (op : PointOperation) (s : Cpu) (n : Nat) : Prop :=
  let base := imageBase windows root (pointRoutine op)
  CallerPointFieldStage op base auth n (pointFieldPrefix op s n) ∧
    LinkedPath windows root auth (pointOperands op s) (pointFieldPrefix op s n) ∧
    ∀ i : Fin (pointCallList op).length, i.val < n →
      PointCallAccess op i base auth (pointFieldPrefix op s i.val) ∧
      PointOperandAccess (callAt op i) (pointFieldPrefix op s i.val)
        (fieldCalled op i (pointFieldPrefix op s i.val))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem callerPointFieldSequence {windows root auth op s}
    (setup : PointFieldWindows op (imageBase windows root (pointRoutine op)) auth (pointOperands op s))
    (pc : (pointOperands op s).rip = imageBase windows root (pointRoutine op) + BitVec.ofNat 64 (pointCoreArgumentPC op))
    (live : (pointOperands op s).ms = none) (n : Nat) (fit : n ≤ (pointCallList op).length) :
    CallerPointFieldSequence windows root auth op s n := by
  induction n with
  | zero => exact ⟨initialPointFieldStage setup pc live, ⟨[], .nil _⟩, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨state, front, old⟩ := ih (by omega)
    have room : n < (pointCallList op).length := by omega
    let i : Fin (pointCallList op).length := ⟨n, room⟩
    obtain ⟨place, access, ran, next⟩ := callerPointFieldStep op i state
    have step : pointFieldPrefix op s (n + 1) = fieldCallReturned op i (pointFieldPrefix op s n) := by
      rw [pointFieldPrefix, dif_pos room]
    refine ⟨step.symm ▸ next, step.symm ▸ front.trans ran, ?_⟩
    intro j h
    by_cases early : j.val < n
    · exact old j early
    · have same : j = i := Fin.ext (by dsimp [i]; omega)
      exact same.symm ▸ ⟨place, access⟩

end Crypto.Ed25519.PublicKey.X86_64

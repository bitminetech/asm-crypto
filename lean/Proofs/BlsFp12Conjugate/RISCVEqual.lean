import Proofs.BlsFp12Conjugate.RISCVInvocation
import Proofs.BlsFp12Conjugate.RISCVTrace
import Proofs.BlsFp12Conjugate.RISCVResult
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

private theorem result_of {base : Addr} (c : Invocation base) {out : CPU}
    (agree : BorrowAgreement (scopeAt c.cpu).protected (complete c.cpu) out)
    (p : Prepared c.cpu) (ready : CalleeReady c.cpu) (done : Fp6Outcome (child c.cpu) (afterNeg c.cpu))
    (fin : SerialABI c.cpu) : Result c out := by
  have words : readLimbs out.mem (output c.cpu) = readLimbs (complete c.cpu).mem (output c.cpu) := by
    unfold readLimbs
    apply congrArg₂ Limbs.mk
    · rw [readFp6_common out.mem, readFp6_common (complete c.cpu).mem]
      apply readFp6_agree _ _ _ (low_valid c.boundary.outputValid)
      exact fun addr hit => (agree.memory addr (.inr (.inl (held_low hit)))).symm
    · rw [readFp6_common out.mem, readFp6_common (complete c.cpu).mem]
      apply readFp6_agree _ _ _ (high_valid c.boundary.outputValid)
      exact fun addr hit => (agree.memory addr (.inr (.inl (held_high c.boundary.outputValid hit)))).symm
  have registers (r : Reg) : out.reg r = (complete c.cpu).reg r := by simp only [CPU.reg, agree.registers]
  refine ⟨(congrArg Limbs.values words).trans (serial_value c.cpu c.boundary p ready done fin),
    agree.pc.symm.trans fin.pc, (registers _).trans fin.stack, fun i => (registers _).trans (fin.saved i), ?_⟩
  intro addr held outside
  exact (agree.memory addr held).symm.trans (serial_outside c.cpu c.boundary p ready done fin addr outside)

set_option maxRecDepth 18000 in
private theorem complete_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, ScheduledPath c.cpu env.schedule 0 c.cpu (observation c.cpu) out ∧ Result c out ∧
      ∀ e ∈ observation c.cpu, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  have path := run c.cpu c.boundary c.placed c.access
  have rights := path.borrowed_accesses c.permissions
  obtain ⟨out, schedule, agreement⟩ := path.scheduled env.schedule 0 c.placed c.held (BorrowAgreement.refl _ _) rights
  have p := prepare_effect c.cpu c.boundary.outputValid c.boundary.sourceValid c.boundary.shares (entered_effect c.cpu)
  have ready := ready_callee c.cpu c.boundary p
  have done := after_neg c.cpu ready
  exact ⟨out, schedule, result_of c agreement p ready done (serial_abi c.cpu c.boundary p ready done), rights⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => scopeAt c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 794
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu env.schedule 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem recorded {base : Addr} (c : Invocation base) {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem loop_count (s : CPU) (n : Nat) : (loopObservations s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
    rfl

set_option maxRecDepth 20000 in
private theorem observation_count (s : CPU) : (observation s).length = 794 := by
  simp only [observation, loop_count, Crypto.BlsFp6Neg.RISCV64.observation,
    Crypto.BlsFp2Neg.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨out, path, result, rights⟩ := complete_call c env
  refine ⟨out, observation c.cpu, path, ?_, result, recorded c rights⟩
  change (observation c.cpu).length ≤ 794
  rw [observation_count]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, allowedA⟩ := complete_call a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := complete_call b envB
  have agree := public_trace a.boundary b.boundary same
  rw [← agree] at pathB allowedB
  exact ⟨outA, outB, observation a.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩,
    recorded a allowedA, recorded b allowedB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement c.cpu (scopeAt c.cpu)

def sailTransfer : PlacedSailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    SailRun env.legacy.schedule 0 env.machine call.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path owned
    exact path.to_sail env.placement
      (fun e he a ha => owned e he (memoryEvent a) (List.mem_map_of_mem ha)) env.board env.initial

namespace bls_fp12_conjugate

def requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal
end bls_fp12_conjugate
end Crypto.BlsFp12Conjugate.RISCV64

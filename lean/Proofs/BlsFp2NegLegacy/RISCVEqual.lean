import Proofs.BlsFp2NegLegacy.RISCVInvocation
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside words_agree)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 20000
open Crypto.BlsFp2MulNr.RISCV64 (temporary input output)
open Crypto.BlsFp2Add.ARM64 (readCoefficients)
open Crypto.BlsFp12Conjugate (slice)

theorem low_slice (s : CPU) : slice (destination s) 0 48 = block (output s) := by
  simp [slice, destination, block]


private theorem result_of {base : Addr} (c : Invocation base) {out : CPU}
    (agree : BorrowAgreement (scopeAt c.cpu).protected (complete c.cpu) out)
    (done : Body c.cpu) (fin : ABI c.cpu) : Result c out := by
  have valid := c.boundary.output
  have words : readCoefficients out.mem (output c.cpu) = readCoefficients (complete c.cpu).mem (output c.cpu) := by
    unfold readCoefficients
    apply congrArg₂ Coefficients.mk
    · have low := slice_valid (destination c.cpu) 0 48 valid (by change 0+48 ≤ 96; decide) (by decide)
      have validLow : (block (output c.cpu)).Valid := (low_slice c.cpu) ▸ low
      apply words_agree _ _ validLow
      intro addr inside
      have held : (Crypto.BlsFp12Conjugate.slice (destination c.cpu) 0 48).Contains addr :=
        (low_slice c.cpu).symm ▸ inside
      exact (agree.memory addr (.inr (.inl (slice_inside _ 0 48 valid
        (by change 0+48 ≤ 96; decide) (by decide) _ held)))).symm
    · apply words_agree _ _ (slice_valid (destination c.cpu) 48 48 valid (by change 48+48 ≤ 96; decide) (by decide))
      exact fun addr hit => (agree.memory addr (.inr (.inl (slice_inside _ 48 48 valid
        (by change 48+48 ≤ 96; decide) (by decide) _ hit)))).symm
  have value : (readCoefficients (complete c.cpu).mem (output c.cpu)).values =
      BlsFp2Neg.reference (readCoefficients c.cpu.mem (input c.cpu)).bytes := by
    rw [fin.memory]
    exact done.value
  have registers (r : Reg) : out.reg r = (complete c.cpu).reg r := by simp only [CPU.reg, agree.registers]
  refine ⟨(congrArg Coefficients.values words).trans value, agree.pc.symm.trans fin.returns,
    (registers _).trans fin.stack, fun i => (registers _).trans (fin.saved i), ?_⟩
  intro addr held excluded
  apply (agree.memory addr held).symm.trans
  rw [fin.memory]
  have b := c.boundary
  have noStack : ¬(stack c.cpu).Contains addr := fun hit => excluded (.inr hit)
  have noScratch : ¬(block (temporary c.cpu)).Contains addr := by
    intro hit
    have present : (slice (stack c.cpu) 0 48).Contains addr := by simpa [slice, stack, block] using hit
    exact noStack (slice_inside _ 0 48 b.stackValid (by change 0+48 ≤ 160; decide) (by decide) _ present)
  have copied := done.outside addr noScratch (fun hit => excluded (.inl hit))
  have frameValid : (frame c.cpu).Valid := slice_valid _ 48 112 b.stackValid (by change 48+112 ≤ 160; decide) (by decide)
  have outside : ¬(frame c.cpu).Contains addr := fun hit =>
    noStack (slice_inside _ 48 112 b.stackValid (by change 48+112 ≤ 160; decide) (by decide) _ hit)
  have gap := caller_outside_delta _ frameValid addr outside
  rw [frame_addr] at gap
  exact copied.trans (writeWords_outside _ _ _ 13 _ (Nat.le_trans (by decide : 104 ≤ 112) gap))

private theorem complete_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, ScheduledPath c.cpu env.schedule 0 c.cpu (observation c.cpu) out ∧ Result c out ∧
      ∀ e ∈ observation c.cpu, ∀ a ∈ e, CallAccess (scopeAt c.cpu) (memoryEvent a) := by
  have path := run c.cpu c.boundary c.placed c.access
  have rights := path.borrowed_accesses c.permissions
  obtain ⟨out, scheduled, agree⟩ := path.scheduled env.schedule 0 c.placed c.held (BorrowAgreement.refl _ _) rights
  have done := body c.cpu c.boundary
  exact ⟨out, scheduled, result_of c agree done (serial_abi c.cpu c.boundary done), rights⟩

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
  stepBound := fun _ => 253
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
private theorem observation_count (s : CPU) : (observation s).length = 253 := by
  simp only [observation, phaseEvents, loop_count, List.length_append, observations_length]
  decide +kernel

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨out, path, result, rights⟩ := complete_call c env
  refine ⟨out, observation c.cpu, path, ?_, result, recorded c rights⟩
  change (observation c.cpu).length ≤ 253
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

namespace bls_fp2_neg_legacy

def requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal
end bls_fp2_neg_legacy
end Crypto.BlsFp2NegLegacy.RISCV64

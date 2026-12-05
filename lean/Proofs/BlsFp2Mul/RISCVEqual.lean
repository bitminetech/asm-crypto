import Proofs.BlsFp2Mul.RISCVTrace
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (parameters c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (parameters c.cpu) (event tick state)

private theorem transported {base : Addr} (c : Invocation base) {out : CPU}
    (same : BorrowAgreement (parameters c.cpu).protected (complete c.cpu) out)
    (native : NativeResult c (complete c.cpu)) : NativeResult c out := by
  have regs (r : Reg) : out.reg r = (complete c.cpu).reg r := by simp only [CPU.reg, same.registers]
  have word (i : Fin 2) :
      readWords out.mem (coefficientAddress (layout c.cpu).destination i) =
      readWords (complete c.cpu).mem (coefficientAddress (layout c.cpu).destination i) := by
    apply read_field_agree _ (coeff_valid _ c.resultValid i)
    intro p inResult
    exact (same.memory p (Or.inr (Or.inl (coeff_inside _ c.resultValid i p inResult)))).symm
  have low : readWords out.mem (layout c.cpu).destination =
    readWords (complete c.cpu).mem (layout c.cpu).destination := by simpa [coefficientAddress] using word 0
  have eq : coeffs out.mem (layout c.cpu).destination = coeffs (complete c.cpu).mem (layout c.cpu).destination :=
    congrArg₂ Coefficients.mk low (word 1)
  refine ⟨(congrArg Coefficients.values eq).trans native.value, same.pc.symm.trans native.returns,
    (regs _).trans native.stack, fun i => (regs _).trans (native.saved i),
    ⟨(regs _).trans native.platform.1, (regs _).trans native.platform.2⟩, ?_⟩
  intro p grant outside
  exact (same.memory p grant).symm.trans (native.memory p grant outside)

private theorem complete_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, ScheduledPath c.cpu env.schedule 0 c.cpu (trace c.cpu) out ∧ NativeResult c out ∧
      ∀ e ∈ trace c.cpu, ∀ a ∈ e, CallAccess (parameters c.cpu) (memoryEvent a) := by
  obtain ⟨path, native⟩ := full_execution c
  have rights := path.borrowed_accesses c.authority
  have code : HoldsImage c.cpu (parameters c.cpu) :=
    ⟨fun r i h => code_borrowed c r i h⟩
  obtain ⟨out, scheduled, agreement⟩ := path.scheduled env.schedule 0 c.placed code (BorrowAgreement.refl _ _) rights
  exact ⟨out, scheduled, transported c agreement native, rights⟩

def bodyCount : Nat → Nat
  | 0 => savePointers.length
  | n+1 => if h : n < 8 then
      let site := siteAt ⟨n,h⟩
      bodyCount n + ((operationArgs site).length + 1 + (leafCode site.operation).length)
    else bodyCount n

def traceCount : Nat :=
  (bodyCount 8 + (setupCopy.length + 6 * Crypto.BlsFp12Conjugate.RISCV64.copyLoop.length)) +
    ((callerLeave 192).map Op.core).length

private theorem body_count (s : CPU) (n : Nat) : (bodyEvents s n).length = bodyCount n := by
  induction n with
  | zero => exact observations_length _ _
  | succ n ih =>
    by_cases within : n < 8
    · simp only [bodyEvents, bodyCount, dif_pos within, siteEvents, siteHeadEvents, observations_length,
        List.length_append, List.length_cons, List.length_nil, ih]
    · simp only [bodyEvents, bodyCount, dif_neg within, ih]

private theorem copy_count (s : CPU) (n : Nat) :
    (loopTrace s n).length = n * Crypto.BlsFp12Conjugate.RISCV64.copyLoop.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [loopTrace, List.length_append, observations_length, ih, Nat.succ_mul]

theorem trace_count (s : CPU) : (trace s).length = traceCount := by
  simp only [trace, traceCount, body_count, copyTrace, copy_count, List.length_append, observations_length]

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => parameters c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := NativeResult
  stepBound := fun _ => traceCount
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu env.schedule 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem recorded {base : Addr} (c : Invocation base) {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (parameters c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (parameters c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem complete_execution : specification.Complete := by
  intro base call env
  obtain ⟨out, scheduled, result, rights⟩ := complete_call call env
  exact ⟨out, trace call.cpu, scheduled, (trace_count _).le, result, recorded call rights⟩

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, rightsA⟩ := complete_call a envA
  obtain ⟨outB, pathB, _, rightsB⟩ := complete_call b envB
  rw [← public_trace a b same] at pathB rightsB
  exact ⟨outA, outB, trace a.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩, recorded a rightsA, recorded b rightsB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement c.cpu (parameters c.cpu)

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

namespace bls_fp2_mul

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp2_mul
end Crypto.BlsFp2Mul.RISCV64

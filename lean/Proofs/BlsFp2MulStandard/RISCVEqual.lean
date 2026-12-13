import Proofs.BlsFp2MulStandard.RISCVClipped
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Mul (coeffs read_field_agree coefficientAddress coeff_inside coeff_valid)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

structure Resources.Environment {base : Addr} (c : Resources base) where
  schedule : MemorySchedule (parameters c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (parameters c.cpu) (event tick state)

private theorem transported {base : Addr} (c : Resources base) {serial out : CPU}
    (same : BorrowAgreement (parameters c.cpu).protected serial out)
    (native : NativeResult c serial) : NativeResult c out := by
  have regs (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, same.registers]
  have word (i : Fin 2) :
      readWords out.mem (coefficientAddress (layout c.cpu).destination i) =
      readWords serial.mem (coefficientAddress (layout c.cpu).destination i) := by
    apply read_field_agree _ (coeff_valid _ c.resultValid i)
    intro p inResult
    exact (same.memory p (Or.inr (Or.inl (coeff_inside _ c.resultValid i p inResult)))).symm
  have low : readWords out.mem (layout c.cpu).destination =
    readWords serial.mem (layout c.cpu).destination := by simpa [coefficientAddress] using word 0
  have eq : coeffs out.mem (layout c.cpu).destination = coeffs serial.mem (layout c.cpu).destination :=
    congrArg₂ Coefficients.mk low (word 1)
  refine ⟨(congrArg Coefficients.values eq).trans native.value, (regs 10).trans native.status, same.pc.symm.trans native.returns,
    (regs _).trans native.stack, fun i => (regs _).trans (native.saved i),
    ⟨(regs _).trans native.platform.1, (regs _).trans native.platform.2⟩, ?_⟩
  intro p grant outside
  exact (same.memory p grant).symm.trans (native.memory p grant outside)

def SerialFrame {base : Addr} (c : Resources base) (events : List (List Access)) : Prop :=
  ∃ serial, Path c.cpu c.cpu events serial ∧
    ∀ p, ¬ (parameters c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

def Executed {base : Addr} (c : Resources base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ScheduledPath c.cpu env.schedule 0 c.cpu events out ∧ SerialFrame c events

private theorem complete_call {base : Addr} (c : Resources base) (env : c.Environment) :
    ∃ out, Executed c env (trace (clipped c).cpu) out ∧ NativeResult c out ∧
      ∀ e ∈ trace (clipped c).cpu, ∀ a ∈ e, CallAccess (parameters c.cpu) (memoryEvent a) := by
  let localCall := clipped c
  obtain ⟨path, native⟩ := full_execution localCall
  have rights := path.borrowed_accesses localCall.authority
  have code : HoldsImage c.cpu (parameters c.cpu) :=
    ⟨fun r i h => code_borrowed c r i h⟩
  have atEntry : localCall.cpu = Crypto.BlsFp6Mul.RISCV64.view (parameters c.cpu) c.cpu := rfl
  obtain ⟨serial, actualPath, endView, unchanged⟩ := restore_path path atEntry
  have finalPath : Path c.cpu c.cpu (trace localCall.cpu) serial := actualPath.rebase (by intro id; cases id <;> rfl)
  have actualResult : NativeResult c serial := by
    rw [endView] at native
    have value := native.value
    change (coeffs (Crypto.BlsFp6Mul.RISCV64.restrictMem (parameters c.cpu) serial.mem) (layout c.cpu).destination).values =
      ethlibReference (coeffs (Crypto.BlsFp6Mul.RISCV64.restrictMem (parameters c.cpu) c.cpu.mem) (layout c.cpu).left).bytes
        (coeffs (Crypto.BlsFp6Mul.RISCV64.restrictMem (parameters c.cpu) c.cpu.mem) (layout c.cpu).right).bytes at value
    simp only [coeffs, readWords, Crypto.BlsFp6Mul.RISCV64.restricted_read64] at value
    exact ⟨value, native.status, native.returns, native.stack, native.saved, native.platform,
      fun p _ away => unchanged p away⟩
  obtain ⟨out, scheduled, agreement⟩ := finalPath.scheduled env.schedule 0 c.placed code (BorrowAgreement.refl _ _) rights
  exact ⟨out, ⟨scheduled, serial, finalPath, unchanged⟩, transported c agreement actualResult, rights⟩

def siteCount (site : Site) := (arguments site).length + 1 + (leafCode site.op).length

def traceCount : Nat := capture.length + siteCount .leftSum + siteCount .rightSum + siteCount .cross + siteCount .low + siteCount .high + siteCount .crossMinusLow + siteCount .imaginary + siteCount .real + finish.length

theorem trace_count (s : CPU) : (trace s).length = traceCount := by
  simp only [trace, traceCount, bodyEvents, siteEvents, siteHeadEvents, observations_length,
    List.length_append, List.length_cons, List.length_nil, siteCount]

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => parameters c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := NativeResult
  stepBound := fun _ => traceCount
  scheduled := Executed
  costed := fun {_base} c env _ events out cost =>
    Executed c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem recorded {base : Addr} (c : Resources base) {events : List (List Access)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (parameters c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (parameters c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

private theorem complete_execution : specification.Complete := by
  intro base call env
  obtain ⟨out, scheduled, result, rights⟩ := complete_call call env
  exact ⟨out, trace (clipped call).cpu, scheduled, (trace_count _).le, result, recorded call rights⟩

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, rightsA⟩ := complete_call a envA
  obtain ⟨outB, pathB, _, rightsB⟩ := complete_call b envB
  have projected : SamePublic (clipped a).cpu (clipped b).cpu := by
    change SamePublic a.cpu b.cpu at same
    exact ⟨same.pc, same.stack, same.result, same.left, same.right, same.link⟩
  rw [← public_trace (clipped a) (clipped b) projected] at pathB rightsB
  exact ⟨outA, outB, trace (clipped a).cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩, recorded a rightsA, recorded b rightsB⟩

structure SailEnvironment {base : Addr} (c : Resources base) where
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
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual ∧ SerialFrame call events
  realize := by
    intro base call env events out path owned
    obtain ⟨actual, sail, states, system⟩ := path.1.to_sail env.placement
      (fun e he a ha => owned e he (memoryEvent a) (List.mem_map_of_mem ha)) env.board env.initial
    exact ⟨actual, sail, states, system, path.2⟩

namespace bls_fp2_mul

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp2_mul
end Crypto.BlsFp2MulStandard.RISCV64

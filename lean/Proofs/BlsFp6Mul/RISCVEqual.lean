import Proofs.BlsFp6Mul.RISCVTrace
import Proofs.BlsFp2Mul.RISCVEqual
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp6Mul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)
open Crypto.BlsFp6Neg (fullRegion readFp6 gatherFp6 readFp2 coefficientRegion fp2_boundary
  fp2_bytes_agree coefficient_in_full)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)

set_option maxRecDepth 18000
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.RISCV64.SailPort

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (parameters c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (parameters c.cpu) (event tick state)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : (readFp6 out.mem (layout c.cpu).result).values =
    ethlibReference (readFp6 c.cpu.mem (layout c.cpu).left).bytes
      (readFp6 c.cpu.mem (layout c.cpu).right).bytes
  returns : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (parameters c.cpu).protected p → ¬(stack c.cpu).Contains p →
    ¬(fullRegion (layout c.cpu).result).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem transported {base : Addr} (c : Invocation base) {s out : CPU}
    (same : BorrowAgreement (parameters c.cpu).protected s out)
    (native : NativeResult c s) : Result c out := by
  have regs (r : Reg) : out.reg r = s.reg r := by simp only [CPU.reg, same.registers]
  have group (i : Fin 3) :
      readFp2 out.mem (coefficientRegion (layout c.cpu).result i).base =
        readFp2 s.mem (coefficientRegion (layout c.cpu).result i).base := by
    apply fp2_bytes_agree _ _ (fp2_boundary c.resultValid i)
    intro p inside
    exact (same.memory p (.inr (.inl (coefficient_in_full c.resultValid i inside)))).symm
  have words : readFp6 out.mem (layout c.cpu).result = readFp6 s.mem (layout c.cpu).result :=
    congrArg gatherFp6 (funext group)
  exact ⟨(congrArg BlsFp6Neg.Coefficients.values words).trans native.value, same.pc.symm.trans native.returns,
    (regs _).trans native.sp, fun i => (regs _).trans (native.saved i),
    ⟨(regs _).trans native.platform.1, (regs _).trans native.platform.2⟩,
    fun p grant ws wo => (same.memory p grant).symm.trans (native.frame p ws wo)⟩

private theorem complete_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out events, ScheduledPath c.cpu env.schedule 0 c.cpu events out ∧ Result c out ∧
      Transcript c.cpu events ∧ ∀ e ∈ events, ∀ a ∈ e, CallAccess (parameters c.cpu) (memoryEvent a) := by
  obtain ⟨_, events, path, native, trace⟩ := serial c
  have rights := path.borrowed_accesses c.permissions
  obtain ⟨out, scheduled, agreement⟩ :=
    path.scheduled env.schedule 0 c.placed (code_held c) (BorrowAgreement.refl _ _) rights
  exact ⟨out, events, scheduled, transported c agreement native, trace, rights⟩

def childCount : Operation → Nat
  | .multiply .. => BlsFp2Mul.RISCV64.traceCount
  | .add .. => 298
  | .subtract .. => 232
  | .nonresidue .. => 303

def siteCount (site : Site) := (arguments site).length + 1 + childCount site.operation

def traceCount : Nat := capture.length + ((stages.map (siteCount ∘ Prod.fst)).sum +
  (copyArgs.length + 36 * copyLoop.length + leave.length))

private theorem nr_loop_count (s : CPU) (n : Nat) :
    (BlsFp2MulNr.RISCV64.loopObservations s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [BlsFp2MulNr.RISCV64.loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
    rfl

private theorem child_length {s : CPU} {op : Operation} {e : List (List Access)}
    (h : ChildTrace s op e) : e.length = childCount op := by
  cases h with
  | multiply c _ => exact BlsFp2Mul.RISCV64.trace_count c.cpu
  | add _ =>
    simp only [childCount, BlsFp2Add.RISCV64.observation, List.length_append, observations_length]
    decide +kernel
  | subtract _ =>
    simp only [childCount, BlsFp2Sub.RISCV64.observation, List.length_append, observations_length]
    decide +kernel
  | nonresidue _ =>
    simp only [childCount, BlsFp2MulNr.RISCV64.observation, nr_loop_count, List.length_append, observations_length]
    decide +kernel

private theorem stages_length {s t : CPU} {sites : List (Site × Nat)} {e : List (List Access)}
    (h : StagesTrace ChildTrace s t sites e) : e.length = (sites.map (siteCount ∘ Prod.fst)).sum := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ launch trace _ ih =>
    simp only [launch, observations_length, List.length_append, List.length_singleton, child_length trace,
      List.map_cons, Function.comp_apply, List.sum_cons, siteCount, ih]
    omega

private theorem copy_count (s : CPU) (n : Nat) : (loopTrace s n).length = n * copyLoop.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [loopTrace, List.length_append, observations_length, ih, Nat.succ_mul]

theorem trace_count {s : CPU} {e : List (List Access)} (proof : Transcript s e) : e.length = traceCount := by
  obtain ⟨_, _, body, _, _, _, _, rfl⟩ := proof.trace
  simp only [traceCount, copyTrace, copy_count, List.length_append, observations_length, stages_length body]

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
  result := Result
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
  obtain ⟨out, events, scheduled, result, trace, rights⟩ := complete_call call env
  exact ⟨out, events, scheduled, (trace_count trace).le, result, recorded call rights⟩

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, e, pathA, _, traceA, rightsA⟩ := complete_call a envA
  obtain ⟨outB, f, pathB, _, traceB, rightsB⟩ := complete_call b envB
  rw [← public_trace a b same traceA traceB] at pathB rightsB
  exact ⟨outA, outB, e, e.length, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩, recorded a rightsA, recorded b rightsB⟩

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

namespace bls_fp6_mul

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp6_mul
end Crypto.BlsFp6Mul.RISCV64

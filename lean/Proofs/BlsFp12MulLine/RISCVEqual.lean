import Proofs.BlsFp12MulLine.RISCVTrace
import Proofs.BlsFp2Mul.RISCVEqual
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFp12MulLine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg BorrowAgreement MemorySchedule memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op observations_length)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer)
open Crypto.BlsFp6Neg (fullRegion readFp6 gatherFp6 readFp2 coefficientRegion fp2_boundary
  fp2_bytes_agree coefficient_in_full)
open Crypto.BlsFp12Mul (whole element values coefficientAt coefficient_valid coefficient_inside fp6_bytes_agree)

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
  value : values out.mem (layout c.cpu).accumulator =
    reference (element c.cpu.mem (layout c.cpu).accumulator) (readLine (layout c.cpu) c.cpu.mem)
  returns : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  platform : out.reg 3#5 = c.cpu.reg 3#5 ∧ out.reg 4#5 = c.cpu.reg 4#5
  frame : ∀ p, (parameters c.cpu).protected p → ¬(stack c.cpu).Contains p →
    ¬(layout c.cpu).stateRegion.Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem transported {base : Addr} (c : Invocation base) {s out : CPU}
    (same : BorrowAgreement (parameters c.cpu).protected s out)
    (native : NativeResult c s) : Result c out := by
  have regs (r : Reg) : out.reg r = s.reg r := by simp only [CPU.reg, same.registers]
  let p := (layout c.cpu).accumulator
  have words (i : Fin 2) : readFp6 out.mem (coefficientAt p i) = readFp6 s.mem (coefficientAt p i) :=
    fp6_bytes_agree _ _ (coefficient_valid c.stateValid i)
      (fun a h => (same.memory a (.inr (.inl (coefficient_inside c.stateValid i a h)))).symm)
  have low : readFp6 out.mem p = readFp6 s.mem p := by simpa [coefficientAt] using words 0
  have high : readFp6 out.mem (p + 288#64) = readFp6 s.mem (p + 288#64) := words 1
  have resultValue : values out.mem p = values s.mem p := by unfold values; rw [low, high]
  exact ⟨resultValue.trans native.value, same.pc.symm.trans native.returns,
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

def childCount : Callee → Nat
  | .multiply2 => BlsFp2Mul.RISCV64.traceCount
  | .add2 => 298
  | .subtract2 => 232
  | .twist2 => 303
  | .add6 => 938
  | .subtract6 => 740
  | .rotate6 => 562

def siteCount (site : Site) := (arguments site).length + 1 + childCount site.callee

def traceCount : Nat := capture.length + ((stages.map (siteCount ∘ Prod.fst)).sum +
  leave.length)

private theorem rotate_loop_count (s : CPU) (n : Nat) :
    (BlsFp6MulV.RISCV64.loopObservations s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [BlsFp6MulV.RISCV64.loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
    rfl

private theorem nr_loop_count (s : CPU) (n : Nat) :
    (BlsFp2MulNr.RISCV64.loopObservations s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [BlsFp2MulNr.RISCV64.loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
    rfl

private theorem child_length {start s : CPU} {site : Site} {e : List (List Access)}
    (h : ChildTrace start s site e) : e.length = childCount site.callee := by
  cases h with
  | multiply _ _ => exact BlsFp2Mul.RISCV64.trace_count _
  | add _ =>
    simp only [Site.callee, childCount, BlsFp2Add.RISCV64.observation, List.length_append, observations_length]
    decide +kernel
  | subtract _ =>
    simp only [Site.callee, childCount, BlsFp2Sub.RISCV64.observation, List.length_append, observations_length]
    decide +kernel
  | twist _ =>
    simp only [Site.callee, childCount, BlsFp2MulNr.RISCV64.observation, nr_loop_count, List.length_append, observations_length]
    decide +kernel
  | add6 _ =>
    simp only [Site.callee, childCount, BlsFp6Add.RISCV64.observation, BlsFp2Add.RISCV64.observation, List.length_append, observations_length]
    decide +kernel
  | subtract6 _ =>
    simp only [Site.callee, childCount, BlsFp6Sub.RISCV64.observation, BlsFp2Sub.RISCV64.observation, List.length_append, observations_length]
    decide +kernel
  | rotate6 _ _ =>
    simp only [Site.callee, childCount, BlsFp6MulV.RISCV64.observation, BlsFp6MulV.RISCV64.Phase.events,
      BlsFp2MulNr.RISCV64.observation, nr_loop_count, rotate_loop_count, List.length_append, observations_length]
    decide +kernel

private theorem stages_length {s t : CPU} {sites : List (Site × Nat)} {e : List (List Access)}
    (h : StagesTrace s t sites e) : e.length = (sites.map (siteCount ∘ Prod.fst)).sum := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ trace _ ih =>
    simp only [observations_length, List.length_append, List.length_singleton, child_length trace,
      List.map_cons, Function.comp_apply, List.sum_cons, siteCount, ih]
    omega

theorem trace_count {s : CPU} {e : List (List Access)} (proof : Transcript s e) : e.length = traceCount := by
  obtain ⟨_, _, body, _, _, rfl⟩ := proof.trace
  simp only [traceCount, List.length_append, observations_length, stages_length body]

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

namespace bls_fp12_mul_line

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete_execution timing (fun _ => ()) (fun h => h.1)

#print axioms equal

end bls_fp12_mul_line
end Crypto.BlsFp12MulLine.RISCV64

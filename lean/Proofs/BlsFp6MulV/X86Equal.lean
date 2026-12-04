import Proofs.BlsFp6MulV.X86Trace
import Proofs.BlsFp12Conjugate.Fp6Memory
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp6MulV.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read Environment Event platformState savedReg ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside words_agree)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFp12Conjugate (readFp6_common readFp6_agree)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000

def codeRegion (s : Cpu) (i : Image) : Region := ⟨i.address s, byteLength i.bytes⟩

def scopeAt (s : Cpu) : BorrowScope where
  shared p := (∃ i : Image, (codeRegion s i).Contains p) ∨ (outerLink s).Contains p ∨
    (((fullRegion (input s)).Contains p ∨ (pool s).Contains p) ∧
      ¬(fullRegion (output s)).Contains p ∧ ¬(stack s).Contains p)
  exclusive p := (fullRegion (output s)).Contains p ∨ (stack s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  boundary : Boundary cpu
  authority : Authority
  placement : Placed cpu cpu authority
  allowed : Grants cpu authority
  permissions : ScopedAuthority (scopeAt cpu) authority
  codeExtent : ∀ i, (codeRegion cpu i).Valid
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (input cpu).toNat % 8 = 0
  resultAligned : (output cpu).toNat % 8 = 0

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scopeAt c.cpu)

private theorem Invocation.held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (scopeAt c.cpu) := by
  constructor
  intro image i fit
  exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ fit⟩)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : (readFp6 (byteView out.mem) (output c.cpu)).values =
    reference (readFp6 (byteView c.cpu.mem) (input c.cpu)).bytes
  returns : out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem protected_outputs {base : Val} (c : Invocation base) {m n : Mem}
    (agree : KeepsBorrowed (scopeAt c.cpu) m.read n.read) :
    readFp6 (byteView n) (output c.cpu) = readFp6 (byteView m) (output c.cpu) := by
  rw [readFp6_common, readFp6_common]
  apply readFp6_agree _ _ _ c.boundary.outputValid
  exact fun addr hit => congrArg (fun value => some (none, value)) (agree addr (.inr (.inl hit)))

private theorem Route.count {s : Cpu} {a : Authority} {trace : Trace} (r : Route s a trace) :
    (trace.events s).length = 308 := by
  have child := r.child.route
  simp only [Trace.events, Crypto.BlsFp2MulNr.X86_64.Trace.events, List.length_append, List.length_singleton,
    r.entry.event_count, r.high.event_count, r.middle.event_count, r.low.event_count, r.finish.event_count,
    child.prologue.event_count, child.subtract.event_count, child.args.event_count, child.addition.event_count,
    child.setup.event_count, child.copied.event_count, child.epilogue.event_count]
  decide +kernel

attribute [local irreducible] complete

set_option maxHeartbeats 6500000 in
private theorem complete_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ trace out, Route c.cpu c.authority trace ∧ ScheduledPath c.cpu c.authority env 0 c.cpu (trace.events c.cpu) out ∧
      Result c out ∧ ∀ e ∈ trace.events c.cpu, CallAccess (scopeAt c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨trace, route⟩ := run c.cpu c.boundary c.allowed c.placement
  have p := prepared c.cpu c.boundary.live
  obtain ⟨mem, scheduled, agree⟩ :=
    route.path.scheduled env c.permissions c.held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at scheduled
  have words := protected_outputs c agree
  have serialValue : (readFp6 (byteView (complete c.cpu).mem) (output c.cpu)).values =
      reference (readFp6 (byteView c.cpu.mem) (input c.cpu)).bytes := by
    rw [route.abi.memory, rotated_words c.cpu c.boundary route.child p route.rotation]
    exact coefficients_reference _ c.boundary.canonicalInput
  have value := (congrArg Coefficients.values words).trans serialValue
  refine ⟨trace, _, route, scheduled,
    ⟨value, route.abi.pc, route.abi.stack, route.abi.live, route.abi.saved, route.path.platform, ?_⟩,
    route.path.rights c.permissions⟩
  intro addr held excluded
  apply (agree addr held).trans
  have same := outside c.cpu c.boundary route.child p route.rotation addr (fun h => excluded (.inr h))
    (fun h => excluded (.inl h))
  rw [route.abi.memory]
  simpa only [byteView, Arm64.Memory.ofFn, Option.some.injEq, Prod.mk.injEq, true_and] using same

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => scopeAt c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 308
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu c.authority env 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp6_mul_v

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 16000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨trace, out, routes, scheduled, result, rights⟩ := complete_call c env
    refine ⟨out, trace.events c.cpu, scheduled, ?_, result, ?_⟩
    · change (trace.events c.cpu).length ≤ 308
      rw [routes.count]
    · intro e he a ha
      rw [List.mem_singleton.mp ha]
      exact rights e he
  · intro base a b envA envB same _
    obtain ⟨traceA, outA, routesA, scheduledA, _, _⟩ := complete_call a envA
    obtain ⟨traceB, outB, routesB, scheduledB, _, _⟩ := complete_call b envB
    have observed := public_trace routesA routesB a.boundary b.boundary same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, traceA.events a.cpu, (traceA.events a.cpu).length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost native
    exact native.1

#print axioms equal
end bls_fp6_mul_v
end Crypto.BlsFp6MulV.X86_64

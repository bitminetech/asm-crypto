import Proofs.BlsFp2MulNr.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2MulNr.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read Environment Event platformState savedReg ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside words_agree)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000

def codeRegion (s : Cpu) (i : Image) : Region := ⟨i.address s, byteLength i.bytes⟩

def scopeAt (s : Cpu) : BorrowScope where
  shared p := (∃ i : Image, (codeRegion s i).Contains p) ∨ (outerLink s).Contains p ∨
    (((whole (input s)).Contains p ∨ (pool s).Contains p) ∧
      ¬(whole (output s)).Contains p ∧ ¬(stack s).Contains p)
  exclusive p := (whole (output s)).Contains p ∨ (stack s).Contains p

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
  value : (readCoefficients (byteView out.mem) (output c.cpu)).values =
    reference (readCoefficients (byteView c.cpu.mem) (input c.cpu)).bytes
  returns : out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem protected_outputs {base : Val} (c : Invocation base) {m n : Mem}
    (agree : KeepsBorrowed (scopeAt c.cpu) m.read n.read) :
    readCoefficients (byteView n) (output c.cpu) = readCoefficients (byteView m) (output c.cpu) := by
  unfold readCoefficients
  apply congrArg₂ Coefficients.mk
  · have valid : (field (output c.cpu)).Valid := low_slice (output c.cpu) ▸
      slice_valid _ 0 48 c.boundary.outputValid (by change 0+48 ≤ 96; decide) (by decide)
    apply words_agree _ _ valid
    intro addr hit
    have held : (slice (whole (output c.cpu)) 0 48).Contains addr := (low_slice _).symm ▸ hit
    exact congrArg (fun value => some (none, value))
      (agree addr (.inr (.inl (slice_inside _ 0 48 c.boundary.outputValid (by change 0+48 ≤ 96; decide) (by decide) _ held))))
  · apply words_agree _ _ (slice_valid (whole (output c.cpu)) 48 48 c.boundary.outputValid
      (by change 48+48 ≤ 96; decide) (by decide))
    exact fun addr held => congrArg (fun value => some (none, value))
      (agree addr (.inr (.inl (slice_inside _ 48 48 c.boundary.outputValid (by change 48+48 ≤ 96; decide) (by decide) _ held))))

private theorem Route.count {s : Cpu} {a : Authority} {trace : Trace} (r : Route s a trace) :
    trace.events.length = 138 := by
  simp only [Trace.events, List.length_append, List.length_singleton, r.prologue.event_count,
    r.subtract.event_count, r.args.event_count, r.addition.event_count, r.setup.event_count,
    r.copied.event_count, r.epilogue.event_count]
  decide +kernel

attribute [local irreducible] complete

set_option maxHeartbeats 6500000 in
private theorem complete_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ trace out, Route c.cpu c.authority trace ∧ ScheduledPath c.cpu c.authority env 0 c.cpu trace.events out ∧
      Result c out ∧ ∀ e ∈ trace.events, CallAccess (scopeAt c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have add := add_effect c.cpu c.boundary (subtract_effect c.cpu c.boundary)
  have copied := copy_effect c.cpu c.boundary (ready_copy c.cpu add)
  have fin := serial_abi c.cpu c.boundary add copied
  obtain ⟨trace, routes, path⟩ := run c.cpu c.boundary c.allowed c.placement
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env c.permissions c.held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at scheduled
  have words := protected_outputs c agree
  have serialValue : (readCoefficients (byteView (complete c.cpu).mem) (output c.cpu)).values =
      reference (readCoefficients (byteView c.cpu.mem) (input c.cpu)).bytes := by
    rw [fin.memory, result_words c.cpu c.boundary add copied]
    exact coefficients_reference _ c.boundary.canonicalInput
  have value := (congrArg Coefficients.values words).trans serialValue
  refine ⟨trace, _, routes, scheduled, ⟨value, fin.pc, fin.stack, fin.live, fin.saved, path.platform, ?_⟩,
    path.rights c.permissions⟩
  intro addr held outside
  apply (agree addr held).trans
  have sameByte := X86_64.outside c.cpu c.boundary add copied addr (fun h => outside (.inr h)) (fun h => outside (.inl h))
  rw [fin.memory]
  simpa only [byteView, Arm64.Memory.ofFn, Option.some.injEq, Prod.mk.injEq, true_and] using sameByte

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
  stepBound := fun _ => 138
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu c.authority env 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp2_mul_nr

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 16000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨trace, out, routes, scheduled, result, rights⟩ := complete_call c env
    refine ⟨out, trace.events, scheduled, ?_, result, ?_⟩
    · change trace.events.length ≤ 138
      rw [routes.count]
    · intro e he a ha
      rw [List.mem_singleton.mp ha]
      exact rights e he
  · intro base a b envA envB same _
    obtain ⟨traceA, outA, routesA, scheduledA, _, _⟩ := complete_call a envA
    obtain ⟨traceB, outB, routesB, scheduledB, _, _⟩ := complete_call b envB
    have observed := public_trace routesA routesB a.boundary b.boundary same
    rw [← observed] at scheduledB
    exact ⟨outA, outB, traceA.events, traceA.events.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost native
    exact native.1

#print axioms equal
end bls_fp2_mul_nr
end Crypto.BlsFp2MulNr.X86_64

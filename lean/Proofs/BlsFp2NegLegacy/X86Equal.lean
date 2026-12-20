import Proofs.BlsFp2NegLegacy.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2NegLegacy.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read Environment Event platformState savedReg ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside words_agree)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000

open Crypto.BlsFp2MulNr.X86_64 (temporary input output)
open Crypto.BlsFp2Add.ARM64 (readCoefficients fieldRegion)

theorem low_slice (p : Val) : slice (fieldRegion p) 0 48 = block p := by
  simp [fieldRegion, slice, block]

def codeRegion (adx : Bool) (s : Cpu) (i : Image) : Region := ⟨Image.address adx s i, byteLength (Image.bytes adx i)⟩

def scopeAt (adx : Bool) (s : Cpu) : BorrowScope where
  shared p := (∃ i : Image, (codeRegion adx s i).Contains p) ∨ (outerLink s).Contains p ∨
    (((fieldRegion (input s)).Contains p ∨ (block (pool adx s.rip)).Contains p) ∧
      ¬(fieldRegion (output s)).Contains p ∧ ¬(stack s).Contains p)
  exclusive p := (fieldRegion (output s)).Contains p ∨ (stack s).Contains p

structure Invocation (adx : Bool) (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  boundary : Boundary adx cpu
  authority : Authority
  placement : Placed adx cpu cpu authority
  allowed : Grants adx cpu authority
  permissions : ScopedAuthority (scopeAt adx cpu) authority
  codeExtent : ∀ i, (codeRegion adx cpu i).Valid
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (input cpu).toNat % 8 = 0
  resultAligned : (output cpu).toNat % 8 = 0

variable {adx : Bool}

def Invocation.Environment {base : Val} (c : Invocation adx base) := Crypto.X86_64.Environment (scopeAt adx c.cpu)

private theorem Invocation.held {base : Val} (c : Invocation adx base) : ImageBorrow adx c.cpu (scopeAt adx c.cpu) := by
  constructor
  intro image i fit
  exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ fit⟩)

structure Result {base : Val} (c : Invocation adx base) (out : Cpu) : Prop where
  value : (readCoefficients (byteView out.mem) (output c.cpu)).values =
    BlsFp2Neg.reference (readCoefficients (byteView c.cpu.mem) (input c.cpu)).bytes
  returns : out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt adx c.cpu).protected p → ¬(scopeAt adx c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem protected_outputs {base : Val} (c : Invocation adx base) {m n : Mem}
    (agree : KeepsBorrowed (scopeAt adx c.cpu) m.read n.read) :
    readCoefficients (byteView n) (output c.cpu) = readCoefficients (byteView m) (output c.cpu) := by
  unfold readCoefficients
  apply congrArg₂ Coefficients.mk
  · have valid : (block (output c.cpu)).Valid := low_slice (output c.cpu) ▸
      slice_valid _ 0 48 c.boundary.output (by change 0+48 ≤ 96; decide) (by decide)
    apply words_agree _ _ valid
    intro addr hit
    have held : (slice (fieldRegion (output c.cpu)) 0 48).Contains addr := (low_slice _).symm ▸ hit
    exact congrArg (fun value => some (none, value))
      (agree addr (.inr (.inl (slice_inside _ 0 48 c.boundary.output (by change 0+48 ≤ 96; decide) (by decide) _ held))))
  · apply words_agree _ _ (slice_valid (fieldRegion (output c.cpu)) 48 48 c.boundary.output
      (by change 48+48 ≤ 96; decide) (by decide))
    exact fun addr held => congrArg (fun value => some (none, value))
      (agree addr (.inr (.inl (slice_inside _ 48 48 c.boundary.output (by change 48+48 ≤ 96; decide) (by decide) _ held))))

private theorem Route.count {s : Cpu} {a : Authority} {trace : Trace} (r : Route adx s a trace) :
    trace.events.length = 149 := by
  simp only [Trace.events, Events.all, List.length_append, List.length_singleton, r.first.event_count,
    r.low.setup.event_count, r.low.leaf.event_count, r.high.setup.event_count, r.high.leaf.event_count,
    r.last.event_count]
  decide +kernel

attribute [local irreducible] complete

set_option maxHeartbeats 6500000 in
private theorem complete_call {base : Val} (c : Invocation adx base) (env : c.Environment) :
    ∃ trace out, Route adx c.cpu c.authority trace ∧ ScheduledPath adx c.cpu c.authority env 0 c.cpu trace.events out ∧
      Result c out ∧ ∀ e ∈ trace.events, CallAccess (scopeAt adx c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have done := body adx c.cpu c.boundary
  have fin := serial_abi adx c.cpu c.boundary done
  obtain ⟨trace, routes, path⟩ := run c.cpu c.boundary c.allowed c.placement
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env c.permissions c.held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at scheduled
  have words := protected_outputs c agree
  have serialValue : (readCoefficients (byteView (complete adx c.cpu).mem) (output c.cpu)).values =
      BlsFp2Neg.reference (readCoefficients (byteView c.cpu.mem) (input c.cpu)).bytes := by
    rw [fin.memory]
    exact done.value
  have value := (congrArg Coefficients.values words).trans serialValue
  refine ⟨trace, _, routes, scheduled, ⟨value, fin.pc, fin.stack, fin.live, fin.saved, path.platform, ?_⟩,
    path.rights c.permissions⟩
  intro addr held outside
  apply (agree addr held).trans
  have sameByte := X86_64.outside adx c.cpu c.boundary done addr (fun h => outside (.inr h)) (fun h => outside (.inl h))
  rw [fin.memory]
  simpa only [byteView, Arm64.Memory.ofFn, Option.some.injEq, Prod.mk.injEq, true_and] using sameByte

def specification (adx : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation adx
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {_base} c => scopeAt adx c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 149
  scheduled := fun {_base} c env events out => ScheduledPath adx c.cpu c.authority env 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath adx c.cpu c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp2_neg_legacy

def requirements (adx : Bool) : Stateless.Requirements := (specification adx).requirements

set_option maxRecDepth 16000 in
theorem equal (adx : Bool) : Stateless.Equal (requirements adx) := by
  refine (specification adx).equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨trace, out, routes, scheduled, result, rights⟩ := complete_call c env
    refine ⟨out, trace.events, scheduled, ?_, result, ?_⟩
    · change trace.events.length ≤ 149
      rw [routes.count]
    · intro e he a ha
      rw [List.mem_singleton.mp ha]
      exact rights e he
  · intro base a b envA envB same _
    obtain ⟨traceA, outA, routesA, scheduledA, _, _⟩ := complete_call a envA
    obtain ⟨traceB, outB, routesB, scheduledB, _, _⟩ := complete_call b envB
    have observed := public_trace a.boundary b.boundary same routesA routesB
    rw [← observed] at scheduledB
    exact ⟨outA, outB, traceA.events, traceA.events.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost native
    exact native.1

#print axioms equal
end bls_fp2_neg_legacy
end Crypto.BlsFp2NegLegacy.X86_64

namespace Crypto.BlsFp2NegLegacy.X86_64.bls_fp2_neg_legacy

theorem baseline : Baseline.Stateless.Equal (specification false).requirements := equal false
theorem accelerated : Baseline.Stateless.Equal (specification true).requirements := equal true

#print axioms baseline
#print axioms accelerated
end Crypto.BlsFp2NegLegacy.X86_64.bls_fp2_neg_legacy

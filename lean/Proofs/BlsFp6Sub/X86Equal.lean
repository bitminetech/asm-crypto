import Proofs.BlsFp6Sub.X86Return
import Proofs.BlsFp6Sub.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp6Sub.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read Environment Event platformState savedReg ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Keccak256 (byteLength)

def imageRegion (s : Cpu) (image : Image) : Region :=
  ⟨image.address s, byteLength image.bytes⟩

def scopeAt (s : Cpu) : BorrowScope where
  shared p := (∃ image, (imageRegion s image).Contains p) ∨ (outerLink s).Contains p ∨
    (((left s).Contains p ∨ (right s).Contains p ∨ (constants s).Contains p) ∧
      ¬(destination s).Contains p ∧ ¬(stack s).Contains p)
  exclusive p := (destination s).Contains p ∨ (stack s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  boundary : Boundary cpu
  authority : Authority
  mapped : Placed cpu cpu authority
  allowed : Grants cpu authority
  codeExtent : ∀ image, (imageRegion cpu image).Valid
  separateResult : ∀ image, (destination cpu).Disjoint (imageRegion cpu image)
  separateStack : ∀ image, (stack cpu).Disjoint (imageRegion cpu image)
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  resultAligned : (destination cpu).base.toNat % 8 = 0
  leftAligned : (left cpu).base.toNat % 8 = 0
  rightAligned : (right cpu).base.toNat % 8 = 0
  poolAligned : (constants cpu).base.toNat % 8 = 0
  scope : ScopedAuthority (scopeAt cpu) authority

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scopeAt c.cpu)

private theorem Invocation.held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (scopeAt c.cpu) := by
  constructor
  intro image i fit
  exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ fit⟩)

private def expected (s : Cpu) : Value := reference (leftInput s).bytes (rightInput s).bytes

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  fieldValue : (readFp6 (byteView out.mem) (destination c.cpu).base).values = expected c.cpu
  returns : out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(destination c.cpu).Contains p → ¬(Crypto.BlsFp6Sub.X86_64.stack c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p

private theorem protected_outputs {base : Val} (c : Invocation base) {serialState : Cpu} {m : Mem}
    (agree : KeepsBorrowed (scopeAt c.cpu) serialState.mem.read m.read) :
    readFp6 (byteView m) (destination c.cpu).base =
      readFp6 (byteView serialState.mem) (destination c.cpu).base := by
  have group (lane : Fin 3) :
      readFp2 (byteView m) (coefficientRegion (destination c.cpu).base lane).base =
        readFp2 (byteView serialState.mem) (coefficientRegion (destination c.cpu).base lane).base := by
    apply fp2_bytes_agree _ _ (fp2_boundary c.boundary.dstValid lane)
    intro p inside
    simp only [byteView, Arm64.Memory.ofFn]
    apply congrArg (fun value => some (none, value))
    exact agree p (.inr (.inl (coefficient_in_full c.boundary.dstValid lane inside)))
  exact congrArg gatherFp6 (funext group)

attribute [local irreducible] fullRun

set_option maxRecDepth 16000 in
private theorem complete_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ trace out, Routes c.cpu c.authority trace ∧ ScheduledPath c.cpu c.authority env 0 c.cpu trace.events out ∧
      Result c out ∧ ∀ e ∈ trace.events, CallAccess (scopeAt c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨trace, routes, path⟩ := run c.cpu c.boundary c.mapped c.allowed
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env c.scope c.held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at scheduled
  have fin := serial c.cpu c.boundary
  have words := protected_outputs c agree
  have value := (congrArg Coefficients.values words).trans (serial_reference c.cpu c.boundary)
  refine ⟨trace, _, routes, scheduled,
    ⟨value, fin.pc, fin.sp, fin.live, fin.restored, path.platform, ?_⟩, path.rights c.scope⟩
  intro p held output stackSpace
  exact (agree p held).trans (fin.frame p output stackSpace)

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
  stepBound := fun _ => 396
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu c.authority env 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp6_sub

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 16000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨trace, out, routes, scheduled, result, rights⟩ := complete_call c env
    refine ⟨out, trace.events, scheduled, ?_, result, ?_⟩
    · change trace.events.length ≤ 396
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
end bls_fp6_sub
end Crypto.BlsFp6Sub.X86_64

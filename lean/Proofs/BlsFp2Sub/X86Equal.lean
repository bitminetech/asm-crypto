import Proofs.BlsFp2Sub.X86Result
import Proofs.BlsFp2Sub.X86Trace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Sub.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read Environment Event platformState savedReg ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Keccak256 (byteLength)

def imageRegion (s : Cpu) (image : Image) : Region :=
  ⟨image.address s, byteLength image.bytes⟩

def scopeAt (s : Cpu) : BorrowScope where
  shared p := (∃ image, (imageRegion s image).Contains p) ∨ (outerLink s).Contains p ∨
    (((left s).Contains p ∨ (right s).Contains p ∨ (modulusTable s).Contains p) ∧
      ¬(destination s).Contains p ∧ ¬(scratch s).Contains p)
  exclusive p := (destination s).Contains p ∨ (scratch s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  boundary : Boundary cpu
  authority : Authority
  mapped : Placed cpu cpu authority
  allowed : Grants cpu authority
  codeExtent : ∀ image, (imageRegion cpu image).Valid
  separateResult : ∀ image, (destination cpu).Disjoint (imageRegion cpu image)
  separateScratch : ∀ image, (scratch cpu).Disjoint (imageRegion cpu image)
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  resultAligned : (destination cpu).base.toNat % 8 = 0
  leftAligned : (left cpu).base.toNat % 8 = 0
  rightAligned : (right cpu).base.toNat % 8 = 0
  poolAligned : (modulusTable cpu).base.toNat % 8 = 0
  scope : ScopedAuthority (scopeAt cpu) authority

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scopeAt c.cpu)

private theorem Invocation.held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (scopeAt c.cpu) := by
  constructor
  intro image i fit
  exact .inl (.inl ⟨image, caller_region_contains_offset _ (c.codeExtent image) _ fit⟩)

private def expected (s : Cpu) : Nat × Nat :=
  reference (readCoefficients s (left s).base).bytes (readCoefficients s (right s).base).bytes

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  fieldValue : (readCoefficients out (destination c.cpu).base).values = expected c.cpu
  returns : out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(destination c.cpu).Contains p → ¬(scratch c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p

private theorem protected_outputs {base : Val} (c : Invocation base) {serialState : Cpu} {m : Mem}
    (agree : KeepsBorrowed (scopeAt c.cpu) serialState.mem.read m.read) :
    readCoefficients {serialState with mem := m} (destination c.cpu).base =
      readCoefficients serialState (destination c.cpu).base := by
  let p := (destination c.cpu).base
  have component (offset : Nat) (fits : offset + 48 ≤ 96) :
      readWords (byteView m) (p + BitVec.ofNat 64 offset) =
        readWords (byteView serialState.mem) (p + BitVec.ofNat 64 offset) := by
    apply words_from_read
    intro i
    have word : (byteView m).read64 (p + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i.val)) =
        (byteView serialState.mem).read64 (p + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i.val)) := by
      rw [← Crypto.X86_64.byteView_read64, ← Crypto.X86_64.byteView_read64]
      apply Mem.readN_congr
      intro j hj
      change j < 8 at hj
      apply agree
      apply Or.inr
      apply Or.inl
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ c.boundary.dstValid
      change offset + (8 * i.val + j) < 96
      have hi := i.isLt
      omega
    rw [word]
    fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]
  have h0 := component 0 (by decide)
  have h1 := component 48 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  simp only [readCoefficients, mem_layout]
  exact congrArg₂ Coefficients.mk h0 h1

set_option maxRecDepth 10000 in
private theorem complete_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ trace out, Routes c.cpu c.authority trace ∧ ScheduledPath c.cpu c.authority env 0 c.cpu trace.events out ∧
      Result c out ∧ ∀ e ∈ trace.events, CallAccess (scopeAt c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨trace, routes, path⟩ := run c.boundary c.mapped c.allowed
  obtain ⟨mem, scheduled, agree⟩ :=
    path.scheduled env c.scope c.held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at scheduled
  have fin := serial c.cpu c.boundary
  have words := (protected_outputs c agree).trans (final_words c.cpu c.boundary)
  refine ⟨trace, _, routes, scheduled,
    ⟨(congrArg Coefficients.values words).trans
      (coefficients_reference _ _ c.boundary.leftBound c.boundary.rightBound),
      fin.pc, fin.stack, fin.live, fin.saved, path.platform, ?_⟩, path.rights c.scope⟩
  intro p held output scratchSpace
  refine (agree p held).trans ?_
  have frame : (fullRun c.cpu).mem.read p = (highReturn c.cpu).mem.read p := by
    have memory := fin.memory.trans (upper_effect c.cpu c.boundary).memory.symm
    simpa only [byteView_read] using congrArg (fun m : Arm64.Memory => m.read8 p) memory
  exact frame.trans (outside_scratch_and_output c.cpu c.boundary p
    (caller_outside_delta _ c.boundary.dstValid p output)
    (caller_outside_delta _ c.boundary.scratchValid p scratchSpace))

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
  stepBound := fun _ => 122
  scheduled := fun {_base} c env events out => ScheduledPath c.cpu c.authority env 0 c.cpu events out
  costed := fun {_base} c env _ events out cost =>
    ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp2_sub

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 10000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨trace, out, routes, scheduled, result, rights⟩ := complete_call c env
    refine ⟨out, trace.events, scheduled, ?_, result, ?_⟩
    · change trace.events.length ≤ 122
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
end bls_fp2_sub
end Crypto.BlsFp2Sub.X86_64

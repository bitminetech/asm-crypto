import Proofs.Secp256k1PointMul.X86Public
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess byteView platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

def borrowScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ i : Image, (codeRegion base i).Contains p) ∨ (returnSlot s).Contains p ∨
    (tableAt base).Contains p ∨ (((input s).Contains p ∨ (exponent s).Contains p) ∧ ¬(output s).Contains p)
  exclusive p := (frame s).Contains p ∨ (output s).Contains p

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  invocation : Invocation base authority cpu
  permissions : ScopedAuthority (borrowScope base cpu) authority
  point : Point
  raw : PointAdd.X86_64.pointAt cpu (input cpu).base = residues point

abbrev Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (borrowScope base c.cpu)

structure ScheduledResult {base : Val} (c : Call base) (out : Cpu) : Prop where
  value : PointAdd.X86_64.pointAt out (output c.cpu).base =
    residues (reference (readLimbs (byteView c.cpu.mem) (exponent c.cpu).base).value c.point)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (returnSlot c.cpu).base
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : out.ms = none
  success : out.regs.get .rax = 0
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem code_held {base : Val} (c : Call base) (i : Image) (j : Nat)
    (inside : j < byteLength ((family base).bytes i)) :
    (borrowScope base c.cpu).protected ((family base).address i + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i, caller_region_contains_offset _ (c.invocation.extents i) j inside⟩)

private theorem realize {base : Val} (c : Call base) (env : c.Environment)
    {ideal : Cpu} {events : List Event} (path : LinkedReplay (family base) c.authority c.cpu events ideal)
    (result : Result c.cpu ideal (reference (readLimbs (byteView c.cpu.mem) (exponent c.cpu).base).value c.point)) :
    ∃ actual, LinkedSchedule (family base) c.authority env 0 c.cpu events actual ∧ ScheduledResult c actual ∧
      ∀ e ∈ events, CallAccess (borrowScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem, run, agreement⟩ := path.scheduled env c.permissions (code_held c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at run
  have point := point_stable (s := ideal) (t := {ideal with mem := mem}) c.invocation.outputWrite.valid rfl
    (fun p h => agreement p (.inr (.inr h)))
  refine ⟨_, run, ⟨point.trans result.value, result.stack, result.pc, result.registers, result.live, result.success,
    path.keeps_platform, ?_⟩, path.borrowed_accesses c.permissions⟩
  intro p held excluded
  exact (agreement p held).trans (result.outside p (fun h => excluded (.inl h)) (fun h => excluded (.inr h)))

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := ScheduledResult
  stepBound _ := instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace secp256k1_point_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨mid, trace, path, result, rounds, _⟩ := execute_native c.invocation c.point c.raw
    obtain ⟨actual, scheduled, correct, accesses⟩ := realize c env path result
    exact ⟨actual, (entryEvents c.cpu ++ trace) ++ finishEvents mid, scheduled, native_bound rounds, correct,
      fun e he event member => (List.mem_singleton.mp member).symm ▸ accesses e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, pathA, pathB, resultA, resultB⟩ :=
      execute_pair a.invocation b.invocation a.point b.point a.raw b.raw same
    obtain ⟨outA, ranA, _, _⟩ := realize a envA pathA resultA
    obtain ⟨outB, ranB, _, _⟩ := realize b envB pathB resultB
    exact ⟨outA, outB, events, events.length, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_point_mul
end Crypto.Secp256k1.PointMul.X86_64

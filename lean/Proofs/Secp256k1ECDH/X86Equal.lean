import Proofs.Secp256k1ECDH.X86Functional
namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)
open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
attribute [local irreducible] LiftX.lift initialKey

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

structure ScheduledResult {base : Val} (c : Call base) (out : Cpu) : Prop where
  status : out.regs.get .rax = statusCode (expected c.cpu)
  output : OutputMatches c.cpu out
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : out.ms = none
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem code_held {base : Val} (c : Call base) (i : Image) (j : Nat)
    (inside : j < byteLength ((family base).bytes i)) :
    (borrowScope base c.cpu).protected ((family base).address i + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) j inside⟩)

private theorem realize {base : Val} (c : Call base) (env : c.Environment)
    {ideal : Cpu} {events : List Event} (path : LinkedReplay (family base) c.authority c.cpu events ideal)
    (result : NativeResult c.cpu ideal) :
    ∃ actual, LinkedSchedule (family base) c.authority env 0 c.cpu events actual ∧ ScheduledResult c actual ∧
      ∀ e ∈ events, CallAccess (borrowScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem, run, agreement⟩ := path.scheduled env c.permissions (code_held c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at run
  refine ⟨_, run, ⟨result.status, ?_, result.stack, result.returns, result.saved, result.live,
    path.keeps_platform, ?_⟩, path.borrowed_accesses c.permissions⟩
  · have wanted := result.output
    unfold OutputMatches at wanted ⊢
    cases h : expected c.cpu with
    | invalidPeer | invalidScalar =>
      rw [h] at wanted
      intro p inside
      exact (agreement p (.inr (.inr inside))).trans (wanted p inside)
    | shared data =>
      rw [h] at wanted
      intro i
      have inside : (output c.cpu).Contains (c.cpu.regs.get .rdx + BitVec.ofNat 64 i.val) :=
        caller_region_contains_offset _ c.entry.outputWrite.valid i.val i.isLt
      exact (agreement _ (.inr (.inr inside))).trans (wanted i)
  · intro p held excluded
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
  stepBound _ := nativeBound
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace secp256k1_ecdh

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨ideal, events, path, result, bound⟩ := native_execution c
    obtain ⟨actual, scheduled, correct, accesses⟩ := realize c env path result
    exact ⟨actual, events, scheduled, bound, correct,
      fun e he event member => (List.mem_singleton.mp member).symm ▸ accesses e he⟩
  · intro base a b envA envB same _
    obtain ⟨_,_,events,pathA,pathB⟩ := paired a b same
    obtain ⟨memA, runA, _⟩ := pathA.scheduled envA a.permissions (code_held a) 0 a.cpu.mem (KeepsBorrowed.refl _ _)
    obtain ⟨memB, runB, _⟩ := pathB.scheduled envB b.permissions (code_held b) 0 b.cpu.mem (KeepsBorrowed.refl _ _)
    exact ⟨_, _, events, events.length, ⟨by simpa using runA, rfl⟩, ⟨by simpa using runB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_ecdh
end Crypto.Secp256k1.ECDH.X86_64

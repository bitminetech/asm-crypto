import Proofs.Secp256k1Decompress.X86Scheduled

namespace Crypto.Secp256k1.Decompress.X86_64
open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 23000
set_option maxHeartbeats 240000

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
  result := Outcome
  stepBound _ := stepBound
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace secp256k1_decompress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨u,events,path,result,bound⟩ := c.invocation.full
    obtain ⟨actual,scheduled,correct,access⟩ := realize c env path result.before result.after
    exact ⟨actual,events,scheduled,bound,correct,fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨_,_,events,pathA,pathB⟩ := paired a.invocation b.invocation same
    obtain ⟨memA,runA,_⟩ := pathA.scheduled envA a.permissions (code_held a) 0 a.cpu.mem (KeepsBorrowed.refl _ _)
    obtain ⟨memB,runB,_⟩ := pathB.scheduled envB b.permissions (code_held b) 0 b.cpu.mem (KeepsBorrowed.refl _ _)
    exact ⟨_,_,events,events.length,⟨by simpa using runA,rfl⟩,⟨by simpa using runB,rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_decompress

end Crypto.Secp256k1.Decompress.X86_64

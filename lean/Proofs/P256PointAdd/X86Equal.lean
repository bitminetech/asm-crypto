import Proofs.P256PointAdd.X86Bounds
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.PointAdd.X86_64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

structure Call (base : Address) where
  cpu : Cpu
  authority : Authority
  invocation : Invocation base authority cpu
  permissions : ScopedAuthority (borrowScope base cpu) authority
  codeValid : ∀ r, (codeRegion base r).Valid
  input : Point Montgomery
  second : Point Montgomery
  raw : pointAt cpu (cpu.regs.get .rdi) = residues input
  rawSecond : pointAt cpu (cpu.regs.get .rsi) = residues second

abbrev Call.Environment {base : Address} (c : Call base) := Crypto.X86_64.Environment (borrowScope base c.cpu)

structure ScheduledResult {base : Address} (c : Call base) (out : Cpu) : Prop where
  invocation : Result c.cpu out c.input c.second
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

theorem realize {base : Address} (c : Call base) (env : c.Environment) {ideal : Cpu} {events : List Event}
    (path : LinkedReplay (family base) c.authority c.cpu events ideal) (result : Result c.cpu ideal c.input c.second) :
    ∃ actual, LinkedSchedule (family base) c.authority env 0 c.cpu events actual ∧ ScheduledResult c actual ∧
      ∀ event ∈ events, CallAccess (borrowScope base c.cpu) (ReportedAccess event.1 event.2.1 event.2.2) := by
  have code (r : Image) (off : Nat) (within : off < byteLength r.bytes) :
      (borrowScope base c.cpu).protected (r.address base + BitVec.ofNat 64 off) :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, caller_region_contains_offset _ (c.codeValid r) off within⟩))))
  obtain ⟨memory, scheduled, agrees⟩ := path.scheduled env c.permissions code 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  refine ⟨_, scheduled, ⟨observable_result c.invocation result memory agrees, path.keeps_platform, ?_⟩,
    path.borrowed_accesses c.permissions⟩
  intro p protectedByte readonly
  exact (agrees p protectedByte).trans (path.keeps_unwritable p (fun write => readonly (c.permissions.write p write)))

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.permitted tick cpu
  result := ScheduledResult
  stepBound _ := instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace p256_point_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨last, _, _, _, _, path, result⟩ := execute_invocation c.cpu c.input c.second c.invocation c.raw c.rawSecond
    obtain ⟨actual, scheduled, correct, access⟩ := realize c env path result
    exact ⟨actual, invocationTrace c.cpu last, scheduled, invocation_bound _ _, correct,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, pathA, pathB, resultA, resultB⟩ :=
      execute_pair a.cpu b.cpu a.input a.second b.input b.second a.invocation b.invocation same a.raw a.rawSecond b.raw b.rawSecond
    obtain ⟨outA, ranA, _, _⟩ := realize a envA pathA resultA
    obtain ⟨outB, ranB, _, _⟩ := realize b envB pathB resultB
    exact ⟨outA, outB, events, events.length, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end p256_point_add
end Crypto.P256.PointAdd.X86_64

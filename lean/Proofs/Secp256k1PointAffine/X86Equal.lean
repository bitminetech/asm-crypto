import Proofs.Secp256k1PointAffine.X86TraceBound
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModMul.X86_64 (readLimbs)

set_option maxRecDepth 19500
set_option maxHeartbeats 9000000

def codeRegion (base : Address) (r : Image) : Region := ⟨r.address base, byteLength r.bytes⟩

def borrowScope (base : Address) (s : Cpu) : BorrowScope where
  shared p := (∃ r : Image, (codeRegion base r).Contains p) ∨ (returnBuffer s).Contains p ∨
    (modulusTable base).Contains p ∨ (exponentTable base).Contains p ∨
    (inputBuffer s).Contains p
  exclusive p := (stackBuffer s).Contains p ∨ (outputBuffer s).Contains p

structure Call (base : Address) where
  cpu : Cpu
  authority : Authority
  invocation : Invocation base authority cpu
  permissions : ScopedAuthority (borrowScope base cpu) authority
  codeValid : ∀ r, (codeRegion base r).Valid

abbrev Call.Environment {base : Address} (c : Call base) := Crypto.X86_64.Environment (borrowScope base c.cpu)

structure ScheduledResult {base : Address} (c : Call base) (out : Cpu) : Prop where
  output : readPair out c.cpu = reference c.invocation.inputPoint
  success : out.regs.get .rax = 0
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (returnBuffer c.cpu).base
  registers : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)
  live : out.ms = none
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem code_held {base : Address} (c : Call base) (r : Image) (i : Nat) (inside : i < byteLength r.bytes) :
    (borrowScope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeValid r) i inside⟩)

private theorem result_agrees {base : Address} (c : Call base) {native : Cpu} (m : Mem)
    (result : Result c.cpu native c.invocation.inputPoint) (platform : platformState native = platformState c.cpu)
    (memory : KeepsBorrowed (borrowScope base c.cpu) native.mem.read m.read) :
    ScheduledResult c {native with mem := m} := by
  refine ⟨?_, result.success, result.stack, result.returns, result.registers, result.live, platform, ?_⟩
  · have same (p : Val) (inside : (outputBuffer c.cpu).Contains p) : m.read p = native.mem.read p :=
      memory p (.inr (.inr inside))
    have x := read_limbs_agree c.invocation.output.extent same 0 (by change 0 + 32 ≤ 64; decide)
    have y := read_limbs_agree c.invocation.output.extent same 32 (by change 32 + 32 ≤ 64; decide)
    have serial := result.output
    unfold readPair at serial ⊢
    change ((readLimbs m (outputBuffer c.cpu).base).value,
      (readLimbs m ((outputBuffer c.cpu).base + 32#64)).value) = _
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x
    rw [x, y]
    exact serial
  · intro p held notOwned
    exact (memory p held).trans (result.outside p (fun s => notOwned (.inl s)) (fun d => notOwned (.inr d)))

private theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {ideal : Cpu} {events : List Event} (path : LinkedReplay (family base) c.authority c.cpu events ideal)
    (result : Result c.cpu ideal c.invocation.inputPoint) :
    ∃ actual, LinkedSchedule (family base) c.authority env 0 c.cpu events actual ∧ ScheduledResult c actual ∧
      ∀ e ∈ events, CallAccess (borrowScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem, run, agreement⟩ := path.scheduled env c.permissions (code_held c) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at run
  exact ⟨_, run, result_agrees c mem result path.keeps_platform agreement, path.borrowed_accesses c.permissions⟩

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
  stepBound _ := stepBound
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SameEntry a.cpu b.cpu

namespace secp256k1_point_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨state, child, path, result, _⟩ := c.invocation.execute
    obtain ⟨actual, run, correct, access⟩ := realize c env path result
    exact ⟨actual, _, run, transcript_bound c.cpu state child, correct,
      fun e he event member => (List.mem_singleton.mp member).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, pathA, pathB, resultA, resultB⟩ := a.invocation.execute_pair b.invocation same
    obtain ⟨actualA, runA, _, _⟩ := realize a envA pathA resultA
    obtain ⟨actualB, runB, _, _⟩ := realize b envB pathB resultB
    exact ⟨actualA, actualB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_point_affine
end Crypto.Secp256k1.PointAffine.X86_64

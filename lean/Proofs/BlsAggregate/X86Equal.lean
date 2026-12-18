import Proofs.BlsAggregate.X86Admission
import Proofs.BlsAggregate.X86Widen
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable [FeatureProfile]

open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG1Mul.Standard.X86_64 (clipped_subset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)

def Execution {base : Val} (c : Call base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  Scheduled hasADX base c.outer env 0 c.cpu events out ∧
    ∃ serial, Path hasADX base (authority base c.cpu c.outer) c.cpu events serial ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

structure CallerResult {base : Val} (c : Call base) (out : Cpu) : Prop where
  abi : BlsG2Uncompress.X86_64.CallerABI c.cpu out
  platform : platformState out = platformState c.cpu
  statusEq : out.regs.get .rax = status (entries c.cpu)
  value : ∀ sig, reference (entries c.cpu) = .ok sig → outputBytes (byteView out.mem) (output c.cpu).base = sig
  failure : status (entries c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p
  readonly : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

omit [FeatureProfile] in
theorem cell_read {m n : Mem} {p : Val} (h : (byteView m).cells p = (byteView n).cells p) :
    m.read p = n.read p := by
  simpa [byteView,Arm64.Memory.ofFn] using h

theorem realize {base : Val} (c : Call base) (env : c.Environment) {endState : Cpu} {es : List Event}
    (path : Path hasADX c.cpu.rip (authority base c.cpu c.outer) c.cpu es endState)
    (result : Result c.cpu endState) :
    ∃ out, Execution c env es out ∧ CallerResult c out ∧
      ∀ e ∈ es, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have images := c.invocation.images
  rw [c.pc] at images path
  obtain ⟨m,walk,held⟩ := path.scheduled env c.rights images 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at walk
  have outside p (off : ¬(scopeAt base c.cpu).exclusive p) : endState.mem.read p = c.cpu.mem.read p :=
    cell_read (result.post.frame p (fun h => off (.inl h)) (fun h => off (.inr h)))
  refine ⟨_,⟨walk.weaken (clipped_subset _ _ _),endState,path,outside⟩,
    ⟨⟨result.abi.stack,result.abi.returnPC,result.abi.saved,result.abi.live⟩,
      result.platform,result.statusEq,?_,?_,?_⟩,path.rights c.rights⟩
  · intro sig ok
    refine Eq.trans ?_ (result.post.value sig ok)
    apply Vector.ext
    intro i fits
    simp only [outputBytes,Vector.getElem_ofFn,Crypto.X86_64.byteView_read]
    exact congrArg UInt8.ofBitVec (held _ (.inr (.inr (caller_region_contains_offset _ c.invocation.placed.dest i fits))))
  · intro bad x hit
    exact (held x (.inr (.inr hit))).trans (cell_read (result.post.failure bad x hit))
  · intro p hi off
    exact (held p hi).trans (outside p off)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := CallerResult
  stepBound := fun c => instructionBound c.cpu
  scheduled := Execution
  costed := fun c env profile events out cost => Execution c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_aggregate

def profileRequirements : Stateless.Requirements := specification.requirements

theorem profileEqual : Stateless.Equal profileRequirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨_,_,es,run,_,bound,result,_⟩ :=
      paired_serial c.invocation.resources c.invocation.resources ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    obtain ⟨out,scheduled,valid,allowed⟩ := realize c env run result
    exact ⟨out,es,scheduled,bound,valid,
      fun e hit a member => (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_,_,es,runA,runB,_,valueA,valueB⟩ := paired_serial a.invocation.resources b.invocation.resources same
    obtain ⟨outA,scheduledA,_,_⟩ := realize a envA runA valueA
    obtain ⟨outB,scheduledB,_,_⟩ := realize b envB runB valueB
    exact ⟨outA,outB,es,(es.map profile).sum,⟨scheduledA,rfl⟩,⟨scheduledB,rfl⟩⟩

def requirements : Stateless.Requirements := @profileRequirements ⟨false⟩

omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @profileEqual ⟨false⟩

end bls_aggregate

namespace ADX.bls_aggregate

def requirements : Stateless.Requirements := @X86_64.bls_aggregate.profileRequirements ⟨true⟩

omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @X86_64.bls_aggregate.profileEqual ⟨true⟩

end ADX.bls_aggregate

#print axioms cell_read
#print axioms realize
#print axioms bls_aggregate.profileEqual
#print axioms bls_aggregate.equal
#print axioms ADX.bls_aggregate.equal

end Crypto.BlsAggregate.X86_64

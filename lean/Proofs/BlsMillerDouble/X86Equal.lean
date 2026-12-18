import Proofs.BlsMillerDouble.X86Serial
import Proofs.BlsMiller.X86Agreement
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
namespace Crypto.BlsMillerDouble.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Add.X86_64 (CanRead linkRegion)
open Crypto.BlsMiller (Inputs)
open Crypto.BlsMiller.X86_64 (Raw scopeAt arithmeticPool clip clip_link clip_subset clip_scoped
  ScheduledPath Path output_agrees)
variable [FeatureProfile]

def scope (s : Cpu) := scopeAt false s (locations s) 824

structure Caller (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  raw : Raw false cpu authority (locations cpu) 824
  live : cpu.ms = none
  aligned : (arithmeticPool false cpu .multiply).base.toNat % 8 = 0
  link : CanRead (linkRegion cpu) authority
  target : X86.canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  inputs : Inputs (locations cpu) (byteView cpu.mem)

variable {base : Val}

def Caller.borrow (c : Caller base) : Authority :=
  clip false c.cpu c.authority (locations c.cpu) 824

theorem Caller.entry (c : Caller base) : Entry c.cpu c.borrow :=
  ⟨c.raw.context,c.live,c.aligned,clip_link c.link,c.target⟩

def Execution (c : Caller base) (env : Environment (scope c.cpu)) (es : List Event)
    (out : Cpu) : Prop :=
  ScheduledPath false c.cpu c.authority env 0 c.cpu es out ∧
  ∃ physical, Path false c.cpu c.authority c.cpu es physical ∧ Outcome c.cpu physical ∧
    ∀ p, ¬(scope c.cpu).exclusive p → physical.mem.read p = c.cpu.mem.read p

structure Result (c : Caller base) (out : Cpu) : Prop where
  outcome : Outcome c.cpu out
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

theorem execute_call (c : Caller base) (env : Environment (scope c.cpu)) :
    ∃ out es, Execution c env es out ∧ Result c out ∧ Transcript c.cpu c.borrow es ∧
      ∀ e ∈ es, CallAccess (scope c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨physical,es,path,res,record,same⟩ := serial c.entry c.inputs
  obtain ⟨mem,walk,data⟩ := path.scheduled env clip_scoped c.raw.bounds.holds
    0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at walk
  have space := c.raw.bounds.space.toExtents
  refine ⟨{physical with mem := mem},es,⟨walk.weaken clip_subset,
    physical,path.weaken clip_subset,res,same⟩,
    ⟨⟨res.status,res.link,res.live,res.stack,res.saved,?_,?_⟩,path.platform,
      fun p held away => (data p held).trans (same p away)⟩,record,path.rights clip_scoped⟩
  · exact (output_agrees (p := (locations c.cpu).line) data (space.bank .line (by decide))
      (fun _ hit => .inr (.inr (.inl hit)))).trans res.line
  · exact (output_agrees (p := (locations c.cpu).t) data (space.bank .state (by decide))
      (fun _ hit => .inr (.inl hit))).trans res.point

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := fun c => Environment (scope c.cpu)
  Profile := fun _ => Event → Nat
  scope := fun c => scope c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun c => traceBound c.cpu
  scheduled := Execution
  costed := fun c env profile es out cost => Execution c env es out ∧ cost = (es.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

#print axioms Caller.entry
#print axioms execute_call

namespace bls_miller_double

def profileRequirements : Stateless.Requirements := specification.requirements

theorem profileEqual : Stateless.Equal profileRequirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out,es,walk,res,record,rights⟩ := execute_call c env
    exact ⟨out,es,walk,record.count.le,res,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ rights e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA,es,walkA,_,left,_⟩ := execute_call a envA
    obtain ⟨outB,fs,walkB,_,right,_⟩ := execute_call b envB
    rw [← left.public right a.entry b.entry same] at walkB
    exact ⟨outA,outB,es,(es.map profile).sum,⟨walkA,rfl⟩,⟨walkB,rfl⟩⟩

#print axioms profileEqual

def requirements : Stateless.Requirements := @profileRequirements ⟨false⟩

omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @profileEqual ⟨false⟩

#print axioms equal

end bls_miller_double

namespace ADX.bls_miller_double

def requirements : Stateless.Requirements := @X86_64.bls_miller_double.profileRequirements ⟨true⟩

omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @X86_64.bls_miller_double.profileEqual ⟨true⟩

#print axioms equal

end ADX.bls_miller_double
end Crypto.BlsMillerDouble.X86_64

import Proofs.BlsG2InSubgroup.X86Complete
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2InSubgroupImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}

open Crypto.X86_64 (byteView_write64 byteView_read64)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state callerStack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Add.ARM64 (word_store_outside)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

open Crypto.HMACSHA256 (BorrowedNative)

structure Result (c : Resources base) (out : Cpu) : Prop where
  value : (byteView out.mem).read64 (c.cpu.regs.get .rsi) = bit (test (inputPoint c.cpu))
  ethlib : BlsG2Double.onCurve (inputPoint c.cpu) →
    (byteView out.mem).read64 (c.cpu.regs.get .rsi) =
      bit (EthLib.Cryptography.Bls.G2.inSubgroup (inputPoint c.cpu))
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

def Resources.Environment (c : Resources base) := Crypto.X86_64.Environment (scopeAt base c.cpu)

def Executed (c : Resources base) (env : c.Environment) (e : Trace) (out : Cpu) :=
  Scheduled base c.authority env 0 c.cpu e out ∧
    ∃ serial, Complete c serial e ∧ KeepsBorrowed (scopeAt base c.cpu) serial.mem.read out.mem.read

theorem realize (env : c.Environment) (x : Complete c s e) :
    ∃ out, Executed c env e out ∧ Result c out ∧ Permits (scopeAt base c.cpu) e := by
  obtain ⟨m,run,data⟩ := x.path.schedule env 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have answer : (byteView m).read64 (c.cpu.regs.get .rsi) = bit (test (inputPoint c.cpu)) := by
    refine Eq.trans ?_ x.value
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    have h := caller_region_contains_offset _ c.flagValid _ i.isLt
    exact congrArg (fun b => some (none,b)) (data _ (.inr (.inr h)))
  exact ⟨{s with mem := m},⟨run,s,x,data⟩,
    ⟨answer,fun curve => answer.trans (congrArg bit (reference_agrees _ curve)),x.pc,x.stack,x.saved,x.status,x.live,x.path.platform,
      fun p grant away => (data p grant).trans (x.frame p away)⟩,x.path.rights⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c
  stepBound := fun _ => stepsBound
  scheduled := fun c => Executed c
  costed := fun c env _ events out cost => Executed c env events out ∧ cost = events.length
  samePublic a b := Same a.cpu b.cpu

namespace bls_g2_in_subgroup
def profileRequirements : Stateless.Requirements := specification.requirements

theorem profileEqual : Stateless.Equal profileRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_,_,events,steps,x,_⟩ := native_pair (c := c) (d := c) (by constructor <;> rfl)
    obtain ⟨out, walk, result, rights⟩ := realize env x
    exact ⟨out, events, walk, steps, result,
      fun e member a hit => (List.mem_singleton.mp hit).symm ▸ rights e member⟩
  · intro base a b envA envB same _
    obtain ⟨_,_,e,_,x,y⟩ := native_pair (c := a) (d := b) same
    obtain ⟨outA, pathA, _, _⟩ := realize envA x
    obtain ⟨outB, pathB, _, _⟩ := realize envB y
    exact ⟨outA, outB, e, e.length, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩⟩

def requirements : Stateless.Requirements := @profileRequirements ⟨false⟩

omit [BlsG2Double.X86_64.FeatureProfile] in
theorem equal : Stateless.Equal requirements := @profileEqual ⟨false⟩

#print axioms equal

end bls_g2_in_subgroup

namespace ADX.bls_g2_in_subgroup

def requirements : Stateless.Requirements := @X86_64.bls_g2_in_subgroup.profileRequirements ⟨true⟩

omit [BlsG2Double.X86_64.FeatureProfile] in
theorem equal : Stateless.Equal requirements := @X86_64.bls_g2_in_subgroup.profileEqual ⟨true⟩

#print axioms equal

end ADX.bls_g2_in_subgroup
end Crypto.BlsG2InSubgroup.X86_64

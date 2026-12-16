import Proofs.BlsG2InSubgroup.RISCVRetirement
import Proofs.BlsG2InSubgroup.RISCVComplete
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

def Execution (c : Resources base) (env : c.Environment) (events : Trace) (out : CPU) : Prop :=
  ∃ machine serial, Physical c.cpu env.toAmbient 0 env.initial c.cpu c.cpu events machine serial out ∧
    Retirement env.toAmbient.schedule 0 env.initial c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.initial machine ∧
    BorrowAgreement (scopeAt c.cpu).protected serial out ∧
    serial.mem.read64 (c.cpu.reg 11) = bit (test (inputPoint c.cpu)) ∧
    Returned c.cpu serial ∧ Platform c.cpu serial ∧
    ∀ p, ¬(scopeAt c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

structure Result {base : Addr} (c : Resources base) (out : CPU) : Prop where
  value : out.mem.read64 (c.cpu.reg 11) = bit (test (inputPoint c.cpu))
  ethlib : BlsG2Double.onCurve (inputPoint c.cpu) →
    out.mem.read64 (c.cpu.reg 11) = bit (EthLib.Cryptography.Bls.G2.inSubgroup (inputPoint c.cpu))
  caller : Returned c.cpu out
  platform : Platform c.cpu out
  frame : ∀ p, (scopeAt c.cpu).protected p → ¬(scopeAt c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem realize {c : Resources base} {env : c.Environment} (x : Complete env s e) :
    ∃ out, Execution c env e out ∧ Result c out ∧ Permits (scopeAt c.cpu) e := by
  obtain ⟨m,out,h⟩ := x.history
  have a := h.live.agree
  have reg (i : Reg) : out.reg i = s.reg i := by simp only [CPU.reg,a.registers]
  have answer : out.mem.read64 (c.cpu.reg 11) = bit (test (inputPoint c.cpu)) :=
    by
      refine Eq.trans ?_ x.value
      apply read64_eq_of_cells
      intro i
      have h := caller_region_contains_offset _ c.flagValid _ i.isLt
      exact (a.memory _ (.inr (.inr h))).symm
  exact ⟨out,⟨m,s,h.path,h.path.retirement,h.live.state,h.stable,a,x.value,x.caller,x.platform,x.frame⟩,
    ⟨answer,fun curve => answer.trans (congrArg bit (reference_agrees _ curve)),⟨a.pc.symm.trans x.caller.pc,(reg _).trans x.caller.sp,
      fun i => (reg _).trans (x.caller.saved i),(reg _).trans x.caller.status⟩,
      ⟨(reg _).trans x.platform.1,(reg _).trans x.platform.2⟩,
      fun p grant away => (a.memory p grant).symm.trans (x.frame p away)⟩,h.permitted⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => List Access → Nat
  scope := fun c => scopeAt c.cpu
  accesses row := row.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c
  stepBound := fun _ => stepsBound
  scheduled := fun c env events out => Execution c env events out
  costed := fun c env profile events out cost => Execution c env events out ∧ cost = (events.map profile).sum
  samePublic a b := Same a.cpu b.cpu

namespace bls_g2_in_subgroup
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨_,_,events,count,x,_⟩ := native_pair env env ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨out,path,result,rights⟩ := realize x
    refine ⟨out,events,path,count,result,?_⟩
    intro row seen event member
    obtain ⟨access,h,rfl⟩ := List.mem_map.mp member
    exact rights row seen access h
  · intro base a b envA envB same profile
    obtain ⟨_,_,events,_,x,y⟩ := native_pair envA envB same
    obtain ⟨left,p,_,_⟩ := realize x
    obtain ⟨right,q,_,_⟩ := realize y
    exact ⟨left,right,events,(events.map profile).sum,⟨p,rfl⟩,⟨q,rfl⟩⟩

#print axioms equal
end bls_g2_in_subgroup
end Crypto.BlsG2InSubgroup.RISCV64

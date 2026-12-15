import Proofs.Secp256k1PublicKey.GeneratorBridge
import Proofs.Secp256k1PublicKey.X86PublicAccepted
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.PublicKey.X86_64
open X86
open Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

def codeRegion (base : Val) (r : Image) : Region := ⟨(family base).address r, byteLength ((family base).bytes r)⟩
def borrowScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ i : Image, (codeRegion base i).Contains p) ∨ (returnSlot s).Contains p ∨
    (constants base).Contains p ∨ (input s).Contains p
  exclusive p := (frame s).Contains p ∨ (output s).Contains p

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : Entry base authority cpu
  placement : Placement base authority cpu
  literals : TableValues base cpu
  codeValid : ∀ i, (codeRegion base i).Valid
  permissions : ScopedAuthority (borrowScope base cpu) authority

abbrev Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (borrowScope base c.cpu)

theorem Call.extents {base : Val} (c : Call base) : AffineCodeExtents base := by
  refine ⟨?_, affine_multiply_extent c.placement⟩
  exact c.codeValid (.affine (.leaf .power))

structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  acceptance : valid (inputValue s) = valid (inputValue t)

structure ScheduledResult {base : Val} (c : Call base) (out : Cpu) : Prop where
  status : out.regs.get .rax = if (derive (inputValue c.cpu)).isSome then 0#64 else 4#64
  output : OutputMatches c.cpu out
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : out.ms = none
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p
  upstream : OutputMatches c.cpu out → ethlibOutput (inputValue c.cpu)
    (fun i => out.mem.read (c.cpu.regs.get .rsi + BitVec.ofNat 64 i.val))
    (∀ p, (Crypto.Secp256k1.PublicKey.X86_64.output c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p)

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
    path.keeps_platform, ?_, fun h => ethlibOutput_of_local _ _ _ h⟩, path.borrowed_accesses c.permissions⟩
  · have wanted := result.output
    unfold OutputMatches at wanted ⊢
    cases h : derive (inputValue c.cpu) with
    | none =>
      rw [h] at wanted
      intro p inside
      exact (agreement p (.inr (.inr inside))).trans (wanted p inside)
    | some data =>
      rw [h] at wanted
      intro i
      have inside : (output c.cpu).Contains (c.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) :=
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

namespace secp256k1_public_key

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨ideal, events, path, result, bound⟩ := native_execution c.entry c.placement c.literals c.extents
    obtain ⟨actual, scheduled, correct, accesses⟩ := realize c env path result
    exact ⟨actual, events, scheduled, bound, correct,
      fun e he event member => (List.mem_singleton.mp member).symm ▸ accesses e he⟩
  · intro base a b envA envB same _
    cases choice : valid (inputValue a.cpu) with
    | false =>
      have other := same.acceptance.symm.trans choice
      obtain ⟨events, pathA, pathB, _, _⟩ := rejected_pair a.entry b.entry same.stack same.input choice other
      obtain ⟨memA, runA, _⟩ := pathA.scheduled envA a.permissions (code_held a) 0 a.cpu.mem (KeepsBorrowed.refl _ _)
      obtain ⟨memB, runB, _⟩ := pathB.scheduled envB b.permissions (code_held b) 0 b.cpu.mem (KeepsBorrowed.refl _ _)
      exact ⟨_, _, events, events.length, ⟨by simpa using runA, rfl⟩, ⟨by simpa using runB, rfl⟩⟩
    | true =>
      have other := same.acceptance.symm.trans choice
      obtain ⟨_, _, events, pathA, pathB⟩ := accepted_pair a.entry b.entry a.placement b.placement a.literals b.literals
        a.extents same.stack same.input same.output choice other
      obtain ⟨memA, runA, _⟩ := pathA.scheduled envA a.permissions (code_held a) 0 a.cpu.mem (KeepsBorrowed.refl _ _)
      obtain ⟨memB, runB, _⟩ := pathB.scheduled envB b.permissions (code_held b) 0 b.cpu.mem (KeepsBorrowed.refl _ _)
      exact ⟨_, _, events, events.length, ⟨by simpa using runA, rfl⟩, ⟨by simpa using runB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_public_key
end Crypto.Secp256k1.PublicKey.X86_64

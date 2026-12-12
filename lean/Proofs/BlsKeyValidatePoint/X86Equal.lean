import Proofs.BlsKeyValidatePoint.X86Serial
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess byteView)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerOutput callerLink callerPoint)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority clipped_scoped)
open Crypto.BlsG1InSubgroup.X86_64 (read_point_frame)
open Crypto.BlsG1Double (readPoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def imageRegion (adx : Bool) (base : Val) (i : LinkedImage adx) : Region :=
  ⟨(family adx base).address i, byteLength ((family adx base).bytes i)⟩

def codeAt (adx : Bool) (base : Val) (p : Val) : Prop :=
  ∃ i, (imageRegion adx base i).Contains p

def literalAt (adx : Bool) (base : Val) (p : Val) : Prop :=
  (∃ k, (BlsG1Uncompress.X86_64.linkedLiteral adx (parserBase base) k).Contains p) ∨
  BlsG1InSubgroup.X86_64.literalAt adx (subgroupBase base) p

def scope (adx : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeAt adx base p ∨ literalAt adx base p ∨ (callerInput s).Contains p ∨ (callerLink s).Contains p
  exclusive p := (workStack s).Contains p ∨ (callerOutput s).Contains p

def callerAuthority (adx : Bool) (base : Val) (s : Cpu) (outer : Authority) : Authority :=
  clippedAuthority outer (scope adx base s) (codeAt adx base)

structure Caller (base : Val) where
  adx : Bool
  cpu : Cpu
  outer : Authority
  resources : Resources adx base (callerAuthority adx base cpu outer) cpu
  wrapperValid : (imageRegion adx base (.inl ())).Valid

def Caller.Environment {base : Val} (c : Caller base) := Crypto.X86_64.Environment (scope c.adx base c.cpu)

def SameCaller {base : Val} (a b : Caller base) : Prop := a.adx = b.adx ∧ SamePublic a.cpu b.cpu

theorem Caller.code_held {base : Val} (c : Caller base) (i : LinkedImage c.adx) (j : Nat)
    (fits : j < byteLength ((family c.adx base).bytes i)) :
    (scope c.adx base c.cpu).protected ((family c.adx base).address i + BitVec.ofNat 64 j) := by
  have valid : (imageRegion c.adx base i).Valid := by
    rcases i with _ | i | i
    · exact c.wrapperValid
    · exact c.resources.parser.image.codeValid i
    · exact c.resources.subgroup.valid i
  exact .inl (.inl ⟨i, caller_region_contains_offset _ valid j fits⟩)

private theorem scheduled_authority {base : Val} {c : Caller base} (env : c.Environment)
    {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule (family c.adx base) (callerAuthority c.adx base c.cpu c.outer) env tick s events t) :
    LinkedSchedule (family c.adx base) c.outer env tick s events t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    refine .step live fetched form observed ⟨fun p h => ⟨(grants.1 p h).1, (grants.1 p h).2.1⟩, ?_⟩ ih
    intro a seen p inside
    obtain ⟨address, rights⟩ := grants.2 a seen p inside
    refine ⟨address, ?_⟩
    cases writing : a.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true] at rights ⊢
    all_goals exact rights.1

def Scheduled {base : Val} (c : Caller base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  let rights := callerAuthority c.adx base c.cpu c.outer
  LinkedSchedule (family c.adx base) c.outer env 0 c.cpu events out ∧
    ∃ serial, LinkedReplay (family c.adx base) rights c.cpu events serial ∧
      ∀ p, ¬(scope c.adx base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

structure CallerResult {base : Val} (c : Caller base) (out : Cpu) : Prop where
  functional : Result c.cpu out
  readonly : ∀ p, (scope c.adx base c.cpu).protected p → ¬(scope c.adx base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem realize {base : Val} (c : Caller base) (env : c.Environment) {endState : Cpu} {es : List Event}
    (path : LinkedReplay (family c.adx base) (callerAuthority c.adx base c.cpu c.outer) c.cpu es endState)
    (result : Result c.cpu endState) :
    ∃ out, Scheduled c env es out ∧ CallerResult c out ∧
      ∀ e ∈ es, CallAccess (scope c.adx base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have ownedRights : ScopedAuthority (scope c.adx base c.cpu) (callerAuthority c.adx base c.cpu c.outer) :=
    clipped_scoped _ _ _ (fun _ hit => .inl (.inl hit))
  obtain ⟨m, walk, held⟩ := path.scheduled env ownedRights c.code_held 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at walk
  have unchanged p (outside : ¬(scope c.adx base c.cpu).exclusive p) :=
    path.keeps_unwritable p (fun w => outside w.2)
  refine ⟨_, ⟨scheduled_authority (c := c) env walk, endState, path, unchanged⟩, ⟨⟨⟨result.abi.stack, result.abi.returnPC, result.abi.saved, result.abi.live⟩, result.preservedPlatform,result.status,?_,?_⟩,?_⟩,
    path.borrowed_accesses ownedRights⟩
  · intro point ok
    refine Eq.trans (b := callerPoint c.cpu endState) ?_ (result.success point ok)
    change readPoint (byteView m) (c.cpu.regs.get .rsi) = readPoint (byteView endState.mem) (c.cpu.regs.get .rsi)
    apply read_point_frame c.resources.output.valid
    intro p hit
    exact byteView_cells (held p (.inr (.inr hit)))
  · intro reject p hp
    exact (held p (.inr (.inr hp))).trans (result.rollback reject p hp)
  · intro p hi outside
    exact (held p hi).trans (unchanged p outside)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope c.adx base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := CallerResult
  stepBound := fun c => instructionBound c.adx
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace bls_key_validate_point

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨es, _, _, run, _, bound, result, _⟩ :=
      paired_serial c.resources c.resources ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨out, scheduled, valid, allowed⟩ := realize c env run result
    exact ⟨out, es, scheduled, bound, valid,
      fun e hit a member => (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    have fast := same.1
    cases a with
    | mk adxA a outerA resA imageA =>
      cases b with
      | mk adxB b outerB resB imageB =>
        change adxA = adxB at fast
        subst adxB
        obtain ⟨es, _, _, runA, runB, _, valueA, valueB⟩ := paired_serial resA resB same.2
        obtain ⟨outA, scheduledA, _, _⟩ := realize _ envA runA valueA
        obtain ⟨outB, scheduledB, _, _⟩ := realize _ envB runB valueB
        exact ⟨outA, outB, es, (es.map profile).sum, ⟨scheduledA,rfl⟩,⟨scheduledB,rfl⟩⟩

#print axioms equal

end bls_key_validate_point
end Crypto.BlsKeyValidatePoint.X86_64

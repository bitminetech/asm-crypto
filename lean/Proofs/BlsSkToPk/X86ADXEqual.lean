import Proofs.BlsSkToPk.X86ADXSerial

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

namespace Crypto.BlsSkToPk.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG1Mul.Standard.X86_64 (clipped_scoped)
open Crypto.BlsG1Compress.X86_64.ADX (limbs_agree)
open Crypto.X86_64 (platformState)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

structure Caller (base : Val) where
  cpu : Cpu
  outer : Authority
  resources : Valid base outer cpu

def Caller.Environment {base : Val} (c : Caller base) :=
  Crypto.X86_64.Environment (scopeAt base c.cpu)

theorem Caller.code_held {base : Val} (c : Caller base) (i : Part) (j : Nat)
    (fits : j < byteLength ((family base (index base c.cpu)).bytes i)) :
    (scopeAt base c.cpu).protected ((family base (index base c.cpu)).address i + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i,caller_region_contains_offset _ (c.resources.validImages i) j fits⟩)

private theorem scheduled_authority {base : Val} {c : Caller base} (env : c.Environment)
    {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule (family base (index base c.cpu)) (authority base c.cpu c.outer) env tick s events t) :
    LinkedSchedule (family base (index base c.cpu)) c.outer env tick s events t := by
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
  let rights := authority base c.cpu c.outer
  LinkedSchedule (family base (index base c.cpu)) c.outer env 0 c.cpu events out ∧
    ∃ serial, LinkedReplay (family base (index base c.cpu)) rights c.cpu events serial ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

structure CallerResult {base : Val} (c : Caller base) (out : Cpu) : Prop where
  functional : Result c.cpu out
  platform : platformState out = platformState c.cpu
  readonly : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem realize {base : Val} (c : Caller base) (env : c.Environment) {endState : Cpu} {es : List Event}
    (path : LinkedReplay (family base (index base c.cpu)) (authority base c.cpu c.outer) c.cpu es endState)
    (result : Result c.cpu endState) :
    ∃ out, Scheduled c env es out ∧ CallerResult c out ∧
      ∀ e ∈ es, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have ownedRights : ScopedAuthority (scopeAt base c.cpu) (authority base c.cpu c.outer) :=
    clipped_scoped _ _ _ (fun _ hit => .inl (.inl hit))
  obtain ⟨m, walk, held⟩ := path.scheduled env ownedRights c.code_held 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at walk
  have unchanged p (outside : ¬(scopeAt base c.cpu).exclusive p) :=
    path.keeps_unwritable p (fun w => outside w.2)
  refine ⟨_, ⟨scheduled_authority (c := c) env walk, endState, path, unchanged⟩,
    ⟨⟨result.status,⟨?_,?_⟩,result.pc,result.stack,result.saved,result.live⟩,path.keeps_platform,?_⟩,
      path.borrowed_accesses ownedRights⟩
  · intro bytes ok
    change (Crypto.BlsFpMul.X86_64.readLimbs m (output c.cpu).base).bytes = _
    have eq := limbs_agree (output c.cpu).base c.resources.validOutput
      (fun p hit => held p (.inr (.inr hit)))
    rw [eq];exact result.post.value bytes ok
  · intro bad p hit
    exact (held p (.inr (.inr hit))).trans (result.post.failure bad p hit)
  · intro p hi outside
    exact (held p hi).trans (unchanged p outside)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := CallerResult
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost =>
    Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_sk_to_pk

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨_, _, events, run, _, bound, result, _⟩ := paired_serial c.resources c.resources ⟨rfl, rfl, rfl, rfl,rfl⟩
    obtain ⟨out, scheduled, checked, allowed⟩ := realize c env run result
    exact ⟨out, events, scheduled, bound, checked,
      fun e hit ac included => (List.mem_singleton.mp included).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨_, _, events, runA, runB, _, resA, resB⟩ := paired_serial a.resources b.resources same
    obtain ⟨outA, scheduledA, _, _⟩ := realize a envA runA resA
    obtain ⟨outB, scheduledB, _, _⟩ := realize b envB runB resB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

#print axioms equal

end bls_sk_to_pk
end Crypto.BlsSkToPk.X86_64.ADX

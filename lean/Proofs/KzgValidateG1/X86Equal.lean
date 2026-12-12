import Proofs.KzgValidateG1.X86Serial

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.BlsKeyValidatePoint.X86_64 (SamePublic)
open Crypto.BlsG1Uncompress.X86_64 (callerPoint callerEncoded)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.X86_64 (byteView)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG1Mul.Standard.X86_64 (clipped_scoped)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

structure Caller (base : Val) where
  adx : Bool
  cpu : Cpu
  outer : Authority
  resources : Resources adx base cpu outer

def Caller.Environment {base : Val} (c : Caller base) :=
  Crypto.X86_64.Environment (scopeAt c.adx base c.cpu)

def SameCaller {base : Val} (a b : Caller base) : Prop :=
  a.adx = b.adx ∧ SamePublic a.cpu b.cpu

theorem Caller.code_held {base : Val} (c : Caller base) (i : ImageKind c.adx) (j : Nat)
    (fits : j < byteLength ((family c.adx base).bytes i)) :
    (scopeAt c.adx base c.cpu).protected ((family c.adx base).address i + BitVec.ofNat 64 j) := by
  rcases i with front | child
  · cases front
    exact .inl (.inl (.inl (caller_region_contains_offset _ c.resources.imageValid j fits)))
  · have valid : (BlsKeyValidatePoint.X86_64.imageRegion c.adx (pointBase base) child).Valid := by
      rcases child with front | parser | group
      · cases front
        exact c.resources.pointValid
      · exact c.resources.parser.codeValid parser
      · exact c.resources.subgroup.valid group
    exact .inl (.inl (.inr ⟨child, caller_region_contains_offset _ valid j fits⟩))

private theorem scheduled_authority {base : Val} {c : Caller base} (env : c.Environment)
    {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule (family c.adx base) (authority c.adx base c.cpu c.outer) env tick s events t) :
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
  let rights := authority c.adx base c.cpu c.outer
  LinkedSchedule (family c.adx base) c.outer env 0 c.cpu events out ∧
    ∃ serial, LinkedReplay (family c.adx base) rights c.cpu events serial ∧
      ∀ p, ¬(workStack c.cpu).Contains p → (reference (callerEncoded c.cpu) = none ∨ ¬(output c.cpu).Contains p) →
        serial.mem.read p = c.cpu.mem.read p

structure CallerResult {base : Val} (c : Caller base) (out : Cpu) : Prop where
  abi : BlsG1Uncompress.X86_64.CallerABI c.cpu out
  platform : Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu
  status : out.regs.get .rax = KzgValidateG1.status (callerEncoded c.cpu)
  success : ∀ p, reference (callerEncoded c.cpu) = some p → callerPoint c.cpu out = p
  protectedFrame : ∀ p, (scopeAt c.adx base c.cpu).protected p → ¬(workStack c.cpu).Contains p →
    (reference (callerEncoded c.cpu) = none ∨ ¬(output c.cpu).Contains p) →
    out.mem.read p = c.cpu.mem.read p

private theorem output_same (s t u : Cpu) (valid : (output s).Valid)
    (same : ∀ p, (output s).Contains p → t.mem.read p = u.mem.read p) :
    callerPoint s t = callerPoint s u := by
  have words (n : Nat) (fits : n + 48 ≤ 144) :
      BlsFpNeg.ARM64.readWords (byteView t.mem) (s.regs.get .rsi + BitVec.ofNat 64 n) =
        BlsFpNeg.ARM64.readWords (byteView u.mem) (s.regs.get .rsi + BitVec.ofNat 64 n) :=
    words_of_same_cells (slice (output s) n 48)
      (slice_valid _ _ _ valid fits (by decide)) (show 48 ≤ 48 by decide)
      (fun p held => byteView_cells (same p (slice_inside _ _ _ valid fits (by decide) p held)))
  have first := words 0 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at first
  simp only [callerPoint, first, words 48 (by decide), words 96 (by decide)]

private theorem realize {base : Val} (c : Caller base) (env : c.Environment) {endState : Cpu} {es : List Event}
    (path : LinkedReplay (family c.adx base) (authority c.adx base c.cpu c.outer) c.cpu es endState)
    (result : Result c.cpu endState) :
    ∃ out, Scheduled c env es out ∧ CallerResult c out ∧
      ∀ e ∈ es, CallAccess (scopeAt c.adx base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have ownedRights : ScopedAuthority (scopeAt c.adx base c.cpu) (authority c.adx base c.cpu c.outer) :=
    clipped_scoped _ _ _ (fun _ hit => .inl (.inl hit))
  obtain ⟨m, walk, held⟩ := path.scheduled env ownedRights c.code_held 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at walk
  refine ⟨_, ⟨scheduled_authority (c := c) env walk, endState, path, result.frame⟩,
    ⟨⟨result.abi.stack, result.abi.returnPC, result.abi.saved, result.abi.live⟩,
      result.platform, result.status, ?_, ?_⟩, path.borrowed_accesses ownedRights⟩
  · intro p accepted
    have equal := output_same c.cpu {endState with mem := m} endState c.resources.outputValid
      (fun p owns => held p (.inr (.inr owns)))
    exact equal.trans (result.success p accepted)
  · intro p protectedByte off outcome
    exact (held p protectedByte).trans (result.frame p off outcome)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scopeAt c.adx base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := CallerResult
  stepBound := fun c => instructionBound c.adx
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_validate_g1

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
    | mk adxA a outerA resA =>
      cases b with
      | mk adxB b outerB resB =>
        change adxA = adxB at fast
        subst adxB
        obtain ⟨es, _, _, runA, runB, _, valueA, valueB⟩ := paired_serial resA resB same.2
        obtain ⟨outA, scheduledA, _, _⟩ := realize _ envA runA valueA
        obtain ⟨outB, scheduledB, _, _⟩ := realize _ envB runB valueB
        exact ⟨outA, outB, es, (es.map profile).sum, ⟨scheduledA,rfl⟩,⟨scheduledB,rfl⟩⟩

#print axioms equal

end kzg_validate_g1
end Crypto.KzgValidateG1.X86_64

import Proofs.BlsAggregateKeys.X86Serial

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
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
  addition : AdditionImage adx (addBase base) cpu

def Caller.session {base : Val} (c : Caller base) : Session c.adx base :=
  ⟨c.cpu,c.outer,c.resources⟩

def Caller.Environment {base : Val} (c : Caller base) :=
  Crypto.X86_64.Environment (scopeAt c.adx base c.cpu)

def SameCaller {base : Val} (a b : Caller base) : Prop :=
  a.adx = b.adx ∧ Public a.cpu b.cpu

theorem Caller.code_held {base : Val} (c : Caller base) (i : LinkedImage c.adx) (j : Nat)
    (fits : j < byteLength ((family c.adx base).bytes i)) :
    (scopeAt c.adx base c.cpu).protected ((family c.adx base).address i + BitVec.ofNat 64 j) := by
  rcases i with front | child | add
  · cases front
    exact .inl (.inl (.inl (.inl (caller_region_contains_offset _ c.resources.imageValid j fits))))
  · have valid : (BlsKeyValidatePoint.X86_64.imageRegion c.adx (validateBase base) child).Valid := by
      rcases child with front | parser | group
      · cases front
        exact c.resources.pointValid
      · exact c.resources.parser.codeValid parser
      · exact c.resources.subgroup.valid group
    exact .inl (.inl (.inr ⟨child, caller_region_contains_offset _ valid j fits⟩))

  · apply Or.inl
    apply Or.inl
    apply Or.inl
    apply Or.inr
    cases c with
    | mk adx cpu outer resources addition =>
      cases adx
      · have r : Base.AdditionImage (addBase base) cpu := addition
        exact (show ∃ i, (BlsG1AddAffine.X86_64.imageRegion (addBase base) i).Contains
          (add.address (addBase base) + BitVec.ofNat 64 j) from
          ⟨add,caller_region_contains_offset _ (r.codeExtent add) j fits⟩)
      · have r : Fast.AdditionImage (addBase base) cpu := addition
        exact (show ∃ i, (BlsG1AddAffine.X86_64.ADX.imageRegion (addBase base) i).Contains
          (add.address (addBase base) + BitVec.ofNat 64 j) from
          ⟨add,caller_region_contains_offset _ (r.codeExtent add) j fits⟩)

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
      ∀ p, ¬(scopeAt c.adx base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

structure CallerResult {base : Val} (c : Caller base) (out : Cpu) : Prop where
  abi : BlsG1Uncompress.X86_64.CallerABI c.cpu out
  platform : Crypto.X86_64.platformState out = Crypto.X86_64.platformState c.cpu
  status : out.regs.get .rax = BlsAggregateKeys.status (list c.cpu)
  value : ∀ p, reference (list c.cpu) = .ok p →
    BlsG1Double.pointValue (Crypto.X86_64.byteView out.mem) (output c.cpu).base = BlsG1Double.coordinates p
  failure : BlsAggregateKeys.status (list c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p
  readonly : ∀ p, (scopeAt c.adx base c.cpu).protected p → ¬(scopeAt c.adx base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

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
  have unchanged p (outside : ¬(scopeAt c.adx base c.cpu).exclusive p) :=
    path.keeps_unwritable p (fun w => outside w.2)
  refine ⟨_, ⟨scheduled_authority (c := c) env walk, endState, path, unchanged⟩,
    ⟨⟨result.abi.stack, result.abi.returnPC, result.abi.saved, result.abi.live⟩,
      result.platform, result.status, ?_, ?_, ?_⟩, path.borrowed_accesses ownedRights⟩
  · intro p ok
    exact (point_agrees _ _ _ c.resources.placed.dest
      (fun x hit => byteView_cells (held x (.inr (.inr hit))))).trans (result.post.value p ok)
  · intro bad x hit
    exact (held x (.inr (.inr hit))).trans (cell_read (result.post.failure bad x hit))
  · intro p hi outside
    exact (held p hi).trans (unchanged p outside)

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
  stepBound := fun c => instructionBound c.adx c.cpu
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace bls_aggregate_keys

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨es, _, _, run, _, bound, result, _⟩ :=
      paired_serial (s := c.session) (t := c.session) c.addition c.addition ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨out, scheduled, valid, allowed⟩ := realize c env run result
    exact ⟨out, es, scheduled, bound, valid,
      fun e hit a member => (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    have fast := same.1
    cases a with
    | mk adxA a outerA resA imgA =>
      cases b with
      | mk adxB b outerB resB imgB =>
        change adxA = adxB at fast
        subst adxB
        obtain ⟨es, _, _, runA, runB, _, valueA, valueB⟩ :=
          paired_serial (s := ⟨a,outerA,resA⟩) (t := ⟨b,outerB,resB⟩) imgA imgB same.2
        obtain ⟨outA, scheduledA, _, _⟩ := realize ⟨adxA,a,outerA,resA,imgA⟩ envA runA valueA
        obtain ⟨outB, scheduledB, _, _⟩ := realize ⟨adxA,b,outerB,resB,imgB⟩ envB runB valueB
        exact ⟨outA, outB, es, (es.map profile).sum, ⟨scheduledA,rfl⟩,⟨scheduledB,rfl⟩⟩

#print axioms equal

end bls_aggregate_keys
end Crypto.BlsAggregateKeys.X86_64

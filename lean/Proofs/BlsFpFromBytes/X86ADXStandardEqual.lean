import Proofs.BlsFpFromBytes.X86ADXStandardTrace

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardAccelerated
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (Environment Event ReportedAccess byteView byteView_read64 platformState savedReg)
open Crypto.Keccak256 (byteLength)
open EthLib.Base.ByteOrder (toLE)
open Crypto.BlsFpCanonical.X86_64 (stack)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

attribute [local irreducible] reference BlsFpFromBytes.status

def outputEffect {base : Val} (c : Invocation base) (out : Cpu) : Prop :=
  (∀ decoded, reference c.bytes = some decoded →
    (readLimbs out.mem (outputRegion c.cpu).base).bytes = decoded) ∧
  (reference c.bytes = none →
    ∀ p, (outputRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p)

def Result {base : Val} (c : Invocation base) (out : Cpu) : Prop :=
  out.regs.get .rax = BlsFpFromBytes.status c.bytes ∧
  outputEffect c out ∧
  out.rip = c.cpu.mem.readSize .q (stack c.cpu) ∧
  out.regs.get .rsp = stack c.cpu + 8#64 ∧
  out.ms = none ∧
  (∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) ∧
  platformState out = platformState c.cpu ∧
  (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p)

private theorem output_word {base : Val} (c : Invocation base) (ready : CallReady c) (i : Fin 6) (m : Mem)
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read m.read) :
    m.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
  have agreement : m.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    apply same
    apply Or.inr
    apply Or.inr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.outputValid _ (by change 8 * i.val + j < 48; have := i.isLt; omega)
  rw [agreement, ready.return_facts.memory, byteView_read64, ready.mul_result.memory, ready.destination]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

attribute [local irreducible] called finished multiplied rejection

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem accept_result {base : Val} (c : Invocation base) (valid : c.valid) (ready : CallReady c)
    {events : List Event} (m : Mem)
    (path : LinkedReplay base c.authority c.cpu events (finished c.cpu))
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read m.read) :
    Result c {finished c.cpu with mem := m} := by
  have a := output_word c ready 0 m same
  have b := output_word c ready 1 m same
  have d := output_word c ready 2 m same
  have e := output_word c ready 3 m same
  have f := output_word c ready 4 m same
  have g := output_word c ready 5 m same
  have data : readLimbs m (outputRegion c.cpu).base = answer c.cpu := by
    generalize answer c.cpu = result at a b d e f g ⊢
    cases result
    simp [readLimbs, nthWord] at a b d e f g ⊢
    exact ⟨a, b, d, e, f, g⟩
  have returned := ready.return_facts
  refine ⟨returned.status.trans (status_valid _ valid).symm, ?_,
    returned.pc, returned.stack, returned.live, returned.saved, path.keeps_platform, ?_⟩
  · have expected := reference_valid c.bytes valid
    constructor
    · intro decoded accepted
      exact (congrArg Words.bytes data).trans
        (ready.mul_value.trans (Option.some.inj (expected.symm.trans accepted)))
    · intro none
      cases congrArg Option.isSome (expected.symm.trans none)
  · exact fun p held readOnly => (same p held).trans (path.keeps_unwritable p (fun writes => readOnly (c.permissions.write p writes)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem reject_result {base : Val} (c : Invocation base) (invalid : ¬c.valid) {events : List Event} (m : Mem)
    (path : LinkedReplay base c.authority c.cpu events (rejection c.cpu))
    (same : KeepsBorrowed (scope base c.cpu) (rejection c.cpu).mem.read m.read) :
    Result c {rejection c.cpu with mem := m} := by
  have r := reject_effect c
  refine ⟨r.result.trans (status_invalid _ (Nat.not_lt.mp invalid)).symm, ?_,
    r.pc, r.stack, r.live, r.saved, path.keeps_platform, ?_⟩
  · constructor
    · intro decoded accepted
      cases congrArg Option.isSome ((reference_invalid c.bytes (Nat.not_lt.mp invalid)).symm.trans accepted)
    · intro _ p inside
      exact (same p (.inr (.inr inside))).trans (reject_no_output_write c p inside)
  · exact fun p held readOnly => (same p held).trans (path.keeps_unwritable p (fun writes => readOnly (c.permissions.write p writes)))

private theorem protect_image {base : Val} (c : Invocation base) (r : Image) (i : Nat)
    (within : i < byteLength r.bytes) :
    (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) := by
  cases r
  · exact .inl (.inl (caller_region_contains_offset _ c.codeValid i within))
  · exact .inl (.inr (.inl (caller_region_contains_offset _ c.calleeValid i within)))


def stepBound : Nat := (beforeTest ++ [test]).length + validSetup.length + 1 +
  Crypto.BlsFpMul.X86_64.ADX.stagedCode.length + (tail 0).length

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
theorem run_accept {base : Val} (c : Invocation base) (valid : c.valid) (env : c.Environment) :
    ∃ out a b d e, AcceptPath c a b d e ∧ LinkedSchedule base c.authority env 0 c.cpu
      (a ++ b ++ edgeEvents c.cpu ++ d ++ e) out ∧
      (a ++ b ++ edgeEvents c.cpu ++ d ++ e).length ≤ stepBound ∧ Result c out ∧
      ∀ f ∈ a ++ b ++ edgeEvents c.cpu ++ d ++ e, CallAccess (scope base c.cpu) (ReportedAccess f.1 f.2.1 f.2.2) := by
  have ready := call_ready c valid
  obtain ⟨early, setup, middle, late, path⟩ := accept_path c valid ready
  obtain ⟨m, actual, same⟩ := path.linked.scheduled env c.permissions (protect_image c) 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at actual
  have count : (early ++ setup ++ edgeEvents c.cpu ++ middle ++ late).length = stepBound := by
    simp only [List.length_append, edgeEvents, List.length_singleton, stepBound, path.entry.event_count,
      path.setup.event_count, path.child.event_count, path.tail.event_count]
  exact ⟨_, early, setup, middle, late, path, actual, count.le, accept_result c valid ready m path.linked same,
    path.linked.borrowed_accesses c.permissions⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
theorem run_reject {base : Val} (c : Invocation base) (invalid : ¬c.valid) (env : c.Environment) :
    ∃ out a b, RejectPath c a b ∧ LinkedSchedule base c.authority env 0 c.cpu (a ++ b) out ∧
      (a ++ b).length ≤ stepBound ∧ Result c out ∧
      ∀ f ∈ a ++ b, CallAccess (scope base c.cpu) (ReportedAccess f.1 f.2.1 f.2.2) := by
  obtain ⟨early, late, path⟩ := reject_path c invalid
  obtain ⟨m, actual, same⟩ := path.linked.scheduled env c.permissions (protect_image c) 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at actual
  have count : (early ++ late).length ≤ stepBound := by
    simp only [List.length_append, path.entry.event_count, path.tail.event_count]
    decide +kernel
  exact ⟨_, early, late, path, actual, count, reject_result c invalid m path.linked same,
    path.linked.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env events out => LinkedSchedule base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace bls_fp_from_bytes_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    by_cases valid : c.valid
    · obtain ⟨out, a, b, d, e, _, ran, bound, result, allowed⟩ := run_accept c valid env
      exact ⟨out, _, ran, bound, result, fun f hit access member =>
        (List.mem_singleton.mp member).symm ▸ allowed f hit⟩
    · obtain ⟨out, a, b, _, ran, bound, result, allowed⟩ := run_reject c valid env
      exact ⟨out, _, ran, bound, result, fun f hit access member =>
        (List.mem_singleton.mp member).symm ▸ allowed f hit⟩
  · intro base a b envA envB same profile
    by_cases hA : a.valid
    · have hB := (public_valid same).mp hA
      obtain ⟨outA, a₀, a₁, a₂, a₃, left, runA, _, _, _⟩ := run_accept a hA envA
      obtain ⟨outB, b₀, b₁, b₂, b₃, right, runB, _, _, _⟩ := run_accept b hB envB
      rw [← public_accept same hA hB left right] at runB
      exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
    · have hB : ¬b.valid := fun right => hA ((public_valid same).mpr right)
      obtain ⟨outA, a₀, a₁, left, runA, _, _, _⟩ := run_reject a hA envA
      obtain ⟨outB, b₀, b₁, right, runB, _, _, _⟩ := run_reject b hB envB
      rw [← public_reject same hA hB left right] at runB
      exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_from_bytes_standard
end Crypto.BlsFpFromBytes.StandardADXX86_64

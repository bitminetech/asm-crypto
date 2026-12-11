import Proofs.KzgFrFromBytes.X86Trace

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (Environment Event ReportedAccess byteView byteView_read64 platformState savedReg)
open Crypto.Keccak256 (byteLength)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrFromDigest.X86_64 (stack)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = FrFromBytes.status (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi))
  value : match parse (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) with
    | some bytes => toLE 32 (readLimbs out.mem (outputRegion c.cpu).base).value = bytes
    | none => ∀ p, (outputRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  pc : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : out.regs.get .rsp = stack c.cpu + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem output_word {base : Val} (c : Invocation base) (ready : CallReady c) (i : Fin 4) (m : Mem)
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read m.read) :
    m.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Kzg.FrMul.X86_64.outputWord (answer c.cpu) i.val := by
  have agreement : m.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    apply same
    apply Or.inr
    apply Or.inr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.outputValid _ (by change 8 * i.val + j < 32; have := i.isLt; omega)
  rw [agreement, ready.return_facts.memory, byteView_read64, ready.mul_result.memory, ready.destination]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

attribute [local irreducible] called finished multiplied rejection

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem accept_result {base : Val} (c : Invocation base) (valid : c.valid) (ready : CallReady c)
    {events : List Event} (m : Mem)
    (path : LinkedReplay base c.serialAuthority c.cpu events (finished c.cpu))
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read m.read) :
    Result c {finished c.cpu with mem := m} := by
  have low := output_word c ready 0 m same
  have midLow := output_word c ready 1 m same
  have midHigh := output_word c ready 2 m same
  have high := output_word c ready 3 m same
  have data : readLimbs m (outputRegion c.cpu).base = answer c.cpu := by
    simp only [Crypto.Kzg.FrMul.X86_64.outputWord, Fin.val_zero, Fin.val_one, Nat.mul_zero,
      BitVec.add_zero] at low midLow midHigh high
    change m.readSize .q ((outputRegion c.cpu).base + 16#64) = (answer c.cpu).midHigh at midHigh
    change m.readSize .q ((outputRegion c.cpu).base + 24#64) = (answer c.cpu).high at high
    change m.readSize .q ((outputRegion c.cpu).base + 8#64) = (answer c.cpu).midLow at midLow
    simp only [readLimbs, ← byteView_read64, low, midLow, midHigh, high]
  have returned := ready.return_facts
  refine ⟨returned.status.trans (status_valid _ valid).symm, ?_,
    returned.pc, returned.stack, returned.live, returned.saved, path.keeps_platform, ?_⟩
  · rw [parse_valid _ valid]
    exact (congrArg (fun w : Words => toLE 32 w.value) data).trans ready.mul_value
  · exact fun p held readOnly => (same p held).trans (path.keeps_unwritable p (fun writes => readOnly (c.permissions.write p writes)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem reject_result {base : Val} (c : Invocation base) (invalid : ¬c.valid) {events : List Event} (m : Mem)
    (path : LinkedReplay base c.serialAuthority c.cpu events (rejection c.cpu))
    (same : KeepsBorrowed (scope base c.cpu) (rejection c.cpu).mem.read m.read) :
    Result c {rejection c.cpu with mem := m} := by
  have r := reject_effect c
  refine ⟨r.result.trans (status_invalid _ (Nat.not_lt.mp invalid)).symm, ?_,
    r.pc, r.stack, r.live, r.saved, path.keeps_platform, ?_⟩
  · rw [parse_invalid _ (Nat.not_lt.mp invalid)]
    exact fun p inside => (same p (.inr (.inr inside))).trans (reject_no_output_write c p inside)
  · exact fun p held readOnly => (same p held).trans (path.keeps_unwritable p (fun writes => readOnly (c.permissions.write p writes)))

private theorem schedule_widen {base : Val} {c : Invocation base} {env : c.Environment}
    {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule base c.serialAuthority env tick s events t) :
    LinkedSchedule base c.authority env tick s events t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetch form observed grants _ ih =>
    refine .step live fetch form observed ⟨?_, ?_⟩ ih
    · intro p h
      exact ⟨(grants.1 p h).1, (grants.1 p h).2.1⟩
    · intro a member p h
      have g := grants.2 a member p h
      refine ⟨g.1, ?_⟩
      cases writes : a.write
      · exact (show c.serialAuthority.readable p by simpa [writes] using g.2).1
      · exact (show c.serialAuthority.writable p by simpa [writes] using g.2).1

private theorem protect_image {base : Val} (c : Invocation base) (r : Image) (i : Nat)
    (within : i < byteLength r.bytes) :
    (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) := by
  cases r
  · exact .inl (.inl (caller_region_contains_offset _ c.codeValid i within))
  · exact .inl (.inr (.inl (caller_region_contains_offset _ c.calleeValid i within)))


def stepBound : Nat := (beforeTest ++ [test]).length + validSetup.length + 1 +
  Crypto.Kzg.FrMul.X86_64.program.length + (tail 0).length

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
  exact ⟨_, early, setup, middle, late, path, schedule_widen actual, count.le, accept_result c valid ready m path.linked same,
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
  exact ⟨_, early, late, path, schedule_widen actual, count, reject_result c invalid m path.linked same,
    path.linked.borrowed_accesses c.permissions⟩

def PinnedNativeResult {base : Val} (c : Invocation base) (out : Cpu) : Prop :=
  Result c out ∧ PinnedResult (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi))
    (out.regs.get .rax) (toLE 32 (readLimbs out.mem (outputRegion c.cpu).base).value)
    (∀ p, (outputRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p)

theorem result_refines_pinned {base : Val} {c : Invocation base} {out : Cpu}
    (result : Result c out) : PinnedNativeResult c out :=
  ⟨result, pinned_result _ _ _ _ result.status result.value⟩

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
  result := PinnedNativeResult
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env events out => LinkedSchedule base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace kzg_fr_from_bytes

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    by_cases valid : c.valid
    · obtain ⟨out, a, b, d, e, _, ran, bound, result, allowed⟩ := run_accept c valid env
      exact ⟨out, _, ran, bound, result_refines_pinned result, fun f hit access member =>
        (List.mem_singleton.mp member).symm ▸ allowed f hit⟩
    · obtain ⟨out, a, b, _, ran, bound, result, allowed⟩ := run_reject c valid env
      exact ⟨out, _, ran, bound, result_refines_pinned result, fun f hit access member =>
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

end kzg_fr_from_bytes
end Crypto.Kzg.FrFromBytes.X86_64

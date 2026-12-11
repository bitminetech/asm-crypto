import Proofs.KzgFrFromDigest.X86Path

namespace Crypto.Kzg.FrFromDigest.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (Environment Event ReportedAccess byteView byteView_read64 platformState savedReg)
open Crypto.Keccak256 (byteLength)
open EthLib.Base.ByteOrder (toLE)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0
  pinned : PinnedResult (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) (out.regs.get .rax) (toLE 32 (readLimbs out.mem (outputRegion c.cpu).base).value)
  value : toLE 32 (readLimbs out.mem (outputRegion c.cpu).base).value = referenceBytes (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi))
  pc : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : out.regs.get .rsp = stack c.cpu + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem output_word {base : Val} (c : Invocation base) (i : Fin 4) (m : Mem)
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
  rw [agreement, c.return_facts.memory, byteView_read64, c.mul_result.memory, c.ready.destination]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

attribute [local irreducible] finished multiplied

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem result_of_schedule {base : Val} (c : Invocation base) {events : List Event} (m : Mem)
    (path : LinkedReplay base c.serialAuthority c.cpu events (finished c.cpu))
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read m.read) :
    Result c {finished c.cpu with mem := m} := by
  have low := output_word c 0 m same
  have midLow := output_word c 1 m same
  have midHigh := output_word c 2 m same
  have high := output_word c 3 m same
  have data : readLimbs m (outputRegion c.cpu).base = answer c.cpu := by
    simp only [Crypto.Kzg.FrMul.X86_64.outputWord, Fin.val_zero, Fin.val_one, Nat.mul_zero,
      BitVec.add_zero] at low midLow midHigh high
    change m.readSize .q ((outputRegion c.cpu).base + 16#64) = (answer c.cpu).midHigh at midHigh
    change m.readSize .q ((outputRegion c.cpu).base + 24#64) = (answer c.cpu).high at high
    change m.readSize .q ((outputRegion c.cpu).base + 8#64) = (answer c.cpu).midLow at midLow
    simp only [readLimbs, ← byteView_read64, low, midLow, midHigh, high]
  have returned := c.return_facts
  have output := (congrArg (fun w : Words => toLE 32 w.value) data).trans c.mul_value
  refine ⟨returned.status, ?_, output,
    returned.pc, returned.stack, returned.live, returned.saved, path.keeps_platform, ?_⟩
  · change PinnedResult (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) ((finished c.cpu).regs.get .rax) _
    rw [returned.status, output]
    exact pinned_result _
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

def stepBound : Nat := beforeCall.length + 1 + Crypto.Kzg.FrMul.X86_64.program.length + afterCall.length

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem run_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path c a b d ∧ LinkedSchedule base c.authority env 0 c.cpu
      (a ++ edgeEvents c.cpu ++ b ++ d) out ∧
      (a ++ edgeEvents c.cpu ++ b ++ d).length ≤ stepBound ∧ Result c out ∧
      ∀ e ∈ a ++ edgeEvents c.cpu ++ b ++ d, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨early, middle, late, path⟩ := c.path
  obtain ⟨m, actual, same⟩ := path.linked.scheduled env c.permissions (protect_image c) 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at actual
  have count : (early ++ edgeEvents c.cpu ++ middle ++ late).length = stepBound := by
    simp [edgeEvents, stepBound, path.entry.event_count, path.child.event_count, path.tail.event_count,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  exact ⟨_, early, middle, late, path, schedule_widen actual, count.le, result_of_schedule c m path.linked same,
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

namespace kzg_fr_from_digest

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, ran, bound, result, allowed⟩ := run_call c env
    exact ⟨out, _, ran, bound, result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, b₀, b₁, b₂, right, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_fr_from_digest
end Crypto.Kzg.FrFromDigest.X86_64

import Proofs.BlsFpCanonical.X86StandardPath
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.X86_64 (Environment Event ReportedAccess byteView byteView_read byteView_read64 savedReg platformState)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.Kzg.FrCanonical.X86_64 (outside_offset)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

abbrev encode (w : Words) := w.bytes

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  bytes : encode (readLimbs out.mem (outputRegion c.cpu).base) =
    referenceBytes (encode (readLimbs c.cpu.mem (inputRegion c.cpu).base))
  statusCode : out.regs.get .rax = 0#64
  pc : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : out.regs.get .rsp = stack c.cpu + 8#64
  live : out.ms = none
  saved : ∀ r : Fin 6, out.regs.get (savedReg r) = c.cpu.regs.get (savedReg r)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem output_word {base : Val} (c : Invocation base) {memory : Mem}
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read memory.read) (i : Fin 6) :
    memory.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = nthWord (answer c.cpu) i.val := by
  have reads : memory.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j within
    apply same
    apply Or.inr
    apply Or.inr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.outputValid _ (by change 8 * i.val + j < 48; have := i.isLt; omega)
  have write := c.mul_result.memory
  have atResult : (called c.cpu).regs.get .rdx = (outputRegion c.cpu).base := c.ready.destination
  rw [atResult] at write
  rw [reads, c.return_facts.memory, byteView_read64, write]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

private theorem output_words {base : Val} (c : Invocation base) {memory : Mem}
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read memory.read) :
    readLimbs memory (outputRegion c.cpu).base = answer c.cpu := by
  have a := output_word c same 0
  have b := output_word c same 1
  have d := output_word c same 2
  have e := output_word c same 3
  have f := output_word c same 4
  have g := output_word c same 5
  generalize answer c.cpu = result at a b d e f g ⊢
  cases result
  simp [readLimbs, nthWord, byteView_read64] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

theorem outside_writes {base : Val} (c : Invocation base) (p : Val)
    (out : ¬(outputRegion c.cpu).Contains p) (stack : ¬(ownedStack c.cpu).Contains p) :
    (finished c.cpu).mem.read p = c.cpu.mem.read p := by
  have valid : (ownedStack c.cpu).Valid := by
    have room := c.stackValid
    change (wideStack c.cpu).base.toNat + 176 ≤ 2 ^ 64 at room
    change (wideStack c.cpu).base.toNat + 168 ≤ 2 ^ 64
    omega
  have past : 168 ≤ (p - (wideStack c.cpu).base).toNat := caller_outside_delta _ valid p stack
  have outer : (wrapperWrites c.cpu).base = (wideStack c.cpu).base + 56#64 := by
    simp only [wrapperWrites, nestedEntry, wideStack, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have saved : 112 ≤ (p - (wrapperWrites c.cpu).base).toNat := by
    rw [outer]
    exact outside_offset _ _ 168 56 112 (by decide) past
  have native := c.ready.full_preserves p (by change 56 ≤ (p - (wideStack c.cpu).base).toNat; omega) saved
  have memory : (byteView (multiplied c.cpu).mem).cells p =
      (byteView (Crypto.BlsFpMul.X86_64.StandardCall.afterSave (called c.cpu)).mem).cells p := by
    rw [c.mul_result.memory, c.ready.destination]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid _ out)
  rw [c.return_facts.memory]
  have unchanged : (multiplied c.cpu).mem.read p =
      (Crypto.BlsFpMul.X86_64.StandardCall.afterSave (called c.cpu)).mem.read p := by
    simpa only [byteView_read] using read8_of_cell p memory
  exact unchanged.trans native

attribute [local irreducible] finished multiplied

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem transport {base : Val} (c : Invocation base) {m : Mem}
    (same : KeepsBorrowed (scope base c.cpu) (finished c.cpu).mem.read m.read)
    (kept : platformState (finished c.cpu) = platformState c.cpu) :
    Result c {(finished c.cpu) with mem := m} := by
  have frame := c.return_facts
  refine ⟨?_, frame.status, frame.pc, frame.stack, frame.live, frame.saved, kept, ?_⟩
  · change encode (readLimbs m (outputRegion c.cpu).base) = _
    rw [output_words c same]
    exact c.mul_value
  · intro p held other
    exact (same p held).trans (outside_writes c p (fun h => other (.inr h)) (fun h => other (.inl h)))

def SamePublic {base : Val} (a b : Invocation base) : Prop :=
  stack a.cpu = stack b.cpu ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧
    a.cpu.mem.readSize .q (stack a.cpu) = b.cpu.mem.readSize .q (stack b.cpu)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem public_trace {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {a₀ a₁ a₂ b₀ b₁ b₂ : List Event} (left : Path a a₀ a₁ a₂) (right : Path b b₀ b₁ b₂) :
    a₀ ++ [callEvent a.cpu] ++ a₁ ++ a₂ = b₀ ++ [callEvent b.cpu] ++ b₁ ++ b₂ := by
  have atA := entry_ready a.cpu a.live
  have atB := entry_ready b.cpu b.live
  have localStack : locals a.cpu = locals b.cpu := congrArg (· - 104#64) same.1
  have callStack : nestedEntry a.cpu = nestedEntry b.cpu := congrArg (· - 112#64) same.1
  have first : a₀ = b₀ := by
    rw [wrapper_observes left.wrapper, wrapper_observes right.wrapper, prefix_events _ a.live, prefix_events _ b.live,
      a.pc, b.pc, same.1]
  have branch : callEvent a.cpu = callEvent b.cpu := by
    unfold callEvent
    rw [atA.pc, atB.pc, atA.stack, atB.stack, a.pc, b.pc, localStack]
  have pointers : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers (called a.cpu) (called b.cpu) :=
    ⟨a.ready.stack.trans (callStack.trans b.ready.stack.symm),
      a.ready.destination.trans (same.2.2.1.trans b.ready.destination.symm),
      a.ready.left.trans (same.2.1.trans b.ready.left.symm),
      a.ready.right.trans (localStack.trans b.ready.right.symm)⟩
  have body := left.inner.observes.trans ((Crypto.BlsFpMul.X86_64.StandardCall.public_trace a.mul_inputs b.mul_inputs pointers).trans
    right.inner.observes.symm)
  have last : a₂ = b₂ := by
    rw [wrapper_observes left.tail, wrapper_observes right.tail, tail_events _ a.mul_result.live, tail_events _ b.mul_result.live,
      a.return_site, b.return_site]
    change suffixEvents (continueAt base) ((multiplied a.cpu).regs.get .rsp) =
      suffixEvents (continueAt base) ((multiplied b.cpu).regs.get .rsp)
    rw [a.return_stack, b.return_stack, localStack]
  rw [first, branch, body, last]

def stepBound : Nat := beforeCall.length + 1 + Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length + afterCall.length

theorem run_call {base : Val} (borrow : BorrowedInvocation base) (env : borrow.serial.Environment) :
    let c := borrow.serial
    ∃ out a b d, Path c a b d ∧
      let events := a ++ [callEvent c.cpu] ++ b ++ d
      LinkedSchedule base c.authority env 0 c.cpu events out ∧ events.length ≤ stepBound ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let c := borrow.serial
  obtain ⟨a,b,d,path⟩ := native_path c
  obtain ⟨m, run, memory⟩ := path.linked.scheduled env borrow.permissions c.code_held 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at run
  have bound : (a ++ [callEvent c.cpu] ++ b ++ d).length ≤ stepBound := by
    simp only [List.length_append, List.length_singleton, path.wrapper.event_count, path.inner.event_count,
      path.tail.event_count, stepBound, Nat.le_refl]
  exact ⟨_, a, b, d, path, run, bound, transport c memory path.linked.keeps_platform,
    path.linked.borrowed_accesses borrow.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := BorrowedInvocation
  Environment := fun c => c.serial.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.serial.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result c.serial
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule base c.serial.authority env 0 c.serial.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule base c.serial.authority env 0 c.serial.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := fun a b => SamePublic a.serial b.serial

namespace bls_fp_canonical_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, run, bound, ends, allowed⟩ := run_call c env
    exact ⟨out, _, run, bound, ends, fun e seen access member => (List.mem_singleton.mp member).symm ▸ allowed e seen⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, b₀, b₁, b₂, right, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_canonical_standard
end Crypto.BlsFpCanonical.X86_64.StandardCall

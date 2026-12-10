import Proofs.BlsFpCanonical.RISCVStandardEqual
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFpCanonical.RISCV64.StandardCall
open Crypto.Baseline
open Crypto.BlsFpCanonical.Standard
open Crypto.RISCV64 (Addr Access CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution decodeChunk)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_scope restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open LeanRV64D
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  have inputEq : inputRegion (view sc c.cpu) = inputRegion c.cpu := by simp [inputRegion, view_register]
  have outputEq : outputRegion (view sc c.cpu) = outputRegion c.cpu := by simp [outputRegion, view_register]
  have stackEq : stackRegion (view sc c.cpu) = stackRegion c.cpu := by simp [stackRegion, view_register]
  refine { cpu := view sc c.cpu, pc := by simpa [view_pc] using c.pc,
           image := ?_, imageValid := c.imageValid, executable := ?_, codeAlign := c.codeAlign,
           multiplyAlign := c.multiplyAlign, stackAlign := ?_, returnAlign := ?_, inputAlign := ?_, outputAlign := ?_,
           constantAlign := c.constantAlign, stackRoom := ?_, stackValid := ?_, inputValid := ?_, outputValid := ?_,
           constantValid := c.constantValid, stackInput := ?_, stackOutput := ?_, scopeSeparated := ?_,
           readInput := ?_, readConstants := ?_, readStack := ?_, writeStack := ?_, writeOutput := ?_, disjoint := ?_,
           inputCanonical := ?_, constants := ?_, inverse := ?_ }
  · intro t i hi
    have old := c.image t i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (t.address base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact old
  · intro t
    rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      exact c.image_held t i hi)]
    exact c.executable t
  · simpa [view_register] using c.stackAlign
  · simpa [view_register] using c.returnAlign
  · simpa [inputEq] using c.inputAlign
  · simpa [outputEq] using c.outputAlign
  · simpa [view_register] using c.stackRoom
  · simpa [stackEq] using c.stackValid
  · simpa [inputEq] using c.inputValid
  · simpa [outputEq] using c.outputValid
  · simpa [stackEq, inputEq] using c.stackInput
  · simpa [stackEq, outputEq] using c.stackOutput
  · simpa [scope, inputEq, outputEq, stackEq] using c.scopeSeparated
  · intro p hp
    rw [inputEq] at hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have z : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inl (Or.inr (Or.inr ⟨hp, fun out => c.disjoint p ⟨out, hp⟩⟩))))]
    exact c.readInput p hp
  · intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have z : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inl (Or.inr (Or.inl hp))))]
    exact c.readConstants p hp
  · intro p hp
    rw [stackEq] at hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have z : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inr (Or.inr hp)))]
    exact c.readStack p hp
  · intro p hp
    rw [stackEq] at hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have z : i = 0 := by omega
      subst i
      simpa using (show sc.exclusive p from Or.inr hp))]
    exact c.writeStack p hp
  · intro p hp
    rw [outputEq] at hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have z : i = 0 := by omega
      subst i
      simpa using (show sc.exclusive p from Or.inl hp))]
    exact c.writeOutput p hp
  · simpa [outputEq, inputEq] using c.disjoint
  · simpa [inputEq, readLimbs, view, restricted_read64] using c.inputCanonical
  · simpa [readLimbs, view, restricted_read64] using c.constants
  · simpa [view, restricted_read64] using c.inverse

theorem Invocation.clipped_permissions {base : Addr} (c : Invocation base) :
    ScopedPermissions (scope base c.clipped.cpu) c.clipped.cpu.mem := by
  simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion, view_register, view_mem] using
    (restricted_scope (scope base c.cpu) c.cpu.mem)

theorem Path.scheduled_owned {base : Addr} {c : Invocation base} {early body suffix : List (List Access)}
    (path : Path c early body suffix) (env : c.Environment)
    (permitted : ∀ e ∈ early ++ body ++ suffix, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access)) :
    ∃ out, SailExecution c env (early ++ body ++ suffix) out ∧
      BorrowAgreement (scope base c.cpu).protected (finished c.cpu) out.1 := by
  have a (e) (h : e ∈ early) := permitted e (List.mem_append_left _ (List.mem_append_left _ h))
  have b (e) (h : e ∈ body) := permitted e (List.mem_append_left _ (List.mem_append_right _ h))
  have d (e) (h : e ∈ suffix) := permitted e (List.mem_append_right _ h)
  have owned (i : Image) (j : Nat) (within : j < byteLength i.bytes) :=
    c.image_held i j (by omega)
  obtain ⟨s₁, first, e₁⟩ := path.wrapper.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he item here => within_scope (a e he item here)) (owned .canonical)
  obtain ⟨s₂, second, e₂⟩ := path.inner.scheduled env.schedule early.length e₁
    (fun e he item here => within_scope (b e he item here)) (owned .multiply)
  obtain ⟨s₃, third, e₃⟩ := path.tail.scheduled env.schedule (early.length + body.length) e₂
    (fun e he item here => within_scope (d e he item here)) (owned .canonical)
  let wrapper : ScheduledCode env.schedule riscvInstructions base c.cpu :=
    ⟨c.image .canonical, env.placement .canonical, owned .canonical, env.executable .canonical⟩
  let callee : ScheduledCode env.schedule Crypto.BlsFpMul.Standard.riscvInstructions (multiplyBase base) c.cpu :=
    ⟨c.image .multiply, env.placement .multiply, owned .multiply, env.executable .multiply⟩
  have atChild := (code_frame first).keep callee
  have atTail := (code_frame second).keep ((code_frame first).keep wrapper)
  have pre := first.placement wrapper.image wrapper.place wrapper.held wrapper.executable
    (fun e he access present kind => data_window_of_scope (a e he access present) env.ram kind)
  have body := second.placement atChild.image atChild.place atChild.held atChild.executable
    (fun e he access present kind => data_window_of_scope (b e he access present) env.ram kind)
  have post := third.placement atTail.image atTail.place atTail.held atTail.executable
    (fun e he access present kind => data_window_of_scope (d e he access present) env.ram kind)
  obtain ⟨m₁, nativeA, agreesA, systemA⟩ :=
    first.to_sail pre wrapper_valid wrapper_certificate env.board env.initial
  obtain ⟨m₂, nativeB, agreesB, systemB⟩ :=
    second.to_sail body Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate
      (env.board.of_system systemA) agreesA
  have previous := systemA.trans systemB
  obtain ⟨m₃, nativeC, agreesC, systemC⟩ :=
    third.to_sail post wrapper_valid wrapper_certificate (env.board.of_system previous) agreesB
  have front := nativeA.append (by simpa only [Nat.zero_add] using nativeB)
  have full := front.append (by simpa only [List.length_append, Nat.zero_add] using nativeC)
  exact ⟨(s₃,m₃), ⟨full, agreesC, previous.trans systemC⟩, e₃⟩

namespace Ambient

theorem path_exists {base : Addr} (c : Invocation base) : ∃ a b d, Path c a b d := by
  obtain ⟨w, returned⟩ := c.native_mul
  exact native_path c w returned

theorem run_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path c a b d ∧
      let seen := a ++ b ++ d
      SailExecution c env seen out ∧ seen.length ≤ stepBound ∧ Result c out.1 ∧
      ∀ e ∈ seen, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  obtain ⟨w, returned⟩ := c.native_mul
  obtain ⟨a, b, d, path⟩ := native_path c w returned
  obtain ⟨aa, bb, dd, small⟩ := path_exists c.clipped
  have same : SamePublic c.clipped c := by
    simp [SamePublic, Invocation.clipped, inputRegion, outputRegion, view_register]
  have trace := same_trace same small path
  have held := small.allowed c.clipped_permissions
  rw [trace] at held
  have owned : ∀ e ∈ a ++ b ++ d, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
    simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion, view_register] using held
  obtain ⟨out, native, agrees⟩ := path.scheduled_owned env owned
  have bound : (a ++ b ++ d).length ≤ stepBound := by
    simp only [List.length_append, path.wrapper.event_count, path.inner.event_count, path.tail.event_count, stepBound, Nat.le_refl]
  exact ⟨out, a, b, d, path, native, bound, result_of_schedule c path returned agrees, owned⟩

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Invocation
  Environment := fun c => c.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun _ => stepBound
  scheduled := fun c env seen out => SailExecution c env seen out
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp_canonical_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, native, bound, result, allowed⟩ := run_call c env
    refine ⟨out, a ++ b ++ d, native, bound, result, ?_⟩
    intro e seen access member
    obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
    exact allowed e seen actual real
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, left, nativeA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, b₀, b₁, b₂, right, nativeB, _, _, _⟩ := run_call b envB
    rw [← same_trace same left right] at nativeB
    exact ⟨outA, outB, _, _, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal
end bls_fp_canonical_standard
end Ambient
end Crypto.BlsFpCanonical.RISCV64.StandardCall

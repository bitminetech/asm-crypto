import Proofs.BlsFpToBytes.RISCVStandardTrace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (savedReg)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_scope restricted_read8
  restricted_read64 restricted_read restricted_write restricted_exec)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  have inputEq : inputRegion (view sc c.cpu) = inputRegion c.cpu := by simp [inputRegion, view_register]
  have outputEq : outputRegion (view sc c.cpu) = outputRegion c.cpu := by simp [outputRegion, view_register]
  have stackEq : stackRegion (view sc c.cpu) = stackRegion c.cpu := by simp [stackRegion, view_register]
  have keep_read (p : Addr) (held : sc.protected p) (granted : c.cpu.mem.canRead p 1 = true) :
      (view sc c.cpu).mem.canRead p 1 = true := by
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have z : i = 0 := by omega
      subst i
      simpa using held)]
    exact granted
  have keep_write (p : Addr) (held : sc.exclusive p) (granted : c.cpu.mem.canWrite p 1 = true) :
      (view sc c.cpu).mem.canWrite p 1 = true := by
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have z : i = 0 := by omega
      subst i
      simpa using held)]
    exact granted
  refine { c with
           cpu := view sc c.cpu, pc := by simpa [view_pc] using c.pc,
           images := ?_, executable := ?_, stackAlign := ?_, returnAlign := ?_, inputAlign := ?_,
           stackRoom := ?_, stackValid := ?_, inputValid := ?_, outputValid := ?_,
           stackInput := ?_, outputInput := ?_, stackOutput := ?_, scopeSeparated := ?_,
           readInput := ?_, readConstants := ?_,
           readStack := ?_, writeStack := ?_, writeOutput := ?_,
           inputCanonical := ?_, constants := ?_, inverse := ?_ }
  · intro t i hi
    have old := c.images t i hi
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
  · simpa [view_register] using c.stackRoom
  · simpa [stackEq] using c.stackValid
  · simpa [inputEq] using c.inputValid
  · simpa [outputEq] using c.outputValid
  · simpa [stackEq, inputEq] using c.stackInput
  · simpa [stackEq, outputEq] using c.stackOutput
  · simpa [outputEq, inputEq] using c.outputInput
  · simpa [scope, inputEq, outputEq, stackEq] using c.scopeSeparated
  · intro p hp
    rw [inputEq] at hp
    exact keep_read p (.inl (.inr (.inr ⟨hp, fun out => c.outputInput p ⟨out, hp⟩⟩))) (c.readInput p hp)
  · intro p hp
    exact keep_read p (.inl (.inr (.inl hp))) (c.readConstants p hp)
  · intro p hp
    rw [stackEq] at hp
    exact keep_read p (.inr (.inr hp)) (c.readStack p hp)
  · intro p hp
    rw [stackEq] at hp
    exact keep_write p (.inr hp) (c.writeStack p hp)
  · intro p hp
    rw [outputEq] at hp
    exact keep_write p (.inl hp) (c.writeOutput p hp)
  · simpa [inputEq, readLimbs, view, restricted_read64] using c.inputCanonical
  · simpa [readLimbs, view, restricted_read64] using c.constants
  · simpa [view, restricted_read64] using c.inverse

private theorem Invocation.clipped_permissions {base : Addr} (c : Invocation base) :
    ScopedPermissions (scope base c.clipped.cpu) c.clipped.cpu.mem := by
  simpa [Invocation.clipped, scope, inputRegion, outputRegion, stackRegion, view_register, view_mem] using
    (restricted_scope (scope base c.cpu) c.cpu.mem)


private theorem clipped_public {base : Addr} (c : Invocation base) : SamePublic c.clipped c := by
  simp [SamePublic, Invocation.clipped, inputRegion, outputRegion, view_register]

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  bytes : (readLimbs out.mem (outputRegion c.cpu).base).bytes.toList =
    reference (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes
  statusCode : out.reg 10#5 = 0
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem output_kept {base : Addr} (c : Invocation base) {s : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected (finished c) s) :
    readLimbs s.mem (outputRegion c.cpu).base =
      readLimbs (finished c).mem (outputRegion c.cpu).base := by
  have word (off : Nat) (fits : off + 8 ≤ 48) :
      s.mem.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) =
        (finished c).mem.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    symm
    apply same.memory
    apply Or.inr
    apply Or.inl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.outputValid _ (by change off + i.val < 48; have := i.isLt; omega)
  have zero := word 0 (by decide)
  simp only [BitVec.add_zero] at zero
  unfold readLimbs
  rw [zero, word 8 (by decide), word 16 (by decide), word 24 (by decide),
    word 32 (by decide), word 40 (by decide)]

private theorem transport {base : Addr} {c : Invocation base} {a b d e f : List (List Access)}
    (path : Path c a b d e f) {out : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected (finished c) out) : Result c out := by
  obtain ⟨_, product⟩ := path.product
  have ret := c.return_facts product path.result
  have kept (r : Reg) : out.reg r = (finished c).reg r := by simp only [CPU.reg, same.registers]
  refine ⟨?_, (kept _).trans path.statusCode, same.pc.symm.trans ret.pc, (kept _).trans ret.sp,
    fun i => (kept _).trans (ret.saved i), fun r h => (kept _).trans (path.fixed r h), ?_⟩
  · rw [output_kept c same]
    exact c.encoded_bytes path.result
  · intro p inside outside
    exact (same.memory p inside).symm.trans (c.finished_frame product path.result p outside)

def stepBound : Nat := transfer.length + Crypto.BlsFpCanonical.RISCV64.StandardCall.stepBound + afterCall.length

set_option maxRecDepth 18000 in
private theorem run_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d e f, Path c a b d e f ∧ SailExecution c env (events a b d e f) out ∧
      (events a b d e f).length ≤ stepBound ∧ Result c out.1 ∧
      ∀ seen ∈ events a b d e f, ∀ access ∈ seen, CallAccess (scope base c.cpu) (memoryEvent access) := by
  obtain ⟨a, b, d, e, f, path⟩ := c.native_path
  obtain ⟨_, _, _, _, _, small⟩ := c.clipped.native_path
  have owned := small.allowed c.clipped_permissions
  change Allowed c.clipped (events _ _ _ _ _) at owned
  rw [public_trace (clipped_public c) small path] at owned
  have allowed : Allowed c (events a b d e f) := by
    simpa [Allowed, Invocation.clipped, scope, inputRegion, outputRegion, stackRegion, view_register] using owned
  obtain ⟨out, run, same⟩ := path.scheduled env allowed
  have bound : (events a b d e f).length ≤ stepBound := by
    simp only [events, List.length_append, path.start.event_count, path.child.wrapper.event_count,
      path.child.inner.event_count, path.child.tail.event_count, path.exit.event_count, stepBound,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.stepBound, Nat.add_assoc, Nat.le_refl]
  exact ⟨out, a, b, d, e, f, path, run, bound, transport path same, allowed⟩

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun _ => stepBound
  scheduled := fun c env events out => SailExecution c env events out
  costed := fun c env profile events out cost => SailExecution c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_to_bytes

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, a, b, d, e, f, _, retired, bound, result, allowed⟩ := run_call c env
    refine ⟨out, _, retired, bound, result, ?_⟩
    intro seen here access member
    obtain ⟨actual, checked, rfl⟩ := List.mem_map.mp member
    exact allowed seen here actual checked
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, a₃, a₄, left, nativeA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, b₀, b₁, b₂, b₃, b₄, right, nativeB, _, _, _⟩ := run_call b envB
    rw [← public_trace same left right] at nativeB
    exact ⟨outA, outB, _, _, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal

end bls_fp_to_bytes
end Crypto.BlsFpToBytes.RISCV64.StandardCall

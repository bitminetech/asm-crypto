import Proofs.BlsFpToBytes.RISCVStandardTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (savedReg)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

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
  obtain ⟨out, run, same, allowed⟩ := path.scheduled env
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

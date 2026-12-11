import Proofs.KzgFrToBytes.RISCVTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.FrToBytes.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.Kzg.FrCanonical.RISCV64 (savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (loaded Op)
open Crypto.BlsFp6Mul.RISCV64
  (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Base.ByteOrder (toLE)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  returnStatus : out.reg 10#5 = 0
  bytes : toLE 32 (readLimbs out.mem (outputRegion c.cpu).base).value =
    referenceBytes (toLE 32 (readLimbs c.cpu.mem (inputRegion c.cpu).base).value)
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem output_kept {base : Addr} (c : Invocation base) {s : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected (finished c) s) :
    readLimbs s.mem (outputRegion c.cpu).base =
      readLimbs (finished c).mem (outputRegion c.cpu).base := by
  have word (off : Nat) (fits : off + 8 ≤ 32) :
      s.mem.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) =
        (finished c).mem.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    symm
    apply same.memory
    apply Or.inr
    apply Or.inl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.outputValid _ (by change off + i.val < 32; have := i.isLt; omega)
  have zero := word 0 (by decide)
  simp only [BitVec.add_zero] at zero
  unfold readLimbs
  rw [zero, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

private theorem transport {base : Addr} {c : Invocation base} {a b d e f : List (List Access)}
    (path : Path c a b d e f) {out : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected (finished c) out) : Result c out := by
  obtain ⟨_, product⟩ := path.product
  have ret := c.return_facts product path.result
  have kept (r : Reg) : out.reg r = (finished c).reg r := by simp only [CPU.reg, same.registers]
  have keepStatus : ∀ i ∈ afterCall, Op.target i ≠ some 10#5 := by
    have complete : afterCall.all (fun i => !(i.target == some 10#5)) = true := by decide +kernel
    intro i hi
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp complete i hi
  refine ⟨(kept _).trans ((path.exit.keeps_register _ keepStatus).trans path.result.returnStatus),
    ?_, same.pc.symm.trans ret.pc, (kept _).trans ret.sp,
    fun i => (kept _).trans (ret.saved i), fun r h => (kept _).trans (path.fixed r h), ?_⟩
  · rw [output_kept c same]
    exact c.encoded_bytes path.result
  · intro p inside outside
    exact (same.memory p inside).symm.trans (c.finished_frame product path.result p outside)

def stepBound : Nat := transfer.length + Crypto.Kzg.FrCanonical.RISCV64.stepBound + afterCall.length

private noncomputable def borrowedCPU {base : Addr} (c : Invocation base) : CPU :=
  c.cpu.write (restrictMem (scope base c.cpu) c.cpu.mem)

private theorem restrict_read_byte {m : Crypto.RISCV64.Memory} {sc : BorrowScope} {p : Addr}
    (held : sc.protected p) (allowed : m.canRead p 1 = true) :
    (restrictMem sc m).canRead p 1 = true :=
  (restricted_read (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans allowed

private theorem restrict_write_byte {m : Crypto.RISCV64.Memory} {sc : BorrowScope} {p : Addr}
    (held : sc.exclusive p) (allowed : m.canWrite p 1 = true) :
    (restrictMem sc m).canWrite p 1 = true :=
  (restricted_write (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using held)).trans allowed

private noncomputable def borrowedCall {base : Addr} (c : Invocation base) : Invocation base :=
  { c with
    cpu := borrowedCPU c
    images := fun i => by
      simpa only [loaded, borrowedCPU, CPU.write, restricted_read8] using c.images i
    fetchSuffix := fun i j => by
      simpa only [borrowedCPU, CPU.write, restricted_read8] using c.fetchSuffix i j
    executable := fun i => (restricted_exec (c.image_held i)).trans (c.executable i)
    readInput := fun p h => restrict_read_byte (sc := scope base c.cpu)
      (.inl (.inr (.inr h))) (c.readInput p h)
    readConstants := fun p h => restrict_read_byte (sc := scope base c.cpu)
      (.inl (.inr (.inl h))) (c.readConstants p h)
    readStack := fun p h => restrict_read_byte (sc := scope base c.cpu)
      (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => restrict_write_byte (sc := scope base c.cpu) (.inr h) (c.writeStack p h)
    writeOutput := fun p h => restrict_write_byte (sc := scope base c.cpu) (.inl h) (c.writeOutput p h)
    constants := by simpa only [borrowedCPU, CPU.write, readLimbs, restricted_read64] using c.constants
    inverse := by simpa only [borrowedCPU, CPU.write, restricted_read64] using c.inverse }


set_option maxRecDepth 18000 in
private theorem run_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d e f, Path c a b d e f ∧ SailExecution c env (events a b d e f) out ∧
      (events a b d e f).length ≤ stepBound ∧ Result c out.1 ∧
      ∀ seen ∈ events a b d e f, ∀ access ∈ seen, CallAccess (scope base c.cpu) (memoryEvent access) := by
  obtain ⟨a, b, d, e, f, path⟩ := c.native_path
  obtain ⟨va, vb, vd, ve, vf, view⟩ := (borrowedCall c).native_path
  have comparable : SamePublic c (borrowedCall c) := ⟨rfl, rfl, rfl, rfl⟩
  have allowed : Allowed c (events a b d e f) := by
    rw [public_trace comparable path view]
    exact view.allowed (restricted_scope (scope base c.cpu) c.cpu.mem)
  obtain ⟨out, run, same⟩ := path.scheduled env allowed
  have bound : (events a b d e f).length ≤ stepBound := by
    simp only [events, List.length_append, path.start.event_count, path.child.wrapper.event_count,
      path.child.inner.event_count, path.child.tail.event_count, path.exit.event_count, stepBound,
      Crypto.Kzg.FrCanonical.RISCV64.stepBound, Nat.add_assoc, Nat.le_refl]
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

namespace kzg_fr_to_bytes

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

end kzg_fr_to_bytes
end Crypto.Kzg.FrToBytes.RISCV64

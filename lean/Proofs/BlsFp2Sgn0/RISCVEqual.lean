import Proofs.BlsFp2Sgn0.RISCVTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Access Addr CPU Reg BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.BlsFpCanonical.RISCV64 (savedReg)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (seen : List (List Access)) (out : EndState) : Prop :=
  SailRun env.schedule 0 env.reference c.cpu seen out.2 out.1 ∧ StateAgrees out.2 out.1 ∧
    SystemRegistersAgree env.reference out.2

structure Result {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  value : s.mem.read64 (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  returns : s.pc = c.cpu.reg 1#5
  stack : s.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, s.reg (savedReg i) = c.cpu.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), s.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

private theorem transport {base : Addr} {c : Invocation base} {mid last final : CPU} {lo hi : List (List Access)}
    (path : Path c mid last lo hi)
    (same : BorrowAgreement (scope base c.cpu).protected (finished last) final) :
    Result c final := by
  have reg (r : Reg) : final.reg r = (finished last).reg r := by simp only [CPU.reg, same.registers]
  have word : final.mem.read64 (outputRegion c.cpu).base = (finished last).mem.read64 (outputRegion c.cpu).base := by
    apply read64_eq_of_cells
    intro i
    exact (same.memory _ (.inr (.inl (caller_region_contains_offset _ c.outputValid i.val i.isLt)))).symm
  refine ⟨word.trans path.result.value, same.pc.symm.trans path.result.returns, (reg _).trans path.result.stack,
    fun i => (reg _).trans (path.result.saved i), fun r present => (reg _).trans (path.fixed r present), ?_⟩
  intro p inside outside
  exact (same.memory p inside).symm.trans (path.linked.keeps_scope_exterior c c.permissions p outside)

theorem run_checked {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out middle last lo hi, Path c middle last lo hi ∧
      SailExecution c env (events c middle last lo hi) out ∧
      (events c middle last lo hi).length ≤ stepBound ∧ Result c out.1 ∧
      Allowed (scope base c.cpu) (events c middle last lo hi) := by
  obtain ⟨middle, last, lo, hi, path⟩ := native_path c
  obtain ⟨final, machine, schedule, held, allowed⟩ := path.linked.to_sail env.start 0
  exact ⟨(final, machine), middle, last, lo, hi, path, ⟨schedule, held.native, held.system⟩,
    path.bounded, transport path held.agrees, allowed⟩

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
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp2_sgn0

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, _, _, _, _, _, run, bound, result, allowed⟩ := run_checked c env
    exact ⟨out, _, run, bound, result, fun e seen event member => by
      obtain ⟨a, inside, rfl⟩ := List.mem_map.mp member
      exact allowed e seen a inside⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, _, _, _, _, left, runA, _, _, _⟩ := run_checked a envA
    obtain ⟨outB, _, _, _, _, right, runB, _, _, _⟩ := run_checked b envB
    rw [← public_trace same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sgn0
end Crypto.BlsFp2Sgn0.RISCV64

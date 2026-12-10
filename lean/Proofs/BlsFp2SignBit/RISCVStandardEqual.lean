import Proofs.BlsFp2SignBit.RISCVStandardTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsFpCanonical.RISCV64 (savedReg)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (seen : List (List Access)) (out : EndState) : Prop :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule 0 env.reference c.cpu seen out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.reference out.2

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  word : out.mem.read64 (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (savedReg i) = c.cpu.reg (savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem transport {base : Addr} {c : Invocation base} {serial out : CPU}
    (result : TailResult c serial) (fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), serial.reg r = c.cpu.reg r)
    (frame : ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)
    (same : BorrowAgreement (scope base c.cpu).protected serial out) : Result c out := by
  have reg (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨?_, (reg _).trans result.status, same.pc.symm.trans result.pc, (reg _).trans result.sp, fun i => (reg _).trans (result.saved i),
    fun r h => (reg _).trans (fixed r h), ?_⟩
  · have word : out.mem.read64 (outputRegion c.cpu).base = serial.mem.read64 (outputRegion c.cpu).base := by
      apply read64_eq_of_cells
      intro i
      exact (same.memory _ (.inr (.inl (caller_region_contains_offset _ c.outputValid i.val i.isLt)))).symm
    exact word.trans result.word
  · intro p held exterior
    exact (same.memory p held).symm.trans (frame p exterior)

attribute [local irreducible] finished

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem run_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out s t a b p l q r, Path c s t a b p l q r ∧ SailExecution c env (events c s a b p l q r) out ∧
      (events c s a b p l q r).length ≤ stepBound ∧ Result c out.1 ∧ Allowed (scope base c.cpu) (events c s a b p l q r) := by
  obtain ⟨s, t, a, b, p, l, q, r, path⟩ := native_path c
  obtain ⟨out, m, executed, last, allowed⟩ := path.replay.to_sail env.start 0
  exact ⟨(out, m), s, t, a, b, p, l, q, r, path, ⟨executed, last.native, last.system⟩, path.length_le,
    transport path.result path.fixed (path.replay.keeps_scope_exterior c.permissions) last.agrees, allowed⟩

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
  scheduled := fun c env seen out => SailExecution c env seen out
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp2_sign_bit

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, s, t, a, b, p, l, q, r, _, executed, bound, result, allowed⟩ := run_call c env
    refine ⟨out, _, executed, bound, result, ?_⟩
    intro seen here access member
    obtain ⟨actual, checked, rfl⟩ := List.mem_map.mp member
    exact allowed seen here actual checked
  · intro base a b envA envB same profile
    obtain ⟨outA, _, _, _, _, _, _, _, _, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, _, _, _, _, _, _, _, _, right, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sign_bit
end Crypto.BlsFp2SignBit.RISCV64.StandardCall

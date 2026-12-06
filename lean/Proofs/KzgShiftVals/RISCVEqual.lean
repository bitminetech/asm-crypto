import Proofs.KzgShiftVals.RISCVBookendsTrace
import Proofs.KzgShiftVals.RISCVFixed
import Proofs.KzgShiftVals.RISCVSchedule
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.Kzg.ShiftVals.RISCV64.Frame (savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.ShiftVals.ARM64 (read_unchanged)
open Crypto.HMACSHA256 (BorrowedNative)

def stepBound (n : Nat) : Nat := iterationLength * n + 63

def inputArray {base : Addr} (c : Invocation base) : Array Nat :=
  Array.ofFn (fun i : Fin c.n => inputResidue c i.val)

def factorResidue {base : Addr} (c : Invocation base) : Nat :=
  (readLimbs c.cpu.mem (factorArea c.cpu).base).value

theorem reference_lookup {base : Addr} (c : Invocation base) (i : Nat) (fit : i < c.n) :
    (referenceResidues (inputArray c) (factorResidue c))[i]? = some (expectedResidue c i) := by
  rw [reference_index, inputArray, Array.getElem?_ofFn, dif_pos fit]
  rfl

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  values : ∀ i < c.n, (referenceResidues (inputArray c) (factorResidue c))[i]? =
    some (readLimbs out.mem (scalarArea c i).base).value
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ j : Fin 13, out.reg (savedReg j) = c.cpu.reg (savedReg j)
  fixed : ∀ r ∈ fixedRegisters, out.reg r = c.cpu.reg r
  memory : ∀ p, (scope base c.cpu c.n).protected p → ¬(scope base c.cpu c.n).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem result_of_schedule {base : Addr} {c : Invocation base} {s actual : CPU}
    {trace : List (List Access)} (path : Path base c.cpu trace (returned s))
    (fin : LoopAt c s c.n) (ret : Returned c s (returned s))
    (agree : BorrowAgreement (scope base c.cpu c.n).protected (returned s) actual) : Result c actual := by
  have regs (r : Reg) : actual.reg r = (returned s).reg r := by simp only [CPU.reg, agree.registers]
  refine ⟨?_, agree.pc.symm.trans ret.pc, (regs _).trans ret.stack, fun j => (regs _).trans (ret.savedRegs j),
    fun r h => (regs r).trans (path.fixed c.images c.code_rights r h), ?_⟩
  · intro i fit
    have values : readLimbs actual.mem (scalarArea c i).base = readLimbs (returned s).mem (scalarArea c i).base :=
      read_unchanged (scalar_valid c fit) (by decide : 32 ≤ 32)
        (fun p h => (agree.memory p (Or.inr (Or.inr (scalar_inside c fit p h)))).symm)
    rw [values, ret.memory, fin.valuesDone i fit]
    exact reference_lookup c i fit
  · intro p held outside
    exact (agree.memory p held).symm.trans ((congrArg (fun mem => mem.cells p) ret.memory).trans
      (fin.memory.untouched p outside))

theorem paired {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    ∃ s t trace, trace.length = stepBound c.n ∧
      Path base c.cpu trace (returned s) ∧ Path base d.cpu trace (returned t) ∧
      LoopAt c s c.n ∧ Returned c s (returned s) ∧ LoopAt d t d.n ∧ Returned d t (returned t) := by
  obtain ⟨costS, enterS, beginS⟩ := starting_loop c
  obtain ⟨_, enterT, beginT⟩ := starting_loop d
  obtain ⟨s, t, middle, cost, runS, runT, endS, endT⟩ := loop_paired same beginS beginT
  obtain ⟨exitCost, exitS, retS⟩ := finish_linked endS
  obtain ⟨_, exitT, retT⟩ := finish_linked endT
  have actS := enterS.append (runS.append exitS)
  have actT := enterT.append (runT.append exitT)
  refine ⟨s, t, _, ?_, actS, ?_, endS, retS, endT, retT⟩
  · simp only [List.length_append, costS, cost, exitCost, stepBound, Nat.sub_zero]
    omega
  · rw [start_public same, finish_public same endS endT]
    exact actT

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (trace : List (List Access)) (out : EndState) : Prop :=
  NativeExecution env.schedule 0 env.machine c.cpu trace out.2 out.1 ∧ StateAgrees out.2 out.1 ∧
    SystemRegistersAgree env.machine out.2

theorem realize {base : Addr} (c : Invocation base) (env : c.Environment) {s : CPU}
    {trace : List (List Access)} (path : Path base c.cpu trace (returned s))
    (fin : LoopAt c s c.n) (ret : Returned c s (returned s)) :
    ∃ out, SailExecution c env trace out ∧ Result c out.1 ∧
      ∀ step ∈ trace, ∀ access ∈ step, CallAccess (scope base c.cpu c.n) (memoryEvent access) := by
  obtain ⟨last, actual, native, agrees, system, borrow, observed⟩ := realize_path c env path
  exact ⟨(actual, last), ⟨native, agrees, system⟩, result_of_schedule path fin ret borrow, observed⟩

private theorem reflexive {base : Addr} (c : Invocation base) : SamePublic c c :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu c.n
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun c => stepBound c.n
  scheduled := SailExecution
  costed := fun c env _ seen out cost => SailExecution c env seen out ∧ cost = seen.length
  samePublic := SamePublic

namespace kzg_shift_vals

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨s, _, trace, bound, path, _, fin, ret, _, _⟩ := paired (reflexive c)
    obtain ⟨out, native, correct, allowed⟩ := realize c env path fin ret
    refine ⟨out, trace, native, bound.le, correct, ?_⟩
    intro e seen access member
    obtain ⟨actual, real, rfl⟩ := List.mem_map.mp member
    exact allowed e seen actual real
  · intro base c d envC envD same _
    obtain ⟨s, t, trace, _, a, b, ac, ar, bc, br⟩ := paired same
    obtain ⟨outC, ranC, _, _⟩ := realize c envC a ac ar
    obtain ⟨outD, ranD, _, _⟩ := realize d envD b bc br
    exact ⟨outC, outD, trace, trace.length, ⟨ranC, rfl⟩, ⟨ranD, rfl⟩⟩

#print axioms equal

end kzg_shift_vals
end Crypto.Kzg.ShiftVals.RISCV64

import Proofs.BlsG1Neg.ARM64ActualPath
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsG1Neg.ARM64 (Word pointAt coordinate_valid coordinate_inside words_from_cells)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : Crypto.BlsG1Neg.Result (pointAt c.cpu.mem ((c.cpu.readReg64 .x0))) (pointAt out.mem ((c.cpu.readReg64 .x1)))
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : samePlatform c.cpu out
  unchanged : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem point_equal_on {base : Word} {c : Invocation base} {m n : Arm64.Memory}
    (cells : SameCellsOn (scope base c.cpu).protected m n) :
    pointAt m ((c.cpu.readReg64 .x1)) = pointAt n ((c.cpu.readReg64 .x1)) := by
  have words (i : Fin 3) :=
    words_from_cells (m := m) (n := n) (coordinate_valid c.outputValid i)
      (fun p h => cells p (Or.inr (Or.inl (coordinate_inside c.outputValid i h))))
  unfold pointAt
  rw [words 0, words 1, words 2]

theorem result_transport {base : Word} {c : Invocation base} {serial out : Arm64.State}
    (state : CPUProjection serial = CPUProjection out)
    (memory : SameCellsOn (scope base c.cpu).protected serial.mem out.mem)
    (result : Result c serial) : Result c out := by
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) state).symm
  refine ⟨?_, (register .x0).trans result.status,
    (congrArg Arm64.State.pc state).symm.trans result.returns,
    (congrArg Arm64.State.sp state).symm.trans result.stack,
    (congrArg Arm64.State.status state).symm.trans result.live,
    fun i => (register _).trans (result.saved i), ?_, ?_⟩
  · rw [← point_equal_on memory]
    exact result.value
  · exact ⟨(congrArg Arm64.State.vregs state).symm.trans result.platform.1,
      (congrArg Arm64.State.fpsr state).symm.trans result.platform.2.1,
      (congrArg Arm64.State.tpidrEl0 state).symm.trans result.platform.2.2.1,
      (register .x18).trans result.platform.2.2.2⟩
  · exact fun p held outside => (memory p held).symm.trans (result.unchanged p held outside)

open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)

set_option maxRecDepth 8192 in
private theorem serial_saved {base : Word} (c : Invocation base)
    (site : (prepared c.cpu).pc = base + 132#64) (i : Fin 12) :
    (complete c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) := by
  let kept : Nat → Bool := fun n => decide (23 ≤ n ∧ n ≤ 28)
  have first : RegisterFrame kept c.cpu (prepared c.cpu) :=
    decoded_register_frame _ beforeCall c.cpu (by decide +kernel)
  have last : RegisterFrame kept (afterFp c.cpu) (complete c.cpu) :=
    decoded_register_frame _ afterCall (afterFp c.cpu) (by decide +kernel)
  have child := Crypto.BlsFpNeg.ARM64.Standard.Actual.frame (called c.cpu)
  have jump (r : BitVec 5) (apart : r ≠ 30#5) :
      (called c.cpu).readReg64 (.gpr r) = (prepared c.cpu).readReg64 (.gpr r) := by
    change (runDecoded [call] (prepared c.cpu)).readReg64 (.gpr r) = _
    rw [call_effect base _ site]
    exact Crypto.BlsG1Neg.ARM64.branch_register _ _ _ apart
  have high (r : BitVec 5) (check : kept r.toNat = true)
      (native : nativeSaved r.toNat = true) (apart : r ≠ 30#5) :
      (complete c.cpu).readReg64 (.gpr r) = c.cpu.readReg64 (.gpr r) :=
    (last.regs r check).trans ((child.regs r native).trans ((jump r apart).trans (first.regs r check)))
  obtain ⟨i, bound⟩ := i
  have restored := c.finished.2.2.2.2.2
  interval_cases i
  · exact restored 0
  · exact restored 1
  · exact restored 2
  · exact restored 3
  · exact restored 4
  · exact restored 5
  · exact high 23#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact high 24#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact high 25#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact high 26#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact high 27#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact high 28#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)


set_option maxRecDepth 8192 in
theorem serial_result {base : Word} (c : Invocation base) : Result c (complete c.cpu) := by
  have p := prefix_effect c.cpu c.prefixGrants
  have site : (prepared c.cpu).pc = base + 132#64 := by rw [p.pc, c.pc]
  exact ⟨c.serialValue, c.finished.1, c.finished.2.1, c.finished.2.2.1,
    c.finished.2.2.2.1, serial_saved c site, serial_platform base c.cpu site,
    fun p _ outside => c.serialFrame p outside⟩

theorem trace_bound {base : Word} {c : Invocation base} {a b d : List InstructionObservation}
    (replay : Path c a b d) :
    (a ++ [instructionObservation call (prepared c.cpu)] ++ b ++ d).length ≤ 80 := by
  simp only [List.length_append, List.length_singleton, replay.first.event_count,
    replay.middle.event_count, replay.last.event_count]
  decide +kernel

end Crypto.BlsG1Neg.ARM64Actual

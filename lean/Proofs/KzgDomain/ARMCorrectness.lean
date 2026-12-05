import Proofs.KzgDomain.ARMEnd
import Proofs.KzgDomain.ARMValue
import Mathlib.Tactic.IntervalCases


set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State)
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation ModeledCPUABI observedAccessEvent
  nonvolatile caller_region_contains_offset read8_of_cell)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.KzgBitReversal (Index address address_in_arena)
open Crypto.HMACSHA256.ARM64 (savedRegister)

theorem root_entry_fixed (base : Word) (s : State) : FixedCPU s (rootsEntry base s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [rootsEntry, readyRoots, Crypto.HMACSHA256.ARM64.enteredState, Arm64.State.setMem,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x18, Arm64.Reg.x19, Arm64.Reg.x29, Arm64.Reg.lr]

theorem reversal_entry_fixed (base : Word) (s : State) : FixedCPU s (reversalEntry base s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [reversalEntry, readyReversal, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x18, Arm64.Reg.x19, Arm64.Reg.lr]

theorem finish_nonvolatile {base : Word} {s start out : State}
    {env : BorrowEnvironment (scope base s) (fun _ => True)} {tick : Nat} {obs : List InstructionObservation}
    (finished : FinishRun base s start env tick obs out) (fixed : FixedCPU s out) :
    nonvolatile out = nonvolatile s := by
  funext i
  obtain ⟨i, bound⟩ := i
  interval_cases i
  · exact fixed.x18
  · exact finished.saved ⟨2, by decide⟩
  · exact finished.saved ⟨3, by decide⟩
  · exact finished.saved ⟨4, by decide⟩
  · exact finished.saved ⟨5, by decide⟩
  · exact finished.saved ⟨6, by decide⟩
  · exact finished.saved ⟨7, by decide⟩
  · exact finished.saved ⟨8, by decide⟩
  · exact finished.saved ⟨9, by decide⟩
  · exact finished.saved ⟨10, by decide⟩
  · exact finished.saved ⟨11, by decide⟩
  · exact finished.saved ⟨0, by decide⟩
  · exact finished.saved ⟨1, by decide⟩

variable {base : Word} {s entry middle callEntry reversed out : State} {c : Invocation base s}
variable {env : BorrowEnvironment (scope base s) (fun _ => True)}
variable {before roots callObs reverseObs finishObs : List InstructionObservation}

theorem completed_abi
    (first : FirstCall c env before roots entry middle)
    (second : SecondCall c first.before_reversal env (before ++ roots).length callObs reverseObs callEntry reversed)
    (finished : FinishRun base s reversed env (((before ++ roots) ++ callObs) ++ reverseObs).length finishObs out) :
    ModeledCPUABI s out := by
  have root := first.root.result.abi
  have rootSaved : FixedCPU (rootsEntry base s) middle :=
    ⟨root.x18_to_x30 ⟨18, by decide⟩ (by decide), root.vectors, root.fpsr, root.threadPointer⟩
  have rev := second.result.registers
  have reverseSaved : FixedCPU (reversalEntry base middle) reversed :=
    ⟨rev.regs ⟨18, by decide⟩ (by decide), rev.vectors, rev.fpsr, rev.threadPointer⟩
  have fixed := (root_entry_fixed base s).trans
    (rootSaved.trans ((reversal_entry_fixed base middle).trans (reverseSaved.trans finished.cpu)))
  exact ⟨finish_nonvolatile finished fixed, finished.stack, fixed.vectors, fixed.fpsr, fixed.tls⟩

structure Result (base : Word) (s out : State) : Prop where
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI s out
  value : ∀ (i : Index 12) (j : Fin 32),
    UInt8.ofBitVec (out.mem.read8 (address (s.readReg64 .x0) i j)) =
      (reference[i.val]'(by rw [reference_size]; exact i.isLt))[j.val]
  frame : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

theorem completed_value
    (first : FirstCall c env before roots entry middle)
    (second : SecondCall c first.before_reversal env (before ++ roots).length callObs reverseObs callEntry reversed)
    (finished : FinishRun base s reversed env (((before ++ roots) ++ callObs) ++ reverseObs).length finishObs out) :
    Result base s out := by
  refine ⟨finished.returns, finished.live, completed_abi first second finished, ?_, ?_⟩
  · intro i j
    have hit : (table s).Contains (address (s.readReg64 .x0) i j) :=
      address_in_arena (bits := 12) (stride := 32) c.tableValid i j
    have read := read8_of_cell _ (finished.cells _ (.inr (.inr hit))).symm
    rw [read]
    exact permuted_value first second i j
  · intro p held outside
    rcases held with ⟨r, listed, hit⟩ | hit
    · exact (finished.cells p (.inl ⟨r, listed, hit⟩)).symm.trans
        ((second.fixed listed hit).trans (first.fixed listed hit))
    · exact (outside hit).elim

end Crypto.Kzg.Domain.ARM64

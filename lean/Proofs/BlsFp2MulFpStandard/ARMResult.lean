import Proofs.BlsFp2MulFpStandard.ARMAmbient
import Proofs.BlsFp2MulFpStandard.ARMSaved
import Proofs.BlsFp2Add.ARMEqual

namespace Crypto.BlsFp2MulFpStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFp12Mul.ARM64 (view view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpPow.ARM64 (read_words_of_cells)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsFp2Add.ARM64 (words_from_read)

set_option maxRecDepth 15000
set_option maxHeartbeats 4500000

def memInput (s : State) : Crypto.BlsFp2Add.Element :=
  ⟨(readWords s.mem (lane (left s) false).base).bytes, (readWords s.mem (lane (left s) true).base).bytes⟩

def scalarInput (s : State) : Crypto.BlsFpNeg.FieldElement :=
  (readWords s.mem (right s).base).bytes

def values (m : Arm64.Memory) (r : Region) : Nat × Nat :=
  ((readWords m (lane r false).base).value, (readWords m (lane r true).base).value)

def coefficient (s : State) (hi : Bool) : Nat :=
  referenceValue (readWords s.mem (lane (left s) hi).base).value (readWords s.mem (right s).base).value

private theorem lane_written (m : Arm64.Memory) (r : Region) (w : Words) :
    readWords (writeWords m r.base w) r.base = w := by
  apply words_from_read
  intro i
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem output_value {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu))
    (hi : Bool) :
    (readWords (finish base c.cpu).mem (lane (dst c.cpu) hi).base).value = coefficient c.cpu hi := by
  obtain ⟨u, lowEffect⟩ := child_effect low
  obtain ⟨v, highEffect⟩ := child_effect high
  cases hi
  · have separate : (lane (dst c.cpu) true).Disjoint (lane (dst c.cpu) false) := by
      intro p hit
      exact regionSlices_disjoint _ 0 48 48 48 c.dstExtent (by decide) (by change 96 ≤ 96; decide)
        p ⟨hit.2, hit.1⟩
    have keep : readWords (finish base c.cpu).mem (lane (dst c.cpu) false).base =
        readWords (finishChild (startLow base c.cpu)).mem (lane (dst c.cpu) false).base := by
      apply read_words_of_cells _ _ _ (lane_valid rfl c.dstExtent false) (by change 48 ≤ 48; decide)
      intro p hit
      exact highEffect.keeps high p (fun h => separate p ⟨h, hit⟩)
        (fun h => c.stackDst p ⟨child_inside c h, lane_member rfl c.dstExtent hit⟩)
    rw [keep, lowEffect.memory, lane_written]
    exact lowEffect.number
  · change (readWords (finishChild (startHigh base c.cpu)).mem _).value = _
    rw [highEffect.memory, lane_written]
    exact highEffect.number

private theorem transported_value {base : Word} (c : Call base) (r : Routes (clipped c)) {out : State}
    (cells : SameCellsOn (scope base c.cpu).protected (finish base (clipped c).cpu).mem
      (view (scope base c.cpu) out).mem) (hi : Bool) :
    (readWords out.mem (lane (dst c.cpu) hi).base).value = coefficient c.cpu hi := by
  have read : readWords (view (scope base c.cpu) out).mem (lane (dst c.cpu) hi).base =
      readWords (finish base (clipped c).cpu).mem (lane (dst c.cpu) hi).base := by
    apply read_words_of_cells _ _ _ (lane_valid rfl c.dstExtent hi) (by change 48 ≤ 48; decide)
    exact fun p hit => (cells p (.inr (.inr (lane_member rfl c.dstExtent hit)))).symm
  have numeric := congrArg Words.value read
  simp only [view_mem, readWords, restricted_read64] at numeric
  apply numeric.trans
  have value := output_value (clipped c) r.lowReady r.highReady hi
  simpa only [coefficient, clipped, left, right, dst, view_mem,
    Crypto.BlsFp12Mul.ARM64.view_reg, readWords, restricted_read64] using value

structure Result {base : Word} (c : Call base) (out : State) : Prop where
  coefficientValue : ∀ hi, (readWords out.mem (lane (dst c.cpu) hi).base).value = coefficient c.cpu hi
  ethlib : values out.mem (dst c.cpu) = ethlibReference (memInput c.cpu) (scalarInput c.cpu)
  decoded : decode (values out.mem (dst c.cpu)) =
    (decodeCoefficient (EthLib.Base.ByteOrder.ofLE (memInput c.cpu).c0) *
      decodeCoefficient (EthLib.Base.ByteOrder.ofLE (scalarInput c.cpu)),
     decodeCoefficient (EthLib.Base.ByteOrder.ofLE (memInput c.cpu).c1) *
      decodeCoefficient (EthLib.Base.ByteOrder.ofLE (scalarInput c.cpu)))
  canonical : ∀ hi, (readWords out.mem (lane (dst c.cpu) hi).base).value < modulus
  running : out.status = .Running
  ret : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  status : out.readReg64 .x0 = 0#64
  preserved : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved c.cpu out

private theorem verified_result {base : Word} (c : Call base) (r : Routes (clipped c))
    {out : State} (state : CPUProjection (finish base (clipped c).cpu) = CPUProjection out)
    (cells : SameCellsOn (scope base c.cpu).protected (finish base (clipped c).cpu).mem
      (view (scope base c.cpu) out).mem) : Result c out := by
  have numeric := transported_value c r cells
  have running := result_state (clipped c) r.lowReady r.highReady
  have platform := preserved (clipped c) r.lowReady r.highReady
  have ha0 : EthLib.Base.ByteOrder.ofLE (memInput c.cpu).c0 < modulus := by
    simpa only [memInput, Crypto.BlsFpNeg.ofLE_words] using c.canonicalLeft false
  have ha1 : EthLib.Base.ByteOrder.ofLE (memInput c.cpu).c1 < modulus := by
    simpa only [memInput, Crypto.BlsFpNeg.ofLE_words] using c.canonicalLeft true
  have hk : EthLib.Base.ByteOrder.ofLE (scalarInput c.cpu) < modulus := by
    simpa only [scalarInput, Crypto.BlsFpNeg.ofLE_words] using c.canonicalRight
  have ethlib : values out.mem (dst c.cpu) = ethlibReference (memInput c.cpu) (scalarInput c.cpu) := by
    rw [ethlib_agreement _ _ ha0 ha1 hk, values, numeric false, numeric true]
    simp only [coefficient, BlsFp2MulFp.reference, memInput, scalarInput, Crypto.BlsFpNeg.ofLE_words]
  refine ⟨numeric, ethlib, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ethlib]
    exact decoded_ethlib_agreement _ _ ha0 ha1 hk
  · intro hi
    rw [numeric hi]
    exact Nat.mod_lt _ (by decide)
  · exact (congrArg State.status state).symm.trans running.1
  · exact (congrArg State.pc state).symm.trans running.2.1
  · exact (congrArg State.sp state).symm.trans running.2.2.1
  · have reg := congrArg (fun s : State => s.readReg64 .x0) state
    exact (by simpa only [projection_read64] using reg.symm : out.readReg64 .x0 = _).trans running.2.2.2
  · refine ⟨?_, (congrArg State.vregs state).symm.trans platform.vectors,
        (congrArg State.fpsr state).symm.trans platform.fpsr,
        (congrArg State.tpidrEl0 state).symm.trans platform.threadPointer⟩
    intro reg held
    have eq := congrArg (fun s : State => s.readReg64 (.gpr reg)) state
    exact (by simpa only [projection_read64] using eq.symm : out.readReg64 (.gpr reg) = _).trans
      (platform.regs reg held)

theorem ambient_result {base : Word} (c : Call base) (env : c.Environment) :
    ∃ r : Routes (clipped c), ∃ serial out,
      LinkedExecution (program base) c.cpu r.observations serial ∧
      LinkedSchedule (program base) env 0 c.cpu r.observations out ∧ Result c out ∧
      (∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ event ∈ r.observations, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨r, serial, out, actual, schedule, state, cells, frame, stable, rights⟩ := ambient_path c env
  exact ⟨r, serial, out, actual, schedule, verified_result c r state cells, frame, stable, rights⟩

end Crypto.BlsFp2MulFpStandard.ARM64

import Proofs.BlsFp2MulNrStandard.ARMAmbient
import Proofs.BlsFp2Add.ARMEqual
import Proofs.BlsFp2MulNrStandard.ARMSaved

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul.ARM64 (view view_mem)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.BlsFp2Add.ARM64 (words_from_read)

set_option maxRecDepth 10000

def memInput (r : Arm64.State → Region) (s : Arm64.State) : Crypto.BlsFp2Add.Element :=
  ⟨(readWords s.mem (lane (r s) false).base).bytes,
    (readWords s.mem (lane (r s) true).base).bytes⟩

private theorem lane_written (m : Arm64.Memory) (r : Region) (w : Words) :
    readWords (writeWords m r.base w) r.base = w := by
  apply words_from_read
  intro i
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem output_word {base : Word} (c : Call base)
    (low : Ready c false (startLow base c.cpu)) (high : Ready c true (startHigh base c.cpu))
    (hi : Bool) :
    readWords (finish base c.cpu).mem (lane (dst c.cpu) hi).base = answer c.cpu hi := by
  rw [serial_memory c low high, answerMemory]
  cases hi
  · have separate : (lane (dst c.cpu) true).Disjoint (lane (dst c.cpu) false) := by
      intro p hit
      exact regionSlices_disjoint _ 0 48 48 48 c.dstExtent (by decide) (by change 96 ≤ 96; omega)
        p ⟨hit.2, hit.1⟩
    have equal := Crypto.BlsFp2Add.read_words_after_disjoint_writes
      (writeWords (savedMemory c.cpu) (lane (dst c.cpu) false).base (answer c.cpu false))
      (lane (dst c.cpu) true) (lane (dst c.cpu) false) (nthWord (answer c.cpu true)) 6
      (by change 48 ≤ 48; omega) (lane_valid rfl c.dstExtent true) (lane_valid rfl c.dstExtent false)
      separate 0 (by change 48 ≤ 48; omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at equal
    exact equal.trans (lane_written _ _ _)
  · exact lane_written _ _ _

def values (m : Arm64.Memory) (r : Region) : Nat × Nat :=
  ((readWords m (lane r false).base).value, (readWords m (lane r true).base).value)

private theorem view_answer {base : Word} (c : Call base) (hi : Bool) :
    answer (clipped c).cpu hi = answer c.cpu hi := by
  simp only [answer, clipped, left, right, view_mem, Crypto.BlsFp12Mul.ARM64.view_reg,
    readWords, Crypto.BlsFp6Mul.RISCV64.restricted_read64]

private theorem transported_words {base : Word} (c : Call base) (r : Routes (clipped c))
    {out : Arm64.State}
    (cells : SameCellsOn (scope base c.cpu).protected (finish base (clipped c).cpu).mem
      (view (scope base c.cpu) out).mem)
    (hi : Bool) :
    readWords out.mem (lane (dst c.cpu) hi).base = answer c.cpu hi := by
  have eq := output_word (clipped c) r.lowReady r.highReady hi
  apply words_from_read
  intro i
  have onLane (j : Fin 8) :
      (lane (dst c.cpu) hi).Contains
        ((lane (dst c.cpu) hi).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (lane_valid rfl c.dstExtent hi) _ (by
      change _ < 48
      have := i.isLt
      have := j.isLt
      omega)
  have read := read64_eq_of_cells
    ((lane (dst c.cpu) hi).base + BitVec.ofNat 64 (8 * i.val))
    (fun j => (cells _ (.inr (.inr (lane_member rfl c.dstExtent (onLane j))))).symm)
  rw [view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read64] at read
  have value : readWords (finish base (clipped c).cpu).mem (lane (dst c.cpu) hi).base = answer c.cpu hi :=
    eq.trans (view_answer c hi)
  have indexed := congrArg (fun w => nthWord w i.val) value
  rcases i with ⟨i, bound⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases with h | h | h | h | h | h <;> subst i <;>
    exact read.trans (by simpa [readWords, nthWord] using indexed)

structure Result {base : Word} (c : Call base) (out : Arm64.State) : Prop where
  words : ∀ hi, readWords out.mem (lane (dst c.cpu) hi).base = answer c.cpu hi
  ethlib : values out.mem (dst c.cpu) = ethlibReference (memInput left c.cpu)
  decoded : decode (values out.mem (dst c.cpu)) =
    (decodeCoefficient (EthLib.Base.ByteOrder.ofLE (memInput left c.cpu).c0) -
      decodeCoefficient (EthLib.Base.ByteOrder.ofLE (memInput left c.cpu).c1),
     decodeCoefficient (EthLib.Base.ByteOrder.ofLE (memInput left c.cpu).c0) +
      decodeCoefficient (EthLib.Base.ByteOrder.ofLE (memInput left c.cpu).c1))
  canonical : ∀ hi, (readWords out.mem (lane (dst c.cpu) hi).base).value < modulus
  running : out.status = .Running
  ret : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  status : out.readReg64 .x0 = 0#64
  preserved : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved c.cpu out

set_option maxHeartbeats 2000000 in
private theorem verified_result {base : Word} (c : Call base) (r : Routes (clipped c))
    {out : Arm64.State} (state : CPUProjection (finish base (clipped c).cpu) = CPUProjection out)
    (cells : SameCellsOn (scope base c.cpu).protected (finish base (clipped c).cpu).mem
      (view (scope base c.cpu) out).mem) :
    Result c out := by
  have output := transported_words c r cells
  have running := result_state (clipped c) r.lowReady r.highReady
  have platform := preserved (clipped c) r.lowReady r.highReady
  have h0 : EthLib.Base.ByteOrder.ofLE (memInput left c.cpu).c0 < modulus := by
    simpa only [memInput, Crypto.BlsFpNeg.ofLE_words] using c.canonicalLeft false
  have h1 : EthLib.Base.ByteOrder.ofLE (memInput left c.cpu).c1 < modulus := by
    simpa only [memInput, Crypto.BlsFpNeg.ofLE_words] using c.canonicalLeft true
  have ethlib : values out.mem (dst c.cpu) = ethlibReference (memInput left c.cpu) := by
    rw [ethlib_agreement _ h0 h1]
    unfold values memInput
    rw [output false, output true]
    exact Prod.ext
      (Crypto.BlsFpSub.residues_reference _ _ (c.canonicalLeft false) (c.canonicalLeft true))
      (Crypto.BlsFpAdd.residues_reference _ _ (c.canonicalLeft false) (c.canonicalLeft true))
  refine ⟨output, ethlib, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ethlib]
    exact decoded_ethlib_agreement _ h0 h1
  · intro hi
    have bounds := canonical_ethlib _ h0 h1
    cases hi
    · change (values out.mem (dst c.cpu)).1 < modulus
      rw [ethlib]
      exact bounds.1
    · change (values out.mem (dst c.cpu)).2 < modulus
      rw [ethlib]
      exact bounds.2
  · exact (congrArg Arm64.State.status state).symm.trans running.1
  · exact (congrArg Arm64.State.pc state).symm.trans running.2.1
  · exact (congrArg Arm64.State.sp state).symm.trans running.2.2.1
  · exact (congrArg (fun s => s.readReg64 .x0) state).symm.trans running.2.2.2
  · exact ⟨fun r held => (congrArg (fun s => s.readReg64 (.gpr r)) state).symm.trans (platform.regs r held),
      (congrArg Arm64.State.vregs state).symm.trans platform.vectors,
      (congrArg Arm64.State.fpsr state).symm.trans platform.fpsr,
      (congrArg Arm64.State.tpidrEl0 state).symm.trans platform.threadPointer⟩

open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)

theorem ambient_result {base : Word} (c : Call base) (env : c.Environment) :
    ∃ r : Routes (clipped c), ∃ serial out,
      LinkedExecution (program base) c.cpu r.observations serial ∧
      LinkedSchedule (program base) env 0 c.cpu r.observations out ∧ Result c out ∧
      (∀ p, ¬ (scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, (scope base c.cpu).protected p → ¬ (scope base c.cpu).exclusive p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ r.observations, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨r, serial, out, actual, schedule, cpu, cells, frame, scheduledFrame, access⟩ := ambient_path c env
  exact ⟨r, serial, out, actual, schedule, verified_result c r cpu cells, frame, scheduledFrame, access⟩

end Crypto.BlsFp2MulNrStandard.ARM64

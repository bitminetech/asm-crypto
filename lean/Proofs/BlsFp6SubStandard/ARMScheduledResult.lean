import Proofs.BlsFp6SubStandard.ARMAmbient
import Proofs.BlsFp6SubStandard.ARMABI

namespace Crypto.BlsFp6SubStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFp2SubStandard.ARM64 (returned)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.BlsFp6Sub (Coefficients)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def coefficient (r : Region) (i : Fin 3) (hi : Bool) :=
  Crypto.BlsFp2SubStandard.ARM64.lane (lane r i) hi

def coefficients (m : Arm64.Memory) (r : Region) : Coefficients :=
  ⟨⟨readWords m (coefficient r 0 false).base, readWords m (coefficient r 0 true).base⟩,
    ⟨readWords m (coefficient r 1 false).base, readWords m (coefficient r 1 true).base⟩,
    ⟨readWords m (coefficient r 2 false).base, readWords m (coefficient r 2 true).base⟩⟩

private theorem transported_words {base : Word} (c : Call base) (r : Run (clipped c))
    {out : State} (cells : SameCellsOn (scope base c.cpu).protected
      (returned r.high.out).mem (view (scope base c.cpu) out).mem) (i : Fin 3) (hi : Bool) :
    readWords out.mem (coefficient (dst c.cpu) i hi).base = value c.cpu i hi := by
  let area := coefficient (dst c.cpu) i hi
  have eq : readWords (returned r.high.out).mem area.base = value c.cpu i hi := by
    simpa only [coefficient, value, clipped, left, right, dst, view_mem, view_reg, readWords,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using r.words i hi
  change readWords out.mem area.base = _
  apply Crypto.BlsFp2Add.ARM64.words_from_read
  intro j
  have onLane (k : Fin 8) : area.Contains
      (area.base + BitVec.ofNat 64 (8 * j.val) + BitVec.ofNat 64 k.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _
      (Crypto.BlsFp2SubStandard.ARM64.lane_valid rfl (lane_valid rfl c.dstExtent i) hi) _
      (by change _ < 48; have := j.isLt; have := k.isLt; omega)
  have read := read64_eq_of_cells (area.base + BitVec.ofNat 64 (8 * j.val))
    (fun k => (cells _ (.inr (.inr
      (lane_member rfl c.dstExtent
        (Crypto.BlsFp2SubStandard.ARM64.lane_member rfl (lane_valid rfl c.dstExtent i) (onLane k)))))).symm)
  rw [view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read64] at read
  have indexed := congrArg (fun w => nthWord w j.val) eq
  fin_cases j <;> exact read.trans (by simpa [readWords, nthWord] using indexed)

structure Result {base : Word} (c : Call base) (out : State) : Prop where
  words : ∀ i hi, readWords out.mem (coefficient (dst c.cpu) i hi).base = value c.cpu i hi
  ethlib : (coefficients out.mem (dst c.cpu)).values =
    ethlibReference (coefficients c.cpu.mem (left c.cpu)).bytes (coefficients c.cpu.mem (right c.cpu)).bytes
  decoded : decode (coefficients out.mem (dst c.cpu)).values =
    ((decoded (coefficients c.cpu.mem (left c.cpu))).1 - (decoded (coefficients c.cpu.mem (right c.cpu))).1,
      (decoded (coefficients c.cpu.mem (left c.cpu))).2.1 - (decoded (coefficients c.cpu.mem (right c.cpu))).2.1,
      (decoded (coefficients c.cpu.mem (left c.cpu))).2.2 - (decoded (coefficients c.cpu.mem (right c.cpu))).2.2)
  canonical : (coefficients out.mem (dst c.cpu)).canonical
  running : out.status = .Running
  ret : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  status : out.readReg64 .x0 = 0#64
  preserved : RegisterFrame nativeSaved c.cpu out

private theorem verified_result {base : Word} (c : Call base) (r : Run (clipped c))
    {out : State} (state : CPUProjection (returned r.high.out) = CPUProjection out)
    (cells : SameCellsOn (scope base c.cpu).protected (returned r.high.out).mem
      (view (scope base c.cpu) out).mem) : Result c out := by
  have output := transported_words c r cells
  have running := r.state
  have platform := r.abi
  let a := coefficients c.cpu.mem (left c.cpu)
  let b := coefficients c.cpu.mem (right c.cpu)
  have ca : a.canonical := ⟨⟨c.canonicalLeft 0 false, c.canonicalLeft 0 true⟩,
    ⟨c.canonicalLeft 1 false, c.canonicalLeft 1 true⟩, ⟨c.canonicalLeft 2 false, c.canonicalLeft 2 true⟩⟩
  have cb : b.canonical := ⟨⟨c.canonicalRight 0 false, c.canonicalRight 0 true⟩,
    ⟨c.canonicalRight 1 false, c.canonicalRight 1 true⟩, ⟨c.canonicalRight 2 false, c.canonicalRight 2 true⟩⟩
  have arithmetic : coefficients out.mem (dst c.cpu) = Crypto.BlsFp6Sub.subtractCoefficients a b := by
    unfold coefficients Crypto.BlsFp6Sub.subtractCoefficients Crypto.BlsFp2Sub.subtractCoefficients a b
    rw [output 0 false, output 0 true, output 1 false, output 1 true, output 2 false, output 2 true]
    rfl
  have agree : (coefficients out.mem (dst c.cpu)).values = ethlibReference a.bytes b.bytes := by
    rw [arithmetic, ethlib_agreement a b ca cb]
    exact Crypto.BlsFp6Sub.coefficients_reference a b ca cb
  refine ⟨output, agree, ?_, output_canonical ca cb agree, ?_, ?_, ?_, ?_, ?_⟩
  · rw [agree]
    exact decoded_ethlib_agreement a b ca cb
  · exact (congrArg State.status state).symm.trans running.1
  · exact (congrArg State.pc state).symm.trans running.2.1
  · exact (congrArg State.sp state).symm.trans running.2.2.1
  · exact (congrArg (fun s => s.readReg64 .x0) state).symm.trans running.2.2.2
  · exact ⟨fun g held => (congrArg (fun s => s.readReg64 (.gpr g)) state).symm.trans (platform.regs g held),
      (congrArg State.vregs state).symm.trans platform.vectors,
      (congrArg State.fpsr state).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 state).symm.trans platform.threadPointer⟩

theorem ambient_result {base : Word} (c : Call base) (env : c.Environment) :
    ∃ r : Run (clipped c), ∃ serial out,
      LinkedExecution (program base) c.cpu r.trace serial ∧
      LinkedSchedule (program base) env 0 c.cpu r.trace out ∧ Result c out ∧
      (∀ p, ¬ (scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, (scope base c.cpu).protected p → ¬ (scope base c.cpu).exclusive p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ r.trace, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨r, serial, out, actual, schedule, cpu, cells, frame, scheduledFrame, access⟩ := ambient_path c env
  exact ⟨r, serial, out, actual, schedule, verified_result c r cpu cells, frame, scheduledFrame, access⟩

end Crypto.BlsFp6SubStandard.ARM64

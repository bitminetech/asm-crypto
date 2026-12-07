import Proofs.BlsFp2Sqrt.RISCVRootLoop
import Proofs.BlsFp2Sqrt.ARMOutputValue

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded run_append run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp2Sqrt (mask)
open Crypto.BlsFp2Sqrt.ARM64 (written written_canRead written_canWrite written_source
  sourceWordAddress outputWordAddress OutputRights selectedValue written_coefficients)

/-- View the current buffers through the architecture-independent memory lemmas for the
    same interleaved two-coefficient store. RV64 instruction execution stays in `rootIteration`. -/
def outputView (s : CPU) (swap : Bool) : Arm64.State :=
  (({ (default : Arm64.State) with mem := s.mem, pstate := { Arm64.PState.zero with z := swap } }).writeReg64
    .x13 (s.reg 11)).writeReg64 .x14 (s.reg 12)

@[simp] theorem output_view_mem (s : CPU) (swap : Bool) : (outputView s swap).mem = s.mem := rfl
@[simp] theorem output_view_swap (s : CPU) (swap : Bool) : (outputView s swap).pstate.z = swap := rfl
@[simp] theorem output_view_input (s : CPU) (swap : Bool) : (outputView s swap).readReg64 .x13 = s.reg 11 := by
  simp [outputView, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
@[simp] theorem output_view_output (s : CPU) (swap : Bool) : (outputView s swap).readReg64 .x14 = s.reg 12 := by
  simp [outputView, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]

structure RootRights (s : CPU) : Prop where
  src : (⟨s.reg 11, 96⟩ : Region).Valid
  dst : (⟨s.reg 12, 96⟩ : Region).Valid
  apart : (⟨s.reg 12, 96⟩ : Region).Disjoint ⟨s.reg 11, 96⟩
  read : ∀ off, off % 8 = 0 → off+8 ≤ 96 →
    (Access.read (s.reg 11+BitVec.ofNat 64 off) .double).permitted s.mem = true
  write : ∀ off, off % 8 = 0 → off+8 ≤ 96 →
    (Access.write (s.reg 12+BitVec.ofNat 64 off) .double).permitted s.mem = true

theorem memory_rights {s : CPU} (rights : RootRights s) (swap : Bool) :
    OutputRights (outputView s swap) := by
  constructor
  · simpa only [ARM64.sourceArea, output_view_input] using rights.src
  · simpa only [ARM64.destinationArea, output_view_output] using rights.dst
  · simpa only [ARM64.sourceArea, ARM64.destinationArea, output_view_input, output_view_output] using rights.apart
  · intro b i
    simp only [sourceWordAddress, ARM64.sourceArea, output_view_input, output_view_swap, output_view_mem]
    have fit : 8 * Fin.val i + (if swap == b then 0 else 48) + 8 ≤ 96 := by
      have := i.isLt
      split <;> omega
    have aligned : (8 * Fin.val i + (if swap == b then 0 else 48)) % 8 = 0 := by split <;> omega
    have safe := rights.read _ aligned fit
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at safe
    exact safe.2
  · intro b i
    simp only [outputWordAddress, ARM64.destinationArea, output_view_output, output_view_mem]
    have fit : 8 * Fin.val i + (if b then 48 else 0) + 8 ≤ 96 := by
      have := i.isLt
      split <;> omega
    have aligned : (8 * Fin.val i + (if b then 48 else 0)) % 8 = 0 := by split <;> omega
    have safe := rights.write _ aligned fit
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at safe
    exact safe.2

def rootMany (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => rootIteration (rootMany s n)

def rootSchedule (pc src dst : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => rootSchedule pc src dst n ++
      rootEvents pc (src+BitVec.ofNat 64 (8 * n)) (dst+BitVec.ofNat 64 (8 * n))

structure RootMany (s t : CPU) (swap : Bool) (n : Nat) : Prop where
  memory : t.mem = written (outputView s swap) n
  src : t.reg 11 = s.reg 11 + BitVec.ofNat 64 (8 * n)
  dst : t.reg 12 = s.reg 12 + BitVec.ofNat 64 (8 * n)
  tag : t.reg 8 = mask swap
  count : t.reg 13 = BitVec.ofNat 64 (6-n)
  pc : t.pc = if n = 6 then s.pc+26#64 else s.pc

set_option maxRecDepth 18000 in
theorem root_many (s : CPU) (swap : Bool) (oldMask : s.reg 8 = mask swap) (count : s.reg 13 = 6#64)
    (rights : RootRights s) (n : Nat) (small : n ≤ 6) : RootMany s (rootMany s n) swap n := by
  induction n with
  | zero => exact ⟨rfl, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, oldMask, count, rfl⟩
  | succ n ih =>
    let t := rootMany s n
    have prev := ih (by omega)
    have before : t.reg 13 = BitVec.ofNat 64 ((6-(n+1))+1) := by
      have same : (6-n) = (6-(n+1))+1 := by omega
      rw [show t.reg 13 = _ from prev.count, same]
    have step := root_iteration t swap prev.tag (n := 6-(n+1)) (by omega) before
    change RootMany s (rootIteration t) swap (n+1)
    refine ⟨?_, ?_, ?_, step.mask.trans prev.tag, step.count, ?_⟩
    · have addresses (b : Bool) :
          sourceWordAddress (outputView s swap) b n =
            s.reg 11+BitVec.ofNat 64 (8 * n) + (if swap == b then 0#64 else 48#64) := by
        unfold sourceWordAddress
        rw [ARM64.sourceArea]
        simp only [output_view_input, output_view_swap]
        cases swap <;> cases b <;> simp [BitVec.ofNat_add, BitVec.add_assoc]
      have dests (b : Bool) :
          outputWordAddress (outputView s swap) b n =
            s.reg 12+BitVec.ofNat 64 (8 * n) + (if b then 48#64 else 0#64) := by
        unfold outputWordAddress
        rw [ARM64.destinationArea]
        simp only [output_view_output]
        cases b <;> simp [BitVec.ofNat_add, BitVec.add_assoc]
      have wordLow := written_source (memory_rights rights swap) n (by omega) false ⟨n, by omega⟩
      have wordHigh := written_source (memory_rights rights swap) n (by omega) true ⟨n, by omega⟩
      rw [step.memory, rootWrite, prev.memory, prev.dst, prev.src, written, dests, dests]
      rw [addresses false] at wordLow
      rw [addresses true] at wordHigh
      rw [addresses false, addresses true]
      cases swap <;> simp only [Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, if_true, if_false, BitVec.add_zero, output_view_mem] at wordLow wordHigh ⊢ <;>
        rw [wordLow, wordHigh]
    · rw [step.src, prev.src, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [step.dst, prev.dst, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [step.pc, prev.pc, if_neg (by omega : n ≠ 6)]
      by_cases h : n+1 = 6
      · rw [if_pos h, if_pos (by omega : 6 - (n+1) = 0)]
      · rw [if_neg h, if_neg (by omega : 6 - (n+1) ≠ 0)]

theorem root_permissions {s t : CPU} {swap : Bool} {n : Nat} (rights : RootRights s)
    (r : RootMany s t swap n) (room : n < 6) : RootGrant t := by
  constructor
  · intro reg available off aligned fits
    obtain rfl := List.mem_singleton.mp available
    rw [r.src, BitVec.add_assoc, ← BitVec.ofNat_add]
    have grant := rights.read (8 * n+off) (by omega) (by omega)
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at grant ⊢
    exact ⟨grant.1, r.memory.symm ▸ written_canRead (outputView s swap) n _ grant.2⟩
  · intro reg available off aligned fits
    obtain rfl := List.mem_singleton.mp available
    rw [r.dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    have grant := rights.write (8 * n+off) (by omega) (by omega)
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at grant ⊢
    exact ⟨grant.1, r.memory.symm ▸ ((written_canWrite (outputView s swap) n _).trans grant.2)⟩

theorem root_many_linked {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (swap : Bool)
    (oldMask : s.reg 8 = mask swap) (count : s.reg 13 = 6#64) (rights : RootRights s) (pc : s.pc = base+298#64)
    (n : Nat) (small : n ≤ 6) :
    Replay riscvInstructions base s (rootSchedule s.pc (s.reg 11) (s.reg 12) n) (rootMany s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let t := rootMany s n
    have front := ih (by omega)
    have progress := root_many s swap oldMask count rights n (by omega)
    have anchored : t.pc = s.pc := progress.pc.trans (if_neg (by omega))
    have step := root_replay c (ctx.advance front) (root_permissions rights progress (by omega)) (anchored.trans pc)
    rw [anchored, progress.src, progress.dst] at step
    exact append_replays front step

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem root_keeps (s : CPU) (n : Nat) (r : Reg)
    (retained : ∀ op ∈ rootPacket, op.registerTarget ≠ some r) : (rootMany s n).reg r = s.reg r := by
  have step (t : CPU) : (rootIteration t).reg r = t.reg r := by
    have keep : (runDecoded rootPacket t).reg r = t.reg r := run_keeps_register rootPacket t r retained
    rw [rootPacket, run_append] at keep
    exact keep
  induction n with
  | zero => rfl
  | succ _ ih => exact (step _).trans ih

end Crypto.BlsFp2Sqrt.RISCV64

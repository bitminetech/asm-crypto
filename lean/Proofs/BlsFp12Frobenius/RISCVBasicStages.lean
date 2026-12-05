import Proofs.BlsFp12Frobenius.RISCVContext
import Proofs.BlsFp12Frobenius.RISCVControls

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Reg Addr Access reg_put reg_advance)
open Crypto.Poly1305.RISCV64 (CodeGrants callerEnter frameSlotAddress savedOffset savedBase reloadSlot)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot frameSlot frameSlot_index)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_read caller_region_write caller_region_contains_offset read8_of_cell)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copyLoop)
open Crypto.Keccak256 (byteLength)

theorem local_fragment {base : Addr} (c : Invocation base) {s : CPU} {past}
    (earlier : Path base c.cpu past s) {off : Nat} {ops : List Op}
    (check : checkFragment riscvInstructions off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (data : DataGrants ops s) : Path base s (observations ops s) (run ops s) := by
  have image := earlier.images c
  have prepared : CodeGrants riscvInstructions base s := by
    refine ⟨c.even .wrapper, (allPerm_true_iff _ _ _ _).mpr ?_⟩
    intro i h
    exact (allPerm_true_iff _ _ _ _).mp (image.execute .wrapper) i (by change i < byteLength riscvInstructions + 2; omega)
  simpa only [List.append_nil] using Path.localStep
    (fragment_replay check pc (image.loaded .wrapper) prepared data) (.nil _)

theorem read16_of_cells (m n : Arm64.Memory) (p : Addr)
    (h : ∀ i < 2, m.cells (p + BitVec.ofNat 64 i) = n.cells (p + BitVec.ofNat 64 i)) :
    m.read16 p = n.read16 p := by
  unfold Arm64.Memory.read16
  rw [read8_of_cell _ (h 0 (by decide)), read8_of_cell _ (h 1 (by decide))]

theorem Path.index {base : Addr} (c : Invocation base) {s : CPU} {prior}
    (earlier : Path base c.cpu prior s) (i : Fin 6) : IndexContents base s i := by
  refine ⟨?_, ?_⟩
  · rw [← (c.offsets i).offset]
    apply read16_of_cells
    intro j h
    apply earlier.table_cells c .positions
    rw [positionAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.tableValid .positions) _ (by
      change 4 * (i : Nat) + j < 24
      have := i.isLt
      omega)
  · rw [← (c.offsets i).degree]
    apply read16_of_cells
    intro j h
    apply earlier.table_cells c .positions
    rw [positionAddr, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.tableValid .positions) _ (by
      change 4 * (i : Nat) + (2 + j) < 24
      have := i.isLt
      omega)

private theorem index_scale (i : Fin 6) : BitVec.ofNat 64 i.val <<< 2 = BitVec.ofNat 64 (4 * (i : Nat)) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem address_grants {base : Addr} (c : Invocation base) {s : CPU} {prior}
    (i : Fin 6) (p : Pointers base c.cpu s i.val) (pc : s.pc = base + 42#64)
    (earlier : Path base c.cpu prior s) : DataGrants addresses s := by
  have tableAligned : (positions base).toNat % 2 = 0 :=
    aligned_offset (by decide : 2 ∣ 2^64) (c.even .wrapper) (by decide : 25568 % 2 = 0)
  have h1 : (positionAddr base i).toNat % 2 = 0 :=
    aligned_offset (by decide : 2 ∣ 2^64) tableAligned (by omega)
  have h2 : (positionAddr base i + 2#64).toNat % 2 = 0 :=
    aligned_offset (by decide : 2 ∣ 2^64) h1 rfl
  have left : s.mem.canRead (positionAddr base i) 2 = true := by
    apply earlier.keeps_read
    exact caller_region_read _ _ (c.tableValid .positions) (c.tableRead .positions) _ _ (by
      change 4 * (i : Nat) + 2 ≤ 24; have := i.isLt; omega)
  have right : s.mem.canRead (positionAddr base i + 2#64) 2 = true := by
    apply earlier.keeps_read
    rw [positionAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ (c.tableValid .positions) (c.tableRead .positions) _ _ (by
      change 4 * (i : Nat) + 2 + 2 ≤ 24; have := i.isLt; omega)
  unfold positionAddr positions at h1 h2 left right
  have location : 42#64 + (0x6000#64 + 950#64) = BitVec.ofInt 64 riscvPositionsDelta := by decide +kernel
  simp only [BitVec.add_assoc] at left right h1 h2
  have even : base.toNat % 2 = 0 := c.even .wrapper
  simp (config := {decide := true}) [addresses, scalarOp, DataGrants, Op.accesses, Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Observation.permitted, reg_put, reg_advance, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance,
    pc, location, p.count, index_scale, BitVec.add_assoc,  h1, h2, left, right]
  exact ⟨⟨by omega, left⟩, by omega, right⟩

set_option maxRecDepth 14000 in
theorem copy_grants (s : CPU)
    (read : (Access.read (source s) .double).permitted s.mem = true)
    (write : (Access.write (target s) .double).permitted s.mem = true) :
    DataGrants copy s := by
  simp (config := {decide := true}) [copy, copyLoop, scalarOp, DataGrants, Op.accesses, Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Observation.permitted, source, target, read, write]
  exact ⟨read, write⟩

theorem pure_grants (s : CPU) :
    DataGrants copySetup s ∧ DataGrants readyNegate s ∧ DataGrants [callNegate] s ∧
    DataGrants readyMultiply s ∧ DataGrants [callMultiply] s ∧ DataGrants count s := by
  refine ⟨no_data _ _ ?_, no_data _ _ ?_, no_data _ _ ?_, no_data _ _ ?_, no_data _ _ ?_, no_data _ _ ?_⟩ <;>
    intro i h t <;> simp only [copySetup, readyNegate, readyMultiply, count, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl <;> rfl
  · subst i; rfl
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · subst i; rfl
  · rcases h with rfl | rfl | rfl <;> rfl

end Crypto.BlsFp12Frobenius.RISCV64

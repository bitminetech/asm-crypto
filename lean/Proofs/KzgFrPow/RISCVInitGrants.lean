import Proofs.KzgFrPow.RISCVPowerEnter

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (aligned_add)

def originalAccumulator (s : CPU) := regionSlice (totalStack s) 80 32
def originalCopy (s : CPU) := regionSlice (totalStack s) 112 32

theorem accumulator_range {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    originalAccumulator c.cpu = ⟨(powerFrame c.cpu).reg 2#5, 32⟩ := by
  unfold originalAccumulator totalStack
  rw [stackRegion_slice _ _ _ _ (by decide), power_frame_sp c.cpu]

theorem copy_range {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : originalCopy c.cpu = copyArea (powerFrame c.cpu) := by
  unfold originalCopy totalStack copyArea copyAddress
  rw [stackRegion_slice _ _ _ _ (by decide), power_frame_sp c.cpu]
  congr 1
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.acc_valid {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : (originalAccumulator c.cpu).Valid :=
  regionSlice_valid _ 80 32 c.stack_extent (by change 112 ≤ 256; decide)

theorem Invocation.copy_valid {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : (originalCopy c.cpu).Valid :=
  regionSlice_valid _ 112 32 c.stack_extent (by change 144 ≤ 256; decide)

theorem Invocation.acc_inside {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Addr)
    (held : (originalAccumulator c.cpu).Contains p) : (totalStack c.cpu).Contains p :=
  regionSlice_inside _ 80 32 c.stack_extent (by change 112 ≤ 256; decide) p held

theorem Invocation.copy_inside {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Addr)
    (held : (originalCopy c.cpu).Contains p) : (totalStack c.cpu).Contains p :=
  regionSlice_inside _ 112 32 c.stack_extent (by change 144 ≤ 256; decide) p held

theorem Invocation.local_stack_aligned {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    ((powerFrame c.cpu).reg 2#5).toNat % 8 = 0 := by
  rw [power_frame_sp c.cpu, BitVec.toNat_sub]
  have original := c.stackAligned
  change (2 ^ 64 - 176 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
  omega

theorem Invocation.initial_grants {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    InitialGrants base (powerFrame c.cpu) := by
  have framedPath := c.enter_frames
  obtain ⟨_, src, _⟩ := power_frame_register c.cpu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [src]
    exact framedPath.keeps_access _ (read_access c.cpu.mem (sourceArea c.cpu) c.sourceExtent c.sourceAligned c.sourceRead
      (8 * i.val) (by omega) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega))
  · intro i
    have align : (copyArea (powerFrame c.cpu)).base.toNat % 8 = 0 :=
      aligned_add _ 32#64 c.local_stack_aligned (by decide)
    have read := write_access c.cpu.mem (originalCopy c.cpu) c.copy_valid
      (copy_range c ▸ align) (fun p h => c.stackWrite p (c.copy_inside p h))
      (8 * i.val) (by omega) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
    rw [copy_range c] at read
    exact framedPath.keeps_access _ read
  · intro i
    exact framedPath.keeps_access _ (read_access c.cpu.mem (linkedOne base) c.oneExtent c.oneAligned c.oneRead
      (8 * i.val) (by omega) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega))
  · intro i
    have align : (originalAccumulator c.cpu).base.toNat % 8 = 0 := by
      rw [accumulator_range c]
      exact c.local_stack_aligned
    have write := write_access c.cpu.mem (originalAccumulator c.cpu) c.acc_valid align
      (fun p h => c.stackWrite p (c.acc_inside p h))
      (8 * i.val) (by omega) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
    rw [accumulator_range c] at write
    exact framedPath.keeps_access _ write

def readyScan (s : CPU) := initialized (powerFrame s)

theorem Invocation.scan_registers {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (readyScan c.cpu).pc = powerBase base + 0x60#64 ∧ (readyScan c.cpu).reg 19#5 = 255#64 ∧
      (readyScan c.cpu).reg 2#5 = (powerFrame c.cpu).reg 2#5 ∧
      (readyScan c.cpu).reg 9#5 = (powerFrame c.cpu).reg 10#5 ∧
      (readyScan c.cpu).reg 18#5 = (powerFrame c.cpu).reg 12#5 :=
  initialized_registers (powerFrame c.cpu) (power_frame_pc c.pc)

def enterScanEvents (s : CPU) := entryEvents s ++ setupEvents (powerFrame s)

theorem Invocation.initialize {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base c.cpu (enterScanEvents c.cpu) (readyScan c.cpu) := by
  have before := c.enter_frames
  exact before.append (initialize_path (power_frame_pc c.pc) (before.keeps_code c.code)
    (before.keeps_exec (c.code_grants .power)) c.initial_grants)

theorem Invocation.round_stack_range {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : roundStack (readyScan c.cpu) = operandSlots c.cpu := by
  have after := initialized_registers (powerFrame c.cpu) (power_frame_pc c.pc)
  change (⟨(readyScan c.cpu).reg 2#5 - 80#64, 144⟩ : Region) = operandSlots c.cpu
  rw [show (readyScan c.cpu).reg 2#5 = _ from after.2.2.1, power_frame_sp c.cpu, BitVec.sub_sub]
  unfold operandSlots totalStack regionSlice
  rw [BitVec.add_zero]
  rfl

end Crypto.Kzg.FrPow.RISCV64

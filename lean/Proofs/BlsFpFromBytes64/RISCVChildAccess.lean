import Proofs.BlsFpFromBytes64.RISCVWindows
import Proofs.BlsFpFromBytes64.RISCVMulStage

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFpMul.RISCV64.StandardCall (CallGrants poolAddress)
open Crypto.Kzg.FrMul.RISCV64 (savedStack)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

set_option maxRecDepth 12000 in
theorem original_stack_base_aligned {base : Addr} (c : Invocation base) : (stack c.cpu).base.toNat % 8 = 0 := by
  have sp : (c.cpu.reg 2).toNat % 8 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_iff_mod_eq_zero.mpr c.stackAligned))
  change (c.cpu.reg 2 - 336#64).toNat % 8 = 0
  rw [BitVec.sub_eq_add_neg]
  have literal : -(336#64) = BitVec.ofNat 64 18446744073709551280 := by decide +kernel
  rw [literal]
  exact add_aligned (off := 18446744073709551280) sp (by decide +kernel)

theorem aligned_slice {base : Addr} (c : Invocation base) (off bytes : Nat)
    (modulo : off % 8 = 0) :
    (regionSlice (stack c.cpu) off bytes).base.toNat % 8 = 0 :=
  add_aligned (original_stack_base_aligned c) modulo

theorem child_left_aligned {base : Addr} (c : Invocation base) (i : Stage) :
    (childLeft c.cpu i).base.toNat % 8 = 0 := by
  cases i
  · exact aligned_slice c 80 48 (by decide)
  · exact aligned_slice c 128 48 (by decide)
  · exact aligned_slice c 176 48 (by decide)

theorem child_right_aligned {base : Addr} (c : Invocation base) (i : Stage) :
    (childRight base c.cpu i).base.toNat % 8 = 0 := by
  cases i
  · exact c.tableAligned .radixSquared
  · exact c.tableAligned .radixCubed
  · exact aligned_slice c 80 48 (by decide)

theorem child_output_aligned {base : Addr} (c : Invocation base) (i : Stage) :
    (childOutput c.cpu i).base.toNat % 8 = 0 := by
  cases i
  · exact aligned_slice c 176 48 (by decide)
  · exact aligned_slice c 80 48 (by decide)
  · exact c.outputAligned

theorem child_left_read {base : Addr} (c : Invocation base) (i : Stage) :
    ∀ p, (childLeft c.cpu i).Contains p → c.cpu.mem.canRead p 1 = true := by
  cases i
  · exact fun p hit => c.readStack p (regionSlice_inside _ 80 48 c.stackValid (by change _ ≤ 336; decide) p hit)
  · exact fun p hit => c.readStack p (regionSlice_inside _ 128 48 c.stackValid (by change _ ≤ 336; decide) p hit)
  · exact fun p hit => c.readStack p (regionSlice_inside _ 176 48 c.stackValid (by change _ ≤ 336; decide) p hit)

theorem child_right_read {base : Addr} (c : Invocation base) (i : Stage) :
    ∀ p, (childRight base c.cpu i).Contains p → c.cpu.mem.canRead p 1 = true := by
  cases i
  · exact c.readTable .radixSquared
  · exact c.readTable .radixCubed
  · exact fun p hit => c.readStack p (regionSlice_inside _ 80 48 c.stackValid (by change _ ≤ 336; decide) p hit)

theorem child_output_write {base : Addr} (c : Invocation base) (i : Stage) :
    ∀ p, (childOutput c.cpu i).Contains p → c.cpu.mem.canWrite p 1 = true := by
  cases i
  · exact fun p hit => c.writeStack p (regionSlice_inside _ 176 48 c.stackValid (by change _ ≤ 336; decide) p hit)
  · exact fun p hit => c.writeStack p (regionSlice_inside _ 80 48 c.stackValid (by change _ ≤ 336; decide) p hit)
  · exact c.writeOutput

theorem multiply_grants {base : Addr} (c : Invocation base) {t u : CPU} {i : Stage}
    {events : List (List Access)} (r : Path c.cpu c.cpu events u) (fixed : Pointers c.cpu t)
    (call : Entered i base t u) (mul : i.callee = .mul) :
    CallGrants u := by
  obtain ⟨dst, left, right⟩ := child_pointers fixed call
  have spill : savedStack u = (childFrame c.cpu).base :=
    congrArg Region.base (child_stack_exact fixed call)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off aligned fits
    rw [left]
    exact r.keeps_grant _ (double_read_window (child_left_valid c i) (child_left_aligned c i)
      (child_left_read c i) off aligned (by rwa [child_left_size]))
  · intro off aligned fits
    rw [right]
    exact r.keeps_grant _ (double_read_window (child_right_valid c i) (child_right_aligned c i)
      (child_right_read c i) off aligned (by rwa [child_right_size]))
  · intro off aligned fits
    rw [pool_address call mul]
    exact r.keeps_grant _ (double_read_window (c.tableValid .mulModulus) (c.tableAligned .mulModulus)
      (c.readTable .mulModulus) off aligned fits)
  · intro off aligned fits
    rw [dst]
    exact r.keeps_grant _ (double_write_window (child_output_valid c i) (child_output_aligned c i)
      (child_output_write c i) off aligned (by rwa [child_output_size]))
  · intro off aligned fits
    rw [spill]
    exact r.keeps_grant _ (double_read_window (child_frame_valid c) (aligned_slice c 0 80 (by decide))
      (fun p hp => c.readStack p (child_frame_inside c p hp)) off aligned (by change _ ≤ 80; omega))
  · intro off aligned fits
    rw [spill]
    exact r.keeps_grant _ (double_write_window (child_frame_valid c) (aligned_slice c 0 80 (by decide))
      (fun p hp => c.writeStack p (child_frame_inside c p hp)) off aligned (by change _ ≤ 80; omega))

end Crypto.BlsFpFromBytes64.RISCV64

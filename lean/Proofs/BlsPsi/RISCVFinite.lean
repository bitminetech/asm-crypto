import Proofs.BlsPsi.RISCVThroughAffine
import Proofs.BlsPsi2.ZeroMemory

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

open Crypto.BlsPsi2 (atInfinity) in
def finite (c : CPU) : Bool := !(atInfinity (Crypto.BlsPsi2.readPoint c.mem (pointArea c).base))

open Crypto.BlsPsi2 (atInfinity scanWords scan_words_zero)
open Crypto.BlsPsi2.RISCV64 (reduce scan_many)

private theorem scan_initial_reads {base : Addr} (c : Invocation base) (i : Nat) (fits : i < 12) :
    (scanCPU c.cpu).mem.read64 (c.cpu.reg 10+192#64+BitVec.ofNat 64 (8 * i)) =
    c.cpu.mem.read64 (c.cpu.reg 10+192#64+BitVec.ofNat 64 (8 * i)) := by
  apply read64_eq_of_cells
  intro j
  have info := scan_entry c.cpu
  have complete := scan_many (scanCPU c.cpu) info.count 12 (by decide)
  have mem : (scannedCPU c.cpu).mem = (scanCPU c.cpu).mem := complete.mem
  rw [← mem]
  apply scanned_outside c
  intro collision
  apply c.pointStack _ ⟨?_,collision⟩
  rw [BitVec.add_assoc,BitVec.add_assoc,← show BitVec.ofNat 64 192 = 192#64 from rfl,
    ← BitVec.ofNat_add,← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.point.extent
  have := j.isLt
  change 192 + (8 * i + j.val) < 288
  omega

private theorem scan_setup_reduction {base : Addr} (c : Invocation base) (n : Nat) (fits : n ≤ 12) :
    reduce (scanCPU c.cpu) n = scanWords c.cpu.mem (c.cpu.reg 10+192#64) 0#64 n := by
  induction n with
  | zero => exact (scan_entry c.cpu).accumulator
  | succ n ih =>
    rw [reduce,scanWords,ih (by omega),(scan_entry c.cpu).src,scan_initial_reads c n (by omega)]

theorem finite_scan {base : Addr} (c : Invocation base) :
    (reduce (scanCPU c.cpu) 12 != 0) = finite c.cpu := by
  rw [scan_setup_reduction c 12 (by decide),scan_words_zero]
  have agrees := Crypto.BlsPsi2.ARM64.zero_input c.cpu.mem (c.cpu.reg 10)
  unfold finite
  by_cases zero : Crypto.BlsPsi2.ARM64.zeroInput c.cpu.mem (c.cpu.reg 10+192#64) = 0#64
  · have infinity := agrees.mp zero
    change atInfinity (Crypto.BlsPsi2.readPoint c.cpu.mem (pointArea c.cpu).base) = true at infinity
    rw [zero,infinity]
    rfl
  · have infinity : atInfinity (Crypto.BlsPsi2.readPoint c.cpu.mem (pointArea c.cpu).base) = false := by
      apply Bool.eq_false_iff.mpr
      intro isTrue
      exact zero (agrees.mpr isTrue)
    rw [infinity]
    change ((_ != 0#64) = true)
    simpa [bne_iff_ne] using zero

end Crypto.BlsPsi.RISCV64

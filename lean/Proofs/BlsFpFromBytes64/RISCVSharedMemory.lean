import Proofs.BlsFpFromBytes64.RISCVOuterFrame
import Proofs.BlsFp2Mul.ScalarMemory

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem keep_table {base : Addr} (c : Invocation base) {v : CPU} {events : List (List Access)}
    (run : Path c.cpu c.cpu events v) (table : Table) (p : Addr) (present : (tableRegion base table).Contains p) :
    v.mem.cells p = c.cpu.mem.cells p := by
  apply (run.outer_frame c.permissions).2
  rintro (out | scratch)
  · exact c.outputTable table p ⟨out, present⟩
  · exact c.stackTable table p ⟨scratch, present⟩

theorem keep_table_word {base : Addr} (c : Invocation base) {v : CPU} {events : List (List Access)}
    (run : Path c.cpu c.cpu events v) (table : Table) (off : Nat)
    (fits : off + 8 ≤ (tableRegion base table).bytes) :
    v.mem.read64 ((tableRegion base table).base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 ((tableRegion base table).base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  apply keep_table c run table
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (c.tableValid table) _ (by have := j.isLt; omega)

theorem keep_table_limbs {base : Addr} (c : Invocation base) {v : CPU} {events : List (List Access)}
    (run : Path c.cpu c.cpu events v) (table : Table) :
    readLimbs v.mem (tableRegion base table).base = readLimbs c.cpu.mem (tableRegion base table).base := by
  have room : 48 ≤ (tableRegion base table).bytes := by
    cases table
    · change 48 ≤ 56; decide
    · exact Nat.le_refl 48
    · exact Nat.le_refl 48
    · exact Nat.le_refl 48
  have word (off : Nat) (fits : off + 8 ≤ 48) := keep_table_word c run table off (by omega)
  have first := word 0 (by decide)
  simp only [BitVec.add_zero] at first
  simp only [readLimbs, first, word 8 (by decide), word 16 (by decide), word 24 (by decide),
    word 32 (by decide), word 40 (by decide)]

end Crypto.BlsFpFromBytes64.RISCV64

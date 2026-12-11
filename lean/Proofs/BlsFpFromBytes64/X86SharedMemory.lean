import Proofs.BlsFpFromBytes64.X86MulStage
import Proofs.BlsFp2Mul.ScalarMemory

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem table_readonly {base : Val} (c : Invocation profile base) (i : Table) (p : Val)
    (inTable : (tableRegion base i profile).Contains p) : ¬ c.authority.writable p := by
  intro store
  rcases c.permissions.write p store with result | scratch
  · exact c.outputTable i p ⟨result, inTable⟩
  · exact c.stackTable i p ⟨scratch, inTable⟩

theorem table_word {base : Val} (c : Invocation profile base) {v : Cpu} {events : List Event}
    (path : LinkedReplay (family profile base) c.authority c.cpu events v) (i : Table)
    (off : Nat) (fits : off + 8 ≤ (tableRegion base i profile).bytes) :
    v.mem.readSize .q ((tableRegion base i profile).base + BitVec.ofNat 64 off) =
      c.cpu.mem.readSize .q ((tableRegion base i profile).base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  let p := (tableRegion base i profile).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val
  have table : (tableRegion base i profile).Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.tableValid i) _ (by have := j.isLt; omega)
  have same := path.keeps_unwritable p (table_readonly c i p table)
  change some (none, v.mem.read p) = some (none, c.cpu.mem.read p)
  rw [same]

theorem table_words {base : Val} (c : Invocation profile base) {v : Cpu} {events : List Event}
    (path : LinkedReplay (family profile base) c.authority c.cpu events v) (i : Table) :
    readWords (byteView v.mem) (tableRegion base i profile).base = readWords (byteView c.cpu.mem) (tableRegion base i profile).base := by
  have room : 48 ≤ (tableRegion base i profile).bytes := by
    cases i
    · change 48 ≤ 56; decide
    · exact Nat.le_refl 48
    · exact Nat.le_refl 48
    · exact Nat.le_refl 48
  have read (o : Nat) (inside : o + 8 ≤ 48) := table_word c path i o (by omega)
  have first := read 0 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at first
  rw [← native_readLimbs, ← native_readLimbs]
  simp only [Crypto.BlsFpMul.X86_64.StandardCall.readLimbs, first, read 8 (by decide), read 16 (by decide),
    read 24 (by decide), read 32 (by decide), read 40 (by decide)]

end Crypto.BlsFpFromBytes64.X86_64

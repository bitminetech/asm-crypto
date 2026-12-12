import Proofs.KzgFrMul.ARMEqual

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
  (writeWords_canRead writeWords_canWrite writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.Kzg.FrMul (negInverse referenceValue)
open Crypto.Kzg.FrSub (modulus modulusWords)

theorem written_limbs (memory : Arm64.Memory) (address : BitVec 64) (words : Words) :
    readLimbs (writeLimbs memory address words) address = words := by
  have limb (i : Fin 4) :
      (writeLimbs memory address words).read64 (address + BitVec.ofNat 64 (8 * i.val)) = wordAt words i.val :=
    writeWords_word memory address (wordAt words) 4 i.val i.isLt (by decide)
  have a := limb 0
  have b := limb 1
  have c := limb 2
  have d := limb 3
  cases words
  simp [readLimbs, wordAt] at a b c d ⊢
  exact ⟨a,b,c,d⟩

theorem write_read_other (memory : Arm64.Memory) (words : Words) (dst other : Region)
    (width : dst.bytes = 32) (dv : dst.Valid) (ov : other.Valid)
    (apart : dst.Disjoint other) (off : Nat) (fits : off + 8 ≤ other.bytes) :
    (writeLimbs memory dst.base words).read64 (other.base + BitVec.ofNat 64 off) =
      memory.read64 (other.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have source : other.Contains (other.base + BitVec.ofNat 64 (off + j.val)) :=
    caller_region_contains_offset other ov _ (by have := j.isLt; omega)
  have outside : ¬dst.Contains (other.base + BitVec.ofNat 64 (off + j.val)) :=
    fun dest => apart _ ⟨dest, source⟩
  have distance := caller_outside_delta dst dv _ outside
  rw [width] at distance
  exact writeWords_outside _ _ _ 4 _ distance

theorem write_limbs_other (memory : Arm64.Memory) (words : Words) (dst other : Region)
    (width : dst.bytes = 32) (dv : dst.Valid) (ov : other.Valid)
    (apart : dst.Disjoint other) (fits : 32 ≤ other.bytes) :
    readLimbs (writeLimbs memory dst.base words) other.base = readLimbs memory other.base := by
  have same (off : Nat) (inside : off + 8 ≤ 32) :=
    write_read_other memory words dst other width dv ov apart off (inside.trans fits)
  have a := same 0 (by decide)
  change (writeLimbs memory dst.base words).read64 (other.base + 0#64) = _ at a
  rw [BitVec.add_zero] at a
  simp only [readLimbs, a, same 8 (by decide), same 16 (by decide), same 24 (by decide)]

end Crypto.Kzg.FrInverse.ARM64

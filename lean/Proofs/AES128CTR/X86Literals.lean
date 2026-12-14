import Proofs.AES128CTR.X86BitsliceCoreReplay
import Proofs.AES128CTR.X86MixRowReplay
import Proofs.AES128CTR.X86ExpandEntry
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.AES128CTR.X86_64

set_option maxRecDepth 8192

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView_read64 byteView_read DataByte)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.Poly1305.X86_64 (DataPermitted Readable Writable)

def literalRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 literalsOffset, literals.size⟩

def CtrLiteralsLoaded (base : Val) (mem : Mem) : Prop :=
  ∀ i : Fin literals.size, mem.read ((literalRegion base).base + BitVec.ofNat 64 i.val) = literals[i.val].toBitVec

structure CtrLiteralsAuthority (base : Val) (a : Authority) : Prop where
  valid : (literalRegion base).Valid
  read : ∀ p, (literalRegion base).Contains p → Readable a p
  immutable : ∀ p, (literalRegion base).Contains p → ¬a.writable p

theorem data_read_of_region (a : Authority) (r : Region) (valid : r.Valid)
    (read : ∀ p, r.Contains p → Readable a p) (off width : Nat) (fits : off + width ≤ r.bytes) :
    DataPermitted a ⟨false, r.base + BitVec.ofNat 64 off, width⟩ := by
  intro p member
  obtain ⟨j, hj, rfl⟩ := member
  change j < width at hj
  change Readable a (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact read _ (caller_region_contains_offset _ valid _ (by omega))

theorem data_write_of_region (a : Authority) (r : Region) (valid : r.Valid)
    (write : ∀ p, r.Contains p → Writable a p) (off width : Nat) (fits : off + width ≤ r.bytes) :
    DataPermitted a ⟨true, r.base + BitVec.ofNat 64 off, width⟩ := by
  intro p member
  obtain ⟨j, hj, rfl⟩ := member
  change j < width at hj
  change Writable a (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact write _ (caller_region_contains_offset _ valid _ (by omega))

private theorem loaded_word (base : Val) (mem : Mem) (loaded : CtrLiteralsLoaded base mem) (off : Nat)
    (fit : off + 8 ≤ literals.size) (word : Val)
    (bytes : ∀ j : Fin 8, word.extractLsb' (8 * j.val) 8 = literals[off + j.val]!.toBitVec) :
    mem.readSize .q (base + BitVec.ofNat 64 (literalsOffset + off)) = word := by
  rw [byteView_read64, BitVec.ofNat_add, ← BitVec.add_assoc]
  apply BitVec.eq_of_getLsbD_eq
  intro bit width
  let j : Fin 8 := ⟨bit / 8, by omega⟩
  have inside : off + j.val < literals.size := by have := j.isLt; omega
  have value := read64_byte (Crypto.X86_64.byteView mem) ((literalRegion base).base + BitVec.ofNat 64 off) j
  rw [byteView_read, BitVec.add_assoc, ← BitVec.ofNat_add, loaded ⟨off + j.val, inside⟩,
    ← getElem!_pos literals _ inside, ← bytes j] at value
  have same := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8)) value
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true, Bool.true_and] at same
  have index : 8 * j.val + bit % 8 = bit := by dsimp [j]; omega
  rwa [index] at same

theorem loaded_bitslice_direction (base : Val) (mem : Mem) (loaded : CtrLiteralsLoaded base mem)
    (inverse : Bool) :
    mem.readSize .q (bitsliceDirectionAddress base inverse) = if inverse then 1#64 else 0#64 := by
  cases inverse
  · exact loaded_word base mem loaded 152 (by decide) _ (by decide +kernel)
  · exact loaded_word base mem loaded 160 (by decide) _ (by decide +kernel)

theorem bitslice_direction_slice (base : Val) (inverse : Bool) :
    Crypto.HMACSHA256.regionSlice (literalRegion base) (if inverse then 160 else 152) 8 =
      ⟨bitsliceDirectionAddress base inverse, 8⟩ := by
  simp [Crypto.HMACSHA256.regionSlice, literalRegion, bitsliceDirectionAddress, BitVec.ofNat_add, BitVec.add_assoc]

theorem loaded_bitslice_literals (base : Val) (mem : Mem) (loaded : CtrLiteralsLoaded base mem) :
    BitsliceLiterals base mem := by
  constructor
  · intro i
    have octets (j : Fin 8) : (swapMask i).extractLsb' (8 * j.val) 8 =
        literals[(48 + 8 * i.val) + j.val]!.toBitVec := by revert i j; decide +kernel
    rw [bitMaskOffset, Nat.add_assoc]
    exact loaded_word base mem loaded _ (by have := i.isLt; change 48 + 8 * i.val + 8 ≤ 168; omega) _ octets
  · intro i
    have octets (j : Fin 8) : (byteSwapAt i).mask.extractLsb' (8 * j.val) 8 =
        literals[(72 + 8 * (i.val / 4)) + j.val]!.toBitVec := by revert i j; decide +kernel
    rw [byteMaskOffset, Nat.add_assoc]
    exact loaded_word base mem loaded _ (by have := i.isLt; change 72 + 8 * (i.val / 4) + 8 ≤ 168; omega) _ octets

theorem loaded_rows_literals (base : Val) (mem : Mem) (loaded : CtrLiteralsLoaded base mem) :
    ShiftRowsLiterals base mem := by
  refine ⟨loaded_word base mem loaded 96 (by decide) _ (by decide +kernel), ?_⟩
  intro i
  have octets (j : Fin 8) : (shiftRowLiteral i).extractLsb' (8 * j.val) 8 =
      literals[8 * i.val + j.val]!.toBitVec := by revert i j; decide +kernel
  exact loaded_word base mem loaded _ (by have := i.isLt; change 8 * i.val + 8 ≤ 168; omega) _ octets

theorem loaded_rotation_literals (base : Val) (mem : Mem) (loaded : CtrLiteralsLoaded base mem) :
    RotationLiterals base mem :=
  ⟨loaded_word base mem loaded 104 (by decide) _ (by decide +kernel),
    loaded_word base mem loaded 112 (by decide) _ (by decide +kernel),
    loaded_word base mem loaded 120 (by decide) _ (by decide +kernel),
    loaded_word base mem loaded 128 (by decide) _ (by decide +kernel)⟩

theorem round_constant_offset : roundConstantOffset = literalsOffset + 136 := by decide +kernel

theorem loaded_round_constant (base : Val) (mem : Mem) (loaded : CtrLiteralsLoaded base mem) (i : Fin 10) :
    UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 roundConstantOffset + BitVec.ofNat 64 i.val)) =
      Nat.repeat EthLib.Cryptography.Aes.xtimes i.val 1 := by
  have octet : literals[136 + i.val]!.toBitVec = (Nat.repeat EthLib.Cryptography.Aes.xtimes i.val 1).toBitVec := by
    revert i
    decide +kernel
  have fit : 136 + i.val < literals.size := by have := i.isLt; change _ < 168; omega
  have p : base + BitVec.ofNat 64 roundConstantOffset + BitVec.ofNat 64 i.val =
      (literalRegion base).base + BitVec.ofNat 64 (136 + i.val) := by
    simp only [literalRegion, round_constant_offset, BitVec.ofNat_add, BitVec.add_assoc]
  rw [p, loaded ⟨_, fit⟩, ← getElem!_pos literals _ fit, octet, UInt8.ofBitVec_toBitVec]

theorem CtrLiteralsAuthority.permitted {base : Val} {a : Authority} (right : CtrLiteralsAuthority base a)
    (off width : Nat) (low : literalsOffset ≤ off) (inside : off + width ≤ literalsOffset + literals.size) :
    DataPermitted a ⟨false, base + BitVec.ofNat 64 off, width⟩ := by
  have addr : base + BitVec.ofNat 64 off = (literalRegion base).base + BitVec.ofNat 64 (off - literalsOffset) := by
    unfold literalRegion
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le low]
  rw [addr]
  exact data_read_of_region a _ right.valid right.read _ _ (by change off - literalsOffset + width ≤ literals.size; omega)

theorem CtrLiteralsAuthority.bitslice_direction {base : Val} {a : Authority}
    (right : CtrLiteralsAuthority base a) (inverse : Bool) :
    DataPermitted a ⟨false, bitsliceDirectionAddress base inverse, 8⟩ := by
  let off : Nat := if inverse then 160 else 152
  have fit : literalsOffset + off + 8 ≤ literalsOffset + literals.size := by
    change _ ≤ literalsOffset + 168
    cases inverse <;> simp [off]
  exact right.permitted (literalsOffset + off) 8 (by omega) fit

theorem CtrLiteralsAuthority.unwritable {base : Val} {a : Authority} (right : CtrLiteralsAuthority base a)
    (off width : Nat) (low : literalsOffset ≤ off) (inside : off + width ≤ literalsOffset + literals.size)
    (p : Val) (belongs : DataByte ⟨false, base + BitVec.ofNat 64 off, width⟩ p) : ¬a.writable p := by
  obtain ⟨j, hj, rfl⟩ := belongs
  change j < width at hj
  have address : base + BitVec.ofNat 64 off + BitVec.ofNat 64 j =
      (literalRegion base).base + BitVec.ofNat 64 (off + j - literalsOffset) := by
    unfold literalRegion
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      Nat.add_sub_of_le (by omega : literalsOffset ≤ off + j)]
  rw [address]
  exact right.immutable _ (caller_region_contains_offset _ right.valid _ (by change _ < literals.size; omega))

theorem CtrLiteralsAuthority.transpose {base : Val} {a : Authority} (right : CtrLiteralsAuthority base a) :
    TransposePermissions base a := by
  constructor
  · intro i
    apply right.permitted
    · unfold bitMaskOffset; omega
    · have := i.isLt; change literalsOffset + 48 + 8 * i.val + 8 ≤ literalsOffset + 168; omega
  · intro i
    apply right.permitted
    · unfold byteMaskOffset; omega
    · have := i.isLt; change literalsOffset + 72 + 8 * (i.val / 4) + 8 ≤ literalsOffset + 168; omega

theorem CtrLiteralsAuthority.bit_immutable {base : Val} {a : Authority} (right : CtrLiteralsAuthority base a)
    (i : Fin 3) (p : Val) (h : DataByte ⟨false, base + BitVec.ofNat 64 (bitMaskOffset i), 8⟩ p) :
    ¬a.writable p :=
  right.unwritable _ 8 (by unfold bitMaskOffset; omega)
    (by have := i.isLt; change literalsOffset + 48 + 8 * i.val + 8 ≤ literalsOffset + 168; omega) p h

theorem CtrLiteralsAuthority.byte_immutable {base : Val} {a : Authority} (right : CtrLiteralsAuthority base a)
    (i : Fin 12) (p : Val) (h : DataByte ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩ p) :
    ¬a.writable p :=
  right.unwritable _ 8 (by unfold byteMaskOffset; omega)
    (by have := i.isLt; change literalsOffset + 72 + 8 * (i.val / 4) + 8 ≤ literalsOffset + 168; omega) p h

theorem CtrLiteralsAuthority.mix {base : Val} {a : Authority} (right : CtrLiteralsAuthority base a) :
    MixLiteralPermissions base a := by
  intro off low bounded
  exact right.permitted off 8 low (by change _ ≤ literalsOffset + 168; omega)

theorem CtrNativeRun.keeps_literals {base : Val} {a : Authority} {s out : Cpu} {events : List Crypto.X86_64.Event}
    (run : CtrNativeRun base a s events out) (access : CtrLiteralsAuthority base a) (loaded : CtrLiteralsLoaded base s.mem) :
    CtrLiteralsLoaded base out.mem := by
  intro i
  rw [run.keeps_unwritable _ (access.immutable _ (caller_region_contains_offset _ access.valid _ i.isLt))]
  exact loaded i

end Crypto.AES128CTR.X86_64

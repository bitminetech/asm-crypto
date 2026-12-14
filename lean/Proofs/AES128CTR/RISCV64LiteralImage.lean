import Proofs.AES128CTR.RISCV64EncryptControl
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Access Width)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.HMACSHA256 (regionSlice)

def literalAddress (base : BitVec 64) (i : Fin 30) : BitVec 64 :=
  base + BitVec.ofNat 64 literalsOffset + BitVec.ofNat 64 i.val

def constantRegion (base : BitVec 64) : Region := ⟨base + BitVec.ofNat 64 literalsOffset, 30⟩

structure CtrLiteralBytes (base : BitVec 64) (mem : Arm64.Memory) : Prop where
  bytes : ∀ i : Fin 30, mem.read8 (literalAddress base i) = literals[i.val].toBitVec

theorem CtrLiteralBytes.transfer {base : BitVec 64} {m n : Arm64.Memory}
    (loaded : CtrLiteralBytes base m)
    (same : ∀ i : Fin 30, n.cells (literalAddress base i) = m.cells (literalAddress base i)) :
    CtrLiteralBytes base n :=
  ⟨fun i => (Crypto.ARM64.Imported.read8_of_cell _ (same i)).trans (loaded.bytes i)⟩

structure CtrLiteralsLoaded (base : BitVec 64) (mem : Arm64.Memory) : Prop where
  bytes : ∀ i : Fin 30, mem.read8 (literalAddress base i) = literals[i.val].toBitVec
  immutable : ∀ i : Fin 30, ((mem.perm (literalAddress base i)).w && !(mem.perm (literalAddress base i)).x) = false

theorem CtrLiteralsLoaded.literalBytes {base : BitVec 64} {mem : Arm64.Memory}
    (loaded : CtrLiteralsLoaded base mem) : CtrLiteralBytes base mem := ⟨loaded.bytes⟩

theorem CtrLiteralsLoaded.transfer {base : BitVec 64} {m n : Arm64.Memory}
    (loaded : CtrLiteralsLoaded base m)
    (same : ∀ i : Fin 30, n.cells (literalAddress base i) = m.cells (literalAddress base i)) :
    CtrLiteralsLoaded base n := by
  constructor
  · intro i
    exact (Crypto.ARM64.Imported.read8_of_cell _ (same i)).trans (loaded.bytes i)
  · intro i
    unfold Arm64.Memory.perm
    rw [same]
    exact loaded.immutable i

theorem bitslice_direction_slice (base : BitVec 64) (inverse : Bool) :
    regionSlice (constantRegion base) (if inverse then 22 else 14) 8 =
      ⟨bitsliceDirectionAddress base inverse, 8⟩ := by
  simp [regionSlice, constantRegion, bitsliceDirectionAddress, BitVec.ofNat_add, BitVec.add_assoc]

theorem bitslice_direction_byte (base : BitVec 64) (inverse : Bool) (valid : (constantRegion base).Valid)
    (i : Fin 8) : (constantRegion base).Contains
      (bitsliceDirectionAddress base inverse + BitVec.ofNat 64 i.val) := by
  have fit : (if inverse then 22 else 14) + i.val < (constantRegion base).bytes := by
    change _ < 30
    split <;> have := i.isLt <;> omega
  simpa only [constantRegion, bitsliceDirectionAddress, BitVec.ofNat_add, BitVec.add_assoc] using
    Crypto.ARM64.Imported.caller_region_contains_offset (constantRegion base) valid _ fit

theorem bitslice_direction_permitted (base : BitVec 64) (s : CPU)
    (valid : (constantRegion base).Valid) (aligned : (constantRegion base).base.toNat % 8 = 2)
    (readable : ∀ p, (constantRegion base).Contains p → s.mem.canRead p 1 = true) (inverse : Bool) :
    (Access.read (bitsliceDirectionAddress base inverse) .double).permitted s.mem = true := by
  let off := if inverse then 22 else 14
  have fits : off + 8 ≤ (constantRegion base).bytes := by change off + 8 ≤ 30; cases inverse <;> decide
  have addr : (constantRegion base).base + BitVec.ofNat 64 off = bitsliceDirectionAddress base inverse := by
    simp [constantRegion, bitsliceDirectionAddress, off, BitVec.ofNat_add, BitVec.add_assoc]
  have align : ((constantRegion base).base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    cases inverse <;> dsimp [off] <;> omega
  rw [← addr]
  simpa only [Access.permitted, Width.bytes, align, beq_self_eq_true, Bool.true_and] using
    Crypto.ARM64.Imported.caller_region_read s.mem _ valid readable off 8 fits

private theorem direction_octets (inverse : Bool) (i : Fin 8) :
    ((if inverse then 1#64 else 0#64) : BitVec 64).extractLsb' (8 * i.val) 8 =
      (literals[(if inverse then 22 else 14) + i.val]'(by change _ < 30; split <;> have := i.isLt <;> omega)).toBitVec := by
  revert inverse i
  decide +kernel

theorem loaded_bitslice_direction_of_bytes (base : BitVec 64) (mem : Arm64.Memory)
    (loaded : CtrLiteralBytes base mem) (inverse : Bool) :
    mem.read64 (bitsliceDirectionAddress base inverse) = if inverse then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 8 := ⟨j / 8, by omega⟩
  have fit : (if inverse then 22 else 14) + i.val < 30 := by split <;> have := i.isLt <;> omega
  have octet := loaded.bytes ⟨_, fit⟩
  have address : literalAddress base ⟨_, fit⟩ =
      bitsliceDirectionAddress base inverse + BitVec.ofNat 64 i.val := by
    simp [literalAddress, bitsliceDirectionAddress, BitVec.ofNat_add, BitVec.add_assoc]
  rw [address, ← read64_byte, ← direction_octets] at octet
  have bit := congrArg (fun octet : BitVec 8 => octet.getLsbD (j % 8)) octet
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 8), decide_true,
    Bool.true_and] at bit
  have position : 8 * i.val + j % 8 = j := by dsimp [i]; omega
  rwa [position] at bit

theorem loaded_bitslice_direction (base : BitVec 64) (mem : Arm64.Memory)
    (loaded : CtrLiteralsLoaded base mem) (inverse : Bool) :
    mem.read64 (bitsliceDirectionAddress base inverse) = if inverse then 1#64 else 0#64 :=
  loaded_bitslice_direction_of_bytes base mem loaded.literalBytes inverse

end Crypto.AES128CTR.RISCV64

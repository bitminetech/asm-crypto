import Proofs.AES128CTR.RISCV64LiteralImage
import Proofs.AES128CTR.RISCV64RawLoop
import Proofs.AES128CTR.RISCV64Linked

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.ARM64.Imported (read8_of_cell)

theorem CtrNativeRun.keeps_literals {base : BitVec 64} {s t : CPU} {events : List (List Crypto.RISCV64.Access)}
    (run : CtrNativeRun base s events t) (loaded : CtrLiteralsLoaded base s.mem) :
    CtrLiteralsLoaded base t.mem := by
  induction run with
  | nil => exact loaded
  | @step s t r op events _ allowed _ ih =>
    apply ih
    constructor
    · intro i
      exact (read8_of_cell _ (op.protected_cell s _ allowed (loaded.immutable i))).trans (loaded.bytes i)
    · intro i
      simpa only [op.permissions] using loaded.immutable i

theorem loaded_round_constant_of_bytes (base : BitVec 64) (mem : Arm64.Memory) (loaded : CtrLiteralBytes base mem) (i : Fin 10) :
    UInt8.ofBitVec (mem.read8 (literalAddress base ⟨i.val, lt_trans i.isLt (by decide)⟩)) = Nat.repeat EthLib.Cryptography.Aes.xtimes i.val 1 := by
  have hit : i.val < literals.size := lt_trans i.isLt (by decide)
  have bound := expand_round_constants_bound i
  rw [getElem?_pos literals i.val hit, Option.map_some, Option.some.injEq] at bound
  rw [loaded.bytes, bound, UInt8.ofBitVec_toBitVec]

theorem loaded_round_constant (base : BitVec 64) (mem : Arm64.Memory) (loaded : CtrLiteralsLoaded base mem) (i : Fin 10) :
    UInt8.ofBitVec (mem.read8 (literalAddress base ⟨i.val, lt_trans i.isLt (by decide)⟩)) = Nat.repeat EthLib.Cryptography.Aes.xtimes i.val 1 :=
  loaded_round_constant_of_bytes base mem loaded.literalBytes i

theorem expansion_constants_of_bytes (base : BitVec 64) (s : CPU)
    (loaded : CtrLiteralBytes base s.mem) (table : s.reg 20#5 = base + BitVec.ofNat 64 literalsOffset)
    (outside : ∀ i : Fin 10, OutsideRawExpansion s (literalAddress base ⟨i.val, lt_trans i.isLt (by decide)⟩)) : ExpansionConstants s := by
  constructor <;> intro i <;> rw [table]
  · exact loaded_round_constant_of_bytes base s.mem loaded i
  · exact outside i

theorem expansion_constants_of_image (base : BitVec 64) (s : CPU)
    (loaded : CtrLiteralsLoaded base s.mem) (table : s.reg 20#5 = base + BitVec.ofNat 64 literalsOffset)
    (outside : ∀ i : Fin 10, OutsideRawExpansion s (literalAddress base ⟨i.val, lt_trans i.isLt (by decide)⟩)) : ExpansionConstants s :=
  expansion_constants_of_bytes base s loaded.literalBytes table outside

end Crypto.AES128CTR.RISCV64

import Proofs.AES128CTR.RISCV64Linked
import Proofs.AES128CTR.RISCV64RawLoop

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.ARM64.Imported (read8_of_cell)

def literalAddress (base : BitVec 64) (i : Fin 10) : BitVec 64 :=
  base + BitVec.ofNat 64 literalsOffset + BitVec.ofNat 64 i.val

structure CtrLiteralsLoaded (base : BitVec 64) (mem : Arm64.Memory) : Prop where
  bytes : ∀ i : Fin 10, mem.read8 (literalAddress base i) = literals[i.val].toBitVec
  immutable : ∀ i : Fin 10, ((mem.perm (literalAddress base i)).w && !(mem.perm (literalAddress base i)).x) = false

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

theorem loaded_round_constant (base : BitVec 64) (mem : Arm64.Memory) (loaded : CtrLiteralsLoaded base mem) (i : Fin 10) :
    UInt8.ofBitVec (mem.read8 (literalAddress base i)) = Nat.repeat EthLib.Cryptography.Aes.xtimes i.val 1 := by
  have hit : i.val < literals.size := i.isLt
  have bound := expand_round_constants_bound i
  rw [getElem?_pos literals i.val hit, Option.map_some, Option.some.injEq] at bound
  rw [loaded.bytes, bound, UInt8.ofBitVec_toBitVec]

theorem expansion_constants_of_image (base : BitVec 64) (s : CPU)
    (loaded : CtrLiteralsLoaded base s.mem) (table : s.reg 20#5 = base + BitVec.ofNat 64 literalsOffset)
    (outside : ∀ i : Fin 10, OutsideRawExpansion s (literalAddress base i)) : ExpansionConstants s := by
  constructor <;> intro i <;> rw [table]
  · exact loaded_round_constant base s.mem loaded i
  · exact outside i

end Crypto.AES128CTR.RISCV64

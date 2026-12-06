import Proofs.Ed25519PublicKey.RISCV64PointInit
import Proofs.Ed25519PublicKey.RISCV64PointTransfer

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.Ed25519.PublicKey (neutral)

private def neutralView : CPU :=
  ⟨0#64, Vector.replicate 32 0#64, writeWords Arm64.Memory.empty 0#64 neutralWord 16⟩

set_option maxRecDepth 8192 in
private theorem neutralModel : (pointAt neutralView 0#64).point = neutral := by decide +kernel

theorem neutralCode_reference (s : CPU) :
    (pointAt (execute neutralCode s) (s.reg 2#5)).point = neutral := by
  have equal : pointAt (execute neutralCode s) (s.reg 2#5) = pointAt neutralView 0#64 := by
    apply pointAt_words
    intro i
    rw [(neutralCode_effect s).mem]
    exact (writeWords_word _ _ _ 16 i.val i.isLt (by decide)).trans
      (writeWords_word Arm64.Memory.empty 0#64 neutralWord 16 i.val i.isLt (by decide)).symm
  exact (congrArg Crypto.Ed25519.PublicKey.PointWords.point equal).trans neutralModel

end Crypto.Ed25519.PublicKey.RISCV64

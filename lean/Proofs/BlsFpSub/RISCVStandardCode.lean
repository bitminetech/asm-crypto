import Models.BlsFpSubStandardImage
import Proofs.BlsFpSub.RISCVEffects
namespace Crypto.BlsFpSub.RISCV64.Standard
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsFpSub.RISCV64 (difference correction)
def riscvModulusOffset : Nat := Crypto.BlsFpSub.StandardImage.riscvModulusOffset - 8
def locate : List Op :=
  [.core (.core (.sub 7 0 7)), scalar (.auipc 11 0) 4,
   scalar (.addi 11 11 176) 4, scalar (.addi 29 0 0) 2]
def stores : List Op := (Crypto.BlsFpSub.RISCV64.stores.take 6) ++ [scalar (.addi 10 0 0) 2, scalar .ret 2]
abbrev FpOp := Crypto.AES128CTR.RISCV64.Op
def code : List FpOp := (difference ++ locate ++ correction ++ stores).map .core
set_option maxRecDepth 8192 in
theorem exact_code : (Crypto.BlsFpSub.StandardImage.riscvInstructions.drop 4).mapM Crypto.AES128CTR.RISCV64.decodeChunk = some code := by decide +kernel
end Crypto.BlsFpSub.RISCV64.Standard

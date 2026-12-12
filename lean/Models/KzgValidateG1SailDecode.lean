import Models.RISCV64SailDecodeAES

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Reg Addr)
open Crypto.RISCV64.SailPort (aesInstruction index)

inductive Operation
  | baseline (op : Crypto.AES128CTR.RISCV64.Op)
  | loadUnsignedHalf (dst src : Reg) (offset : Addr)
  deriving DecidableEq

def sailOperation (decoded : Nat × LeanRV64D.instruction) : Option Operation :=
  match decoded.2 with
  | .LOAD (off, r, d, true, 2) => some (.loadUnsignedHalf (index d) (index r) (off.signExtend 64))
  | _ => (aesInstruction decoded).map .baseline

def decodeChunk (raw : Array UInt8) : Option Operation :=
  if raw.size = 4 then
    let word : BitVec 32 := BitVec.ofNat 32
      (raw[0]!.toNat + 256 * raw[1]!.toNat + 65536 * raw[2]!.toNat + 16777216 * raw[3]!.toNat)
    if word &&& 0x707f = 0x5003 then
      some (.loadUnsignedHalf (word.extractLsb' 7 5) (word.extractLsb' 15 5)
        ((word.extractLsb' 20 12).signExtend 64))
    else (Crypto.AES128CTR.RISCV64.decodeChunk raw).map .baseline
  else (Crypto.AES128CTR.RISCV64.decodeChunk raw).map .baseline

end Crypto.KzgValidateG1.RISCV64

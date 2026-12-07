import Models.SHA512BlocksImage
import Models.SHA512SeedImage
import Proofs.Poly1305.RISCV64Init

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (.core (.scalar ⟨op, width⟩))

def roundWords : List Op := [
  scalar (.load .double 5 24 0x0#64) 4,
  scalar (.load .double 6 25 0x0#64) 4,
  scalar (.addi 24 24 0x8#64) 2,
  scalar (.addi 25 25 0x8#64) 2,
  scalar (.add 23 23 5) 2,
  scalar (.add 23 23 6) 2
]

def roundSigma1 : List Op := [
  scalar (.srli 5 20 0xe#6) 4,
  scalar (.slli 7 20 0x32#6) 4,
  scalar (.or 5 5 7) 4,
  scalar (.srli 6 20 0x12#6) 4,
  scalar (.slli 7 20 0x2e#6) 4,
  scalar (.or 6 6 7) 4,
  scalar (.xor 5 5 6) 4,
  scalar (.srli 6 20 0x29#6) 4,
  scalar (.slli 7 20 0x17#6) 4,
  scalar (.or 6 6 7) 4,
  scalar (.xor 5 5 6) 4,
  scalar (.add 23 23 5) 2
]

def roundChoose : List Op := [
  scalar (.xor 5 21 22) 4,
  scalar (.and 5 5 20) 4,
  scalar (.xor 5 5 22) 4,
  scalar (.add 23 23 5) 2,
  scalar (.add 19 19 23) 2
]

def roundSigma0 : List Op := [
  scalar (.srli 5 8 0x1c#6) 4,
  scalar (.slli 7 8 0x24#6) 4,
  scalar (.or 5 5 7) 4,
  scalar (.srli 6 8 0x22#6) 4,
  scalar (.slli 7 8 0x1e#6) 4,
  scalar (.or 6 6 7) 4,
  scalar (.xor 5 5 6) 4,
  scalar (.srli 6 8 0x27#6) 4,
  scalar (.slli 7 8 0x19#6) 4,
  scalar (.or 6 6 7) 4,
  scalar (.xor 5 5 6) 4,
  scalar (.add 23 23 5) 2
]

def roundMajority : List Op := [
  scalar (.xor 5 8 9) 4,
  scalar (.and 5 5 18) 4,
  scalar (.and 6 8 9) 4,
  scalar (.xor 5 5 6) 4,
  scalar (.add 23 23 5) 2
]

def firstRound : List Op :=
  roundWords ++ roundSigma1 ++ roundChoose ++ roundSigma0 ++ roundMajority

def firstRoundImage : List (Array UInt8) :=
  (Crypto.SHA512Blocks.Image.RISCV64.drop 72).take 40

set_option maxRecDepth 8192 in
theorem firstRound_decodes : firstRoundImage.mapM decodeChunk = some firstRound := by
  decide +kernel

end Crypto.SHA512Block.RISCV64

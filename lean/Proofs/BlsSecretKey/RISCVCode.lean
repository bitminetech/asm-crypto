import Models.BlsSecretKeyImage
import Proofs.KzgFrFromBytes.RISCVCode

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Kzg.FrFromBytes.RISCV64 (compareWord)

def loadLimb (dest : Reg) (offset : Nat) : List Op :=
  scalar (.load .byte dest 10 (BitVec.ofNat 64 offset)) 4 ::
    (List.range 7).flatMap fun i =>
      [scalar (.slli dest dest 8) 2, scalar (.load .byte 31 10 (BitVec.ofNat 64 (offset + i + 1))) 4,
        scalar (.or dest dest 31) 4]

def loadKey : List Op := loadLimb 12 24 ++ loadLimb 13 16 ++ loadLimb 14 8 ++ loadLimb 15 0

def combine : List Op :=
  [scalar (.or 5 12 13) 4, scalar (.or 6 14 15) 4, scalar (.or 30 5 6) 4, .sltu 30 0 30]

def locate : List Op :=
  [scalar (.auipc 29 0x6000#64) 4, scalar (.addi 29 29 0x578#64) 4, scalar (.addi 5 0 0) 2]

def compare : List Op := compareWord 12 0 ++ compareWord 13 8 ++ compareWord 14 16 ++ compareWord 15 24

def test : List Op := [scalar (.and 5 5 30) 4, scalar (.branch .eq 5 0 16#64) 4]

def success : List Op :=
  [scalar (.store .double 12 11 0) 2, scalar (.store .double 13 11 8) 2,
    scalar (.store .double 14 11 16) 2, scalar (.store .double 15 11 24) 2,
    scalar (.addi 10 0 0) 2, scalar .ret 2]

def failure : List Op := [scalar (.addi 10 0 4) 2, scalar .ret 2]

def program : List Op := loadKey ++ combine ++ locate ++ compare ++ test ++ success ++ failure

def decodeAt (start count : Nat) : Option (List Op) :=
  ((instructions.drop start).take count).mapM decodeChunk

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem instruction_fragments :
    decodeAt 0 22 = some (loadLimb 12 24) ∧
    decodeAt 22 22 = some (loadLimb 13 16) ∧
    decodeAt 44 22 = some (loadLimb 14 8) ∧
    decodeAt 66 22 = some (loadLimb 15 0) ∧
    decodeAt 88 4 = some combine ∧
    decodeAt 92 3 = some locate ∧
    decodeAt 95 5 = some (compareWord 12 0) ∧
    decodeAt 100 5 = some (compareWord 13 8) ∧
    decodeAt 105 5 = some (compareWord 14 16) ∧
    decodeAt 110 5 = some (compareWord 15 24) ∧
    decodeAt 115 2 = some test ∧
    decodeAt 117 6 = some success ∧
    decodeAt 123 2 = some failure := by
  repeat' first | apply And.intro | decide +kernel

end Crypto.BlsSecretKey.RISCV64

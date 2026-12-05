import Proofs.BlsFp2Mul.ARMCode

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (adc adds mul mulHigh)
open Crypto.Kzg.FrMul.ARM64 (adcs load)

def multiplicandRegisters : List Arm64.Reg := [.x3, .x4, .x5, .x6, .x7, .x8]
def multiplicandRegister (i : Nat) : Arm64.Reg := multiplicandRegisters[i]?.getD .xzr
def indices : List Nat := [0, 1, 2, 3, 4, 5]

def initializeLow : List Arm64.Instr :=
  indices.map (fun i => mul (lane i) (multiplicandRegister i) .x22)

def initializeHigh : List Arm64.Instr :=
  indices.flatMap (fun i =>
    let dest := lane (i + 1)
    [mulHigh .x23 (multiplicandRegister i) .x22,
     if i = 0 then adds dest dest .x23
     else if i = 5 then adc dest .x23 .xzr
     else adcs dest dest .x23])

def productLow (word : Nat) : List Arm64.Instr :=
  indices.flatMap (fun i =>
    let dest := lane (word + i)
    [mul .x23 (multiplicandRegister i) .x22,
     if i = 0 then adds dest dest .x23 else adcs dest dest .x23]) ++
  [adc (lane (word + 6)) .xzr .xzr]

def productHigh (word : Nat) : List Arm64.Instr :=
  indices.flatMap (fun i =>
    let dest := lane (word + i + 1)
    [mulHigh .x23 (multiplicandRegister i) .x22,
     if i = 0 then adds dest dest .x23 else adcs dest dest .x23])

def initializeProduct : List Arm64.Instr := [load .x22 .x25 0] ++ initializeLow ++ initializeHigh

def productRound (word : Nat) : List Arm64.Instr :=
  [load .x22 .x25 (BitVec.ofNat 64 (8 * word))] ++ productLow word ++ productHigh word

def productCode : List Arm64.Instr :=
  initializeProduct ++ [1, 2, 3, 4, 5].flatMap productRound

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem exact_products :
    window 12 161 = productCode ∧ window 171 320 = productCode ∧ window 354 503 = productCode := by
  decide +kernel

end Crypto.BlsFp2Mul.ARM64

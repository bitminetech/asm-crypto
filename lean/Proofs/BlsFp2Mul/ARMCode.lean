import Models.BlsFp2MulImage
import Proofs.BlsFpMul.ARMCode

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (adc adds mul mulHigh)
open Crypto.Kzg.FrMul.ARM64 (adcs load)

def decoded : Option (List Arm64.Instr) :=
  arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk

def code : List Arm64.Instr := decoded.getD []

def window (start finish : Nat) : List Arm64.Instr := (code.drop start).take (finish - start)

def wideRegisters : List Arm64.Reg :=
  [.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x20, .x21]

def lane (i : Nat) : Arm64.Reg := wideRegisters[i]?.getD .xzr

def propagate : List Arm64.Reg → List Arm64.Instr
  | [] => []
  | [r] => [adc r r .xzr]
  | r :: next :: rest => adcs r r .xzr :: propagate (next :: rest)

def partialCorrection (high : Bool) (first : Nat) : List Arm64.Instr :=
  ([0, 1, 2, 3, 4, 5] : List Nat).flatMap (fun i =>
    let dest := lane (first + i)
    [load .x24 .x27 (BitVec.ofNat 64 (8 * i)),
     if high then mulHigh .x23 .x22 .x24 else mul .x23 .x22 .x24,
     if i = 0 then adds dest dest .x23 else adcs dest dest .x23]) ++
  propagate (wideRegisters.drop (first + 6))

def redcPass (i : Nat) : List Arm64.Instr :=
  [load .x22 .x27 48, mul .x22 (lane i) .x22] ++
  partialCorrection false i ++ partialCorrection true (i + 1)

def redcCode : List Arm64.Instr := ([0, 1, 2, 3, 4, 5] : List Nat).flatMap redcPass

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem exact_decode : decoded = some code ∧ code.length = 1179 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem exact_redc :
    window 552 816 = redcCode ∧ window 890 1154 = redcCode := by
  decide +kernel

end Crypto.BlsFp2Mul.ARM64

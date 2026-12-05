import Proofs.BlsFp2Mul.ARMProductCode

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Kzg.FrMul.ARM64 (adcs sbcs)
open Crypto.Poly1305.ARM64 (adds)

def subs (d a b : Arm64.Reg) : Arm64.Instr := .addSubShift .W64 .SUBS d a b .LSL 0

def ldp (d e base : Arm64.Reg) (off : Nat) : Arm64.Instr :=
  .ldp .W64 false d e (.Offset base (BitVec.ofNat 64 off))

def stp (d e base : Arm64.Reg) (off : Nat) : Arm64.Instr :=
  .stp .W64 d e (.Offset base (BitVec.ofNat 64 off))

def stackLoadWide (off : Nat) : List Arm64.Instr :=
  indices.map (fun i => ldp (lane (2*i)) (lane (2*i+1)) .sp (off + 16*i))

def stackStoreWide (off : Nat) : List Arm64.Instr :=
  indices.map (fun i => stp (lane (2*i)) (lane (2*i+1)) .sp (off + 16*i))

def subtractPair (first : Bool) (off : Nat) (lo hi : Arm64.Reg) : List Arm64.Instr :=
  [ldp .x3 .x4 .sp off, if first then subs lo lo .x3 else sbcs lo lo .x3, sbcs hi hi .x4]

def stackSubtractWide (off : Nat) : List Arm64.Instr :=
  indices.flatMap (fun i => subtractPair (i == 0) (off + 16*i) (lane (2*i)) (lane (2*i+1)))

def subtractModulus : List Arm64.Instr :=
  [ldp .x3 .x4 .x27 0, ldp .x5 .x6 .x27 16, ldp .x7 .x8 .x27 32] ++
  indices.map (fun i => let d := multiplicandRegister i; let left := lane (i + 6)
    if i == 0 then subs d left d else sbcs d left d)

def selectReduced : List Arm64.Instr :=
  indices.map (fun i => let r := lane (i + 6)
    .condSelect .W64 .CSEL r (multiplicandRegister i) r .CS)

def storeReduced (off : Nat) : List Arm64.Instr :=
  [stp .x15 .x16 .x0 off, stp .x17 .x19 .x0 (off + 16), stp .x20 .x21 .x0 (off + 32)]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 22000000 in
theorem exact_wide :
    window 161 167 = stackStoreWide 0 ∧ window 320 326 = stackStoreWide 96 ∧
    window 503 509 = stackStoreWide 192 ∧ window 510 516 = stackLoadWide 192 ∧
    window 516 534 = stackSubtractWide 0 ∧ window 534 552 = stackSubtractWide 96 ∧
    window 834 840 = stackLoadWide 0 ∧ window 840 858 = stackSubtractWide 96 := by
  decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 22000000 in
theorem exact_reduce :
    window 816 825 = subtractModulus ∧ window 825 831 = selectReduced ∧ window 831 834 = storeReduced 48 ∧
    window 1154 1163 = subtractModulus ∧ window 1163 1169 = selectReduced ∧ window 1169 1172 = storeReduced 0 := by
  decide +kernel

end Crypto.BlsFp2Mul.ARM64

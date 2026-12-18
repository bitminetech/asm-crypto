import Proofs.BlsMillerDouble.ARMPrepare
import Proofs.BlsG2Double.ARMCode

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9500000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Stage)
open Crypto.BlsMillerDouble.Image
open Crypto.BlsG2Double.ARM64 (zeroTest)
open Crypto.Poly1305.ARM64 (addImm callerLeave checkStraightLine decodeAt)
open Arm64 (Instr)

def operations (sites : List (Stage × Nat)) : List Instr :=
  sites.flatMap fun (s, site) => arguments s ++ [call s site]

def skip : Instr := .bCond .EQ 288#64

def copyPair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16#64),
   .stp .W64 .x9 .x10 (.PostIndex .x12 16#64)]

def copyZ : List Instr :=
  [addImm .x11 .x22 672, addImm .x12 .x20 192] ++ (List.replicate 6 copyPair).flatten

def release : List Instr :=
  .moveWide .W64 .MOVZ .x0 0 0 :: callerLeave 768

def code := capture ++ operations firstSites ++ zeroTest ++ [skip] ++
  operations remainingSites ++ copyZ ++ release

theorem exact_code : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem exact_fragments :
    checkStraightLine program 272 zeroTest = true ∧
    decodeAt program 356 = some skip ∧
    checkStraightLine program 588 copyZ = true ∧
    checkStraightLine program 644 release = true := by decide +kernel

#print axioms exact_code
#print axioms exact_fragments

end Crypto.BlsMillerDouble.ARM64

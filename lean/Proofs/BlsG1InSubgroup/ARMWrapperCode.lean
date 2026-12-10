import Models.BlsG1InSubgroupImage
import Proofs.BlsG1Add.ARMSelectorPredicates

set_option maxRecDepth 18000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (Instr Reg)
open Crypto.BlsG1InSubgroup.Image
open Crypto.Poly1305.ARM64 (addImm checkStraightLine decodeAt routineImage)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.BlsG1Add.ARM64 (logic equalityPair)
open Crypto.BlsG1Double.ARM64 (testPair)

def wrapperProgram := routineImage arm64Instructions

def wrapperCapture : List Instr :=
  saveCode 96 ++ [.addSubImm .W64 .SUB .sp .sp 336 false, mov .x19 .x0, mov .x20 .x1]

def zeroProbe (source : Reg) (offset : BitVec 12) : List Instr :=
  [addImm .x12 source offset, movz .x9 0] ++ (List.replicate 3 testPair).flatten ++
    [.addSubImm .W64 .SUBS .xzr .x9 0 false]

def pInfinity : List Instr := zeroProbe .x19 96 ++ [.condSelect .W64 .CSINC .x21 .xzr .xzr .NE]
def tFinite : List Instr := zeroProbe .sp 96 ++ [.condSelect .W64 .CSINC .x22 .xzr .xzr .EQ]

def scalarArgs (second : Bool) (site : Nat) : List Instr :=
  [if second then addImm .x0 .sp 144 else mov .x0 .x19,
    .adr false .x1 (BitVec.ofInt 64 (arm64ScalarDelta - (site : Int) + 8)),
    addImm .x2 .sp (if second then 0 else 144)]

def scalarCall (site : Nat) : Instr := .bl (BitVec.ofInt 64 (arm64MulPointDelta - site))

inductive Operand where
  | input (offset : BitVec 12)
  | stack (offset : BitVec 12)
  | beta

structure FieldStep where
  result : BitVec 12
  left : Operand
  right : Operand
  add : Bool := false

def xCalls : List (FieldStep × Nat) :=
  [(⟨144, .stack 96, .stack 96, false⟩, 188),
   (⟨192, .input 96, .input 96, false⟩, 204),
   (⟨240, .input 0, .beta, false⟩, 220),
   (⟨288, .stack 240, .stack 144, false⟩, 236),
   (⟨240, .stack 0, .stack 192, false⟩, 252)]

def yCalls : List (FieldStep × Nat) :=
  [(⟨240, .stack 144, .stack 96, false⟩, 364),
   (⟨144, .stack 192, .input 96, false⟩, 380),
   (⟨192, .input 48, .stack 240, false⟩, 396),
   (⟨240, .stack 48, .stack 144, false⟩, 412),
   (⟨144, .stack 192, .stack 240, true⟩, 428)]

def operandAddress (reg : Reg) (site : Nat) : Operand → Instr
  | .input offset => addImm reg .x19 offset
  | .stack offset => addImm reg .sp offset
  | .beta => .adr false reg (BitVec.ofInt 64 (arm64BetaDelta - (site : Int) + 8))

def fieldArgs (step : FieldStep) (site : Nat) : List Instr :=
  [match step.right with
    | .beta => mov .x0 .x19
    | _ => operandAddress .x0 site step.left,
    operandAddress .x1 site step.right,
    addImm .x2 .sp step.result]

def fieldCall (step : FieldStep) (site : Nat) : Instr :=
  .bl (BitVec.ofInt 64 ((if step.add then arm64AddFieldDelta else arm64MulFieldDelta) - site))

def xMatches : List Instr :=
  [addImm .x13 .sp 288, addImm .x14 .sp 240, movz .x15 0] ++
    (List.replicate 3 equalityPair).flatten ++
    [.addSubImm .W64 .SUBS .xzr .x15 0 false, .condSelect .W64 .CSINC .x9 .xzr .xzr .NE,
      logic .AND .x22 .x22 .x9]

def storeResult : List Instr :=
  zeroProbe .sp 144 ++ [.condSelect .W64 .CSINC .x9 .xzr .xzr .NE, logic .AND .x9 .x9 .x22,
    logic .ORR .x9 .x9 .x21, .str .X64 .x9 (.Offset .x20 0), movz .x0 0]

def wrapperRelease : List Instr := addImm .sp .sp 336 :: restoreCode 96

theorem wrapper_fragments :
    checkStraightLine wrapperProgram 0 (wrapperCapture ++ pInfinity) = true ∧
    checkStraightLine wrapperProgram 92 (scalarArgs false 104) = true ∧
    checkStraightLine wrapperProgram 108 (scalarArgs true 120) = true ∧
    checkStraightLine wrapperProgram 124 tFinite = true ∧
    checkStraightLine wrapperProgram 256 xMatches = true ∧
    checkStraightLine wrapperProgram 432 storeResult = true ∧
    checkStraightLine wrapperProgram 500 wrapperRelease = true := by
  decide +kernel

theorem wrapper_calls :
    decodeAt wrapperProgram 104 = some (scalarCall 104) ∧
    decodeAt wrapperProgram 120 = some (scalarCall 120) ∧
    (xCalls ++ yCalls).all (fun (step, site) =>
      checkStraightLine wrapperProgram (site - 12) (fieldArgs step site) &&
      decide (decodeAt wrapperProgram site = some (fieldCall step site))) = true := by
  decide +kernel

/-- Output fields lie in the local frame and are byte-disjoint from each local input. -/
def localDisjoint (result : BitVec 12) : Operand → Bool
  | .stack offset =>
      offset.toNat + 48 ≤ 336 &&
      (result.toNat + 48 ≤ offset.toNat || offset.toNat + 48 ≤ result.toNat)
  | _ => true

theorem field_local_layout :
    (xCalls ++ yCalls).all (fun (step, _) =>
      step.result.toNat + 48 ≤ 336 &&
      localDisjoint step.result step.left && localDisjoint step.result step.right) = true := by
  decide +kernel

end Crypto.BlsG1InSubgroup.ARM64

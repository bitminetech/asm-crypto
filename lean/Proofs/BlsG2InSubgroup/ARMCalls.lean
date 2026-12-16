import Proofs.BlsG2InSubgroup.ARMCode
import Proofs.BlsG2InSubgroup.Layout
import Proofs.HMACSHA256.ARM64Frame
import Proofs.Poly1305.ARM64Linked

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt routineImage localInstruction)
open Crypto.Poly1305 (Word)

def program := routineImage arm64Instructions

def savePointers : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 576 false,
   .logicalShift .W64 .ORR .x22 .xzr .x1 .LSL 0,
   .addSubImm .W64 .SUB .x19 .sp 288 false,
   .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0,
   .addSubImm .W64 .ADD .x21 .sp 0 false]

def start : List Instr := saveCode 96#64 ++ savePointers

def foldLimb (i : Nat) : List Instr :=
  [.ldr .W64 .X64 false .x10 (.Offset .x19 (BitVec.ofNat 64 (192 + 8 * i))),
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0]
def collect : List Instr := .moveWide .W64 .MOVZ .x9 0 0 :: (List.range 12).flatMap foldLimb
def storeFlag : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x9 0 false,
   .condSelect .W64 .CSINC .x9 .xzr .xzr .NE,
   .str .X64 .x9 (.Offset .x22 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .addSubImm .W64 .ADD .sp .sp 864 false]
def finish := collect ++ storeFlag ++ restoreCode 96#64

def delta : Callee → Int
  | .signed => arm64SignedDelta
  | .psi => arm64PsiDelta
  | .double => arm64DoubleDelta
  | .psi2 => arm64Psi2Delta
  | .neg => arm64NegDelta
  | .add => arm64AddDelta

def target (base : Word) (c : Callee) := base + BitVec.ofInt 64 (delta c)
def callOffset (n : Site) : Nat := arm64Calls[n.val]'n.isLt
def startOffset (n : Nat) := if n = 0 then 48 else (arm64Calls[n-1]?.getD 0) + 4

def addrReg : Slot → Reg
  | .input => .x20
  | .result => .x19
  | _ => .x21

def arg (r : Reg) (s : Slot) : Instr :=
  .addSubImm .W64 .ADD r (addrReg s) (BitVec.ofNat 12 s.offset) false

def setup : Op → List Instr
  | .signed a b d | .add a b d => [arg .x0 a,arg .x1 b,arg .x2 d]
  | .psi a d => [.addSubImm .W64 .SUB .sp .sp 288 false,arg .x0 a,arg .x1 d]
  | .neg a d | .double a d => [arg .x0 a,arg .x1 d]
  | .psi2 a => [arg .x0 a]

def jump (n : Site) := Instr.bl (BitVec.ofInt 64 (delta (op n).callee - callOffset n))

theorem boundary :
    checkStraightLine program 0 start = true ∧ start.all localInstruction = true ∧
    checkStraightLine program 96 finish = true ∧ finish.all localInstruction = true := by
  decide +kernel

theorem sites : ∀ n : Site,
    checkStraightLine program (startOffset n.val) (setup (op n)) = true ∧
    (setup (op n)).all localInstruction = true ∧
    decodeAt program (callOffset n) = some (jump n) ∧
    startOffset n.val + 4 * (setup (op n)).length = callOffset n ∧
    startOffset (n.val+1) = callOffset n + 4 ∧
    callOffset n < 2^64 := by decide +kernel

theorem target_offset : ∀ n : Site,
    BitVec.ofNat 64 (callOffset n) + BitVec.ofInt 64 (delta (op n).callee - callOffset n) =
    BitVec.ofInt 64 (delta (op n).callee) := by decide +kernel

#print axioms boundary
#print axioms sites
end Crypto.BlsG2InSubgroup.ARM64

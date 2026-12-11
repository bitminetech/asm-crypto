import Models.Ed25519PointAddImage
import Proofs.Ed25519PointAdd.Plan
import Proofs.Ed25519PublicKey.ARM64PointSnapshot
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (callerEnter callerLeave routineImage checkStraightLine decodeAt)
open Crypto.Ed25519.PublicKey.ARM64 (snapshotCoordinate)

def entryCode : List Instr := callerEnter 576 ++ [
    .logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0,
    .addSubImm .W64 .ADD .x15 .sp 0 false] ++
  (List.range 4).flatMap (fun i => snapshotCoordinate .x0 (32*i) (32*i)) ++
  (List.range 4).flatMap (fun i => snapshotCoordinate .x1 (32*i) (128 + 32*i))

def returnCode : List Instr := callerLeave 576

def fieldOffset : Operation → Nat
  | .multiply => mulOffset
  | .add => addOffset
  | .sub => subOffset

def setup (slot : Slot) (dst : Reg) : Instr :=
  match slot with
  | .coefficient => .adr false dst 2744#64
  | .local n => .addSubImm .W64 .ADD dst .sp (BitVec.ofNat 12 n) false
  | .output 0 => .logicalShift .W64 .ORR dst .xzr .x19 .LSL 0
  | .output n => .addSubImm .W64 .ADD dst .x19 (BitVec.ofNat 12 n) false

def callStart (i : Cursor) : Nat := 232 + 16 * i.val

def argumentCode (i : Cursor) : List Instr :=
  let s := stage i
  let a := setup s.left .x0
  let b := setup s.right .x1
  let d := setup s.dst .x2
  if i.val = 7 ∨ 14 ≤ i.val then [d, a, b] else [a, b, d]

def callInstruction (i : Cursor) : Instr :=
  .bl (BitVec.ofNat 64 (fieldOffset (stage i).operation) - BitVec.ofNat 64 (callStart i + 12))

def program := routineImage instructions

theorem entry_decodes : checkStraightLine program 0 entryCode = true := by decide +kernel

theorem return_decodes : checkStraightLine program 520 returnCode = true := by decide +kernel

def callChecked (i : Cursor) : Prop :=
  checkStraightLine program (callStart i) (argumentCode i) = true ∧
    decodeAt program (callStart i + 12) = some (callInstruction i)

instance (i : Cursor) : Decidable (callChecked i) := by unfold callChecked; infer_instance

set_option maxRecDepth 8192 in
theorem calls_decode (i : Cursor) : callChecked i :=
  of_decide_eq_true (List.all_eq_true.mp
    (show (List.finRange 18).all (fun k => decide (callChecked k)) = true by decide +kernel)
    i (List.mem_finRange i))

end Crypto.Ed25519.PointAdd.ARM64

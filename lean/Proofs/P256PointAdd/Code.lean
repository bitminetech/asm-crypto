import Models.P256PointAddImage
import Proofs.P256PointAdd.ScheduleLayout
import Proofs.P256PointLoad.OtherCallLayout
import Proofs.Poly1305.ARM64Code

namespace Crypto.P256.PointAdd

open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

private def callLayout (sites : List Nat) (target : FieldOp → Int) : List (Nat × Int) :=
  sites.zip (schedule.map (fun op => target op.kind))

private def fixedControl {Instr : Type} (decode : Array UInt8 → Option Instr)
    (width : Instr → Nat) (flow : Nat → Instr → Option Crypto.HMACSHA256.Flow)
    (bytes : List (Array UInt8)) (calls : List (Nat × Int)) (ret : Nat) : Bool :=
  ((do
    let entries ← Crypto.Keccak256.decodeSequence decode width (Crypto.Keccak256.byteLength bytes) 0 bytes
    let sites ← entries.mapM fun (offset, instr) => (flow offset instr).map fun f => (offset, f)
    let seenCalls := sites.filterMap fun (offset, f) => match f with
      | .call target => some (offset, target)
      | _ => none
    let returns := sites.filterMap fun (offset, f) => if f = .ret then some offset else none
    return seenCalls == calls && returns == [ret] && (sites.map Prod.fst).getLast? == some ret &&
      sites.all fun (_, f) => match f with
        | .next | .call _ | .ret => true
        | _ => false) : Option Bool).getD false

private def checkArguments {Instr : Type} [DecidableEq Instr]
    (decode : Array UInt8 → Option Instr) (args : Operation → List Instr)
    (image : List (Array UInt8)) (callIndices : List Nat) : Bool :=
  (callIndices.zip schedule).all fun (i, op) =>
    ((image.drop (i - 4)).take 4).mapM decode == some (args op)

namespace ARM64

open Arm64 (Instr Reg)
open Crypto.Keccak256.ARM64 (decodeChunk)
open PointAddImage.ARM64 (instructions callSites callIndices)

def target : FieldOp → Int
  | .mul => 0x9b0
  | .add => 0xd20
  | .sub => 0xd80

def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def argument (dst : Reg) (slot : Slot) : Instr :=
  if slot.val = 14 then move dst .x27
  else .addSubImm .W64 .ADD dst .sp (BitVec.ofNat 12 (32 * slot.val)) false

def arguments (op : Operation) : List Instr :=
  [argument .x0 op.dst, argument .x1 op.left, argument .x2 op.right, move .x3 .x28]

theorem calls_linked :
    fixedControl decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      instructions (callLayout callSites target) 1148 = true := by
  decide +kernel

theorem arguments_linked : checkArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

end ARM64

namespace X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (decodeChunk moveArgument addressArgument)
open PointAddImage.X86_64 (instructions callSites callIndices)

def target : FieldOp → Int
  | .mul => 0xd80
  | .add => 0x1140
  | .sub => 0x11b0

def argument (dst : GPR) (slot : Slot) : Instr :=
  if slot.val = 14 then moveArgument dst .r14
  else
    let n := slot.val * 32
    addressArgument dst .rsp (BitVec.ofNat 64 n) (if n = 0 then 4 else if n < 128 then 5 else 8)

def arguments (op : Operation) : List Instr :=
  [argument .rdi op.dst, argument .rsi op.left, argument .rdx op.right, moveArgument .rcx .r15]

theorem calls_linked :
    fixedControl decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      instructions (callLayout callSites target) 1758 = true := by
  decide +kernel

theorem arguments_linked : checkArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

end X86_64

namespace RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)
open PointAddImage.RISCV64 (instructions callSites callIndices)

def target : FieldOp → Int
  | .mul => 0x730
  | .add => 0xbb0
  | .sub => 0xca0

def argument (dst : Reg) (slot : Slot) : Op :=
  if slot.val = 14 then moveArgument dst 26
  else if slot.val = 0 then moveArgument dst 2
  else addressArgument dst 2 (BitVec.ofNat 64 (32 * slot.val)) 2

def arguments (op : Operation) : List Op :=
  [argument 10 op.dst, argument 11 op.left, argument 12 op.right, moveArgument 13 27]

theorem calls_linked :
    fixedControl decodeChunk Op.width Crypto.Poly1305.RISCV64.flow
      instructions (callLayout callSites target) 830 = true := by
  decide +kernel

theorem arguments_linked : checkArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

end RISCV64

end Crypto.P256.PointAdd

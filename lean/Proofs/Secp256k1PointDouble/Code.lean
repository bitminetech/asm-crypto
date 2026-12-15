import Models.Secp256k1PointDoubleImage
import Proofs.Secp256k1PointDouble.ScheduleLayout
import Proofs.P256PointLoad.OtherCallLayout
import Proofs.Poly1305.ARM64Code

namespace Crypto.Secp256k1.PointDouble

open Crypto.Poly1305 (linkedLayout)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 36000
set_option maxHeartbeats 20000000

private def callLayout (sites : List Nat) (target : FieldOp → Int) : List (Nat × Int) :=
  sites.zip (schedule.map (fun op => target op.kind))

private def fixedControl {Instr : Type} (decode : Array UInt8 → Option Instr)
    (width : Instr → Nat) (flow : Nat → Instr → Option Crypto.HMACSHA256.Flow)
    (bytes : List (Array UInt8)) : Bool :=
  match Crypto.Keccak256.decodeSequence decode width (Crypto.Keccak256.byteLength bytes) 0 bytes with
  | none => false
  | some entries => entries.all fun (off, instruction) =>
    match flow off instruction with
    | some .next | some (.call _) | some .ret => true
    | _ => false

private def checkArguments {Instr : Type} [DecidableEq Instr]
    (decode : Array UInt8 → Option Instr) (args : Operation → List Instr)
    (image : List (Array UInt8)) (callIndices : List Nat) : Bool :=
  (callIndices.zip schedule).all fun (i, op) =>
    ((image.drop (i - 4)).take 4).mapM decode == some (args op)

namespace ARM64

open Arm64 (Instr Reg)
open Crypto.Keccak256.ARM64 (decodeChunk)
open PointDoubleImage.ARM64 (instructions callSites callIndices)

def target : FieldOp → Int
  | .mul => PointDoubleImage.ARM64.multiplyDelta
  | .add => PointDoubleImage.ARM64.addDelta
  | .sub => PointDoubleImage.ARM64.subDelta

def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def argument (dst : Reg) (slot : Slot) : Instr :=
  if slot.val = 9 then move dst .x27
  else .addSubImm .W64 .ADD dst .sp (BitVec.ofNat 12 (32 * slot.val)) false

def arguments (op : Operation) : List Instr :=
  [argument .x0 op.left, argument .x1 op.right, move .x2 .x28, argument .x3 op.dst]

theorem calls_linked :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 instructions (callLayout callSites target) 576 = true := by
  decide +kernel

theorem arguments_linked : checkArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

theorem fixed_control : fixedControl decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow instructions = true := by
  decide +kernel

end ARM64

namespace X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (decodeChunk moveArgument addressArgument)
open PointDoubleImage.X86_64 (instructions callSites callIndices)

def target : FieldOp → Int
  | .mul => PointDoubleImage.X86_64.multiplyDelta
  | .add => PointDoubleImage.X86_64.addDelta
  | .sub => PointDoubleImage.X86_64.subDelta

def argument (dst : GPR) (slot : Slot) : Instr :=
  if slot.val = 9 then moveArgument dst .r14
  else
    let n := slot.val * 32
    addressArgument dst .rsp (BitVec.ofNat 64 n) (if n = 0 then 4 else if n < 128 then 5 else 8)

def arguments (op : Operation) : List Instr :=
  [argument .rdi op.left, argument .rsi op.right, moveArgument .rdx .r15, argument .rcx op.dst]

theorem calls_linked :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 instructions (callLayout callSites target) 807 = true := by
  decide +kernel

theorem arguments_linked : checkArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

theorem fixed_control : fixedControl decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow instructions = true := by
  decide +kernel

end X86_64

namespace RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)
open PointDoubleImage.RISCV64 (instructions callSites callIndices)

def target : FieldOp → Int
  | .mul => PointDoubleImage.RISCV64.multiplyDelta
  | .add => PointDoubleImage.RISCV64.addDelta
  | .sub => PointDoubleImage.RISCV64.subDelta

def argument (dst : Reg) (slot : Slot) : Op :=
  if slot.val = 9 then moveArgument dst 26
  else if slot.val = 0 then moveArgument dst 2
  else addressArgument dst 2 (BitVec.ofNat 64 (32 * slot.val)) 2

def arguments (op : Operation) : List Op :=
  [argument 10 op.left, argument 11 op.right, moveArgument 12 27, argument 13 op.dst]

theorem calls_linked :
    linkedLayout decodeChunk Op.width Crypto.Poly1305.RISCV64.flow
      0 instructions (callLayout callSites target) 434 = true := by
  decide +kernel

theorem arguments_linked : checkArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

theorem fixed_control : fixedControl decodeChunk Op.width Crypto.Poly1305.RISCV64.flow instructions = true := by
  decide +kernel

end RISCV64

end Crypto.Secp256k1.PointDouble

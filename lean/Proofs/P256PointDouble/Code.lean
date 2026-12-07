import Models.P256PointDoubleImage
import Proofs.P256PointDouble.ScheduleLayout
import Proofs.P256PointLoad.OtherCallLayout
import Proofs.Poly1305.ARM64Code

namespace Crypto.P256.PointDouble

open Crypto.Poly1305 (linkedLayout)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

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
  | .mul => 0x530
  | .add => 0x8a0
  | .sub => 0x900

def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def argument (dst : Reg) (slot : Slot) : Instr :=
  if slot.val = 10 then move dst .x27
  else .addSubImm .W64 .ADD dst .sp (BitVec.ofNat 12 (32 * slot.val)) false

def arguments (op : Operation) : List Instr :=
  [argument .x0 op.dst, argument .x1 op.left, argument .x2 op.right, move .x3 .x28]

theorem calls_linked :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 instructions (callLayout callSites target) 896 = true := by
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
  | .mul => 0x6a0
  | .add => 0xa60
  | .sub => 0xad0

def argument (dst : GPR) (slot : Slot) : Instr :=
  if slot.val = 10 then moveArgument dst .r14
  else
    let n := slot.val * 32
    addressArgument dst .rsp (BitVec.ofNat 64 n) (if n = 0 then 4 else if n < 128 then 5 else 8)

def arguments (op : Operation) : List Instr :=
  [argument .rdi op.dst, argument .rsi op.left, argument .rdx op.right, moveArgument .rcx .r15]

theorem calls_linked :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 instructions (callLayout callSites target) 1287 = true := by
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
  | .mul => 0x3f0
  | .add => 0x870
  | .sub => 0x960

def argument (dst : Reg) (slot : Slot) : Op :=
  if slot.val = 10 then moveArgument dst 26
  else if slot.val = 0 then moveArgument dst 2
  else addressArgument dst 2 (BitVec.ofNat 64 (32 * slot.val)) 2

def arguments (op : Operation) : List Op :=
  [argument 10 op.dst, argument 11 op.left, argument 12 op.right, moveArgument 13 27]

theorem calls_linked :
    linkedLayout decodeChunk Op.width Crypto.Poly1305.RISCV64.flow
      0 instructions (callLayout callSites target) 626 = true := by
  decide +kernel

theorem arguments_linked : checkArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

theorem fixed_control : fixedControl decodeChunk Op.width Crypto.Poly1305.RISCV64.flow instructions = true := by
  decide +kernel

end RISCV64

end Crypto.P256.PointDouble

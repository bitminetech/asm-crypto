import Models.P256PointAffineImage
import Models.P256ModPowImage
import Proofs.P256PointLoad.OtherCallLayout
import Proofs.Poly1305.ARM64Code

namespace Crypto.P256.PointAffine

open Crypto.Poly1305 (linkedLayout)

inductive Operand where
  | x | y | outputX | outputY | inverse | rawOne

structure Product where
  output : Operand
  left : Operand
  right : Operand

/-- Two homogeneous products, with a raw-one multiplication to decode each result. -/
def products : List Product :=
  [⟨.outputX, .x, .inverse⟩, ⟨.outputX, .outputX, .rawOne⟩,
    ⟨.outputY, .y, .inverse⟩, ⟨.outputY, .outputY, .rawOne⟩]

abbrev ProductIndex := Fin 4

def product (i : ProductIndex) : Product := products[i.val]'(i.isLt)

private def calls (offsets : List Nat) (power multiply : Nat) : List (Nat × Int) :=
  offsets.zip [power, multiply, multiply, multiply, multiply]

private def productArguments {I : Type} [DecidableEq I] (decode : Array UInt8 → Option I)
    (arguments : Product → List I) (instructions : List (Array UInt8)) (indices : List Nat) : Bool :=
  (indices.drop 1 |>.zip products).all fun (i, op) =>
    ((instructions.drop (i - 4)).take 4).mapM decode == some (arguments op)

namespace ARM64

open Arm64 (Instr Reg)
open Crypto.Keccak256.ARM64 (decodeChunk)
open PointAffineImage.ARM64 (instructions callSites callIndices)

def powerOffset : Nat := 192
def multiplyOffset : Nat := 416

def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def slot (dst : Reg) (src : Operand) : Instr :=
  match src with
  | .x => move dst .x20
  | .y => .addSubImm .W64 .ADD dst .x20 32 false
  | .outputX => move dst .x19
  | .outputY => .addSubImm .W64 .ADD dst .x19 32 false
  | .inverse => .addSubImm .W64 .ADD dst .sp 0 false
  | .rawOne => .addSubImm .W64 .ADD dst .sp 32 false

def arguments (p : Product) : List Instr :=
  [slot .x0 p.output, slot .x1 p.left, slot .x2 p.right, move .x3 .x28]

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 instructions (calls callSites powerOffset multiplyOffset) 188 = true := by
  decide +kernel

theorem product_arguments : productArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

theorem nested_offset : powerOffset + Crypto.P256.ModPow.ARM64.multiplierOffset = multiplyOffset := rfl

end ARM64

namespace X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (decodeChunk moveArgument addressArgument)
open PointAffineImage.X86_64 (instructions callSites callIndices)

def powerOffset : Nat := 176
def multiplyOffset : Nat := 400

def slot (dst : GPR) (src : Operand) : Instr :=
  match src with
  | .x => moveArgument dst .rbp
  | .y => addressArgument dst .rbp 32 4
  | .outputX => moveArgument dst .rbx
  | .outputY => addressArgument dst .rbx 32 4
  | .inverse => moveArgument dst .rsp
  | .rawOne => addressArgument dst .rsp 32 5

def arguments (p : Product) : List Instr :=
  [slot .rdi p.output, slot .rsi p.left, slot .rdx p.right, moveArgument .rcx .r15]

theorem layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 instructions (calls callSites powerOffset multiplyOffset) 175 = true := by
  decide +kernel

theorem product_arguments : productArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

theorem nested_offset : powerOffset + Crypto.P256.ModPow.X86_64.multiplierOffset = multiplyOffset := rfl

end X86_64

namespace RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.P256.PointLoad.RISCV64 (moveArgument addressArgument)
open PointAffineImage.RISCV64 (instructions callSites callIndices)

def powerOffset : Nat := 160
def multiplyOffset : Nat := 368

def slot (dst : Reg) (src : Operand) : Op :=
  match src with
  | .x => moveArgument dst 18
  | .y => addressArgument dst 18 32 4
  | .outputX => moveArgument dst 9
  | .outputY => addressArgument dst 9 32 4
  | .inverse => moveArgument dst 2
  | .rawOne => addressArgument dst 2 32 2

def arguments (p : Product) : List Op :=
  [slot 10 p.output, slot 11 p.left, slot 12 p.right, moveArgument 13 27]

theorem layout :
    linkedLayout decodeChunk Op.width Crypto.Poly1305.RISCV64.flow
      0 instructions (calls callSites powerOffset multiplyOffset) 154 = true := by
  decide +kernel

theorem product_arguments : productArguments decodeChunk arguments instructions callIndices = true := by
  decide +kernel

theorem nested_offset : powerOffset + Crypto.P256.ModPow.RISCV64.multiplierOffset = multiplyOffset := rfl

end RISCV64

end Crypto.P256.PointAffine

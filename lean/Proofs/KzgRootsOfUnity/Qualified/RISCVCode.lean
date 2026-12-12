import Models.KzgRootsOfUnityQualifiedImage
import Proofs.KzgFrPow.RISCVReturn
import Proofs.KzgFrFromU64.RISCVCode

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.FrPow.RISCV64 (frame epilogue)
open Crypto.HMACSHA256 (Flow)

inductive Op where
  | core (op : Crypto.X25519.Invert.RISCV64.Op)
  | shiftLeft (dst src count : Reg)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | .shiftLeft .. => 4

def Op.step : Op → CPU → CPU
  | .core op, cpu => op.step cpu
  | .shiftLeft dst src count, cpu =>
      (cpu.advance 4).put dst (cpu.reg src <<< ((cpu.reg count).setWidth 6).toNat)

def Op.accesses : Op → CPU → List Access
  | .core op, cpu => op.accesses cpu
  | .shiftLeft .., cpu => [.fetch cpu.pc 4]

def projection (decoded : Nat × LeanRV64D.instruction) : Option Op :=
  match decoded.2 with
  | .RTYPE (count, source, destination, .SLL) =>
    some (.shiftLeft (Crypto.RISCV64.SailPort.index destination)
      (Crypto.RISCV64.SailPort.index source) (Crypto.RISCV64.SailPort.index count))
  | _ => (Crypto.X25519.Invert.RISCV64.instruction decoded).map .core

def Op.flow (position : Nat) : Op → Option Flow
  | .core op => Crypto.X25519.Invert.RISCV64.flow position op
  | .shiftLeft .. => some .next

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.X25519.Invert.RISCV64.scalar op width)

def fromU64Base (base : Addr) := base + BitVec.ofInt 64 riscvFromU64Delta
def powerBase (base : Addr) := base + BitVec.ofInt 64 riscvPowerDelta
def multiplyBase (base : Addr) := base + BitVec.ofInt 64 riscvMultiplyDelta

def nearCall (relative : Int) (site : Nat) : Op :=
  .core (.core (.core (.core (.core (.jal 1 (BitVec.ofInt 64 (relative - site)))))))

def move (dst src : Reg) : Op := scalar (.add dst 0 src) 2

def enter : List Op := (frame 80).map .core ++ [move 9 11, scalar (.load .double 18 10 0) 4]
def logInit : List Op := [scalar (.addi 5 0 0) 2, move 6 18]
def logTest : List Op := [scalar (.srli 6 6 1) 4, scalar (.branch .eq 6 0 8) 4]
def logRepeat : List Op := [scalar (.addi 5 5 1) 2, scalar (.jump (-10#64)) 2]

def exponentLoads : List Op :=
  [scalar (.addi 6 0 64) 4, .core (.core (.core (.core (.core (.sub 6 6 5))))),
   scalar (.auipc 7 0x4000) 4, scalar (.addi 7 7 (-0x25a#64)) 4,
   scalar (.load .double 12 7 0) 4, scalar (.load .double 13 7 8) 4,
   scalar (.load .double 14 7 16) 4, scalar (.load .double 15 7 24) 4]

def cross (low high : Reg) : List Op :=
  [.core (.shiftRight low low 5), .shiftLeft 16 high 6, scalar (.or low low 16) 4]

def exponentShift : List Op := cross 12 13 ++ cross 13 14 ++ cross 14 15 ++ [.core (.shiftRight 15 15 5)]

def exponentStores : List Op :=
  [scalar (.store .double 12 2 0) 2, scalar (.store .double 13 2 8) 2,
   scalar (.store .double 14 2 16) 2, scalar (.store .double 15 2 24) 2]

def prepareGenerator : List Op := [scalar (.addi 5 0 7) 2, scalar (.store .double 5 2 64) 2,
   scalar (.addi 10 2 64) 2, move 11 9]
def preparePower : List Op := [move 10 9, move 11 2, scalar (.addi 12 2 32) 2]

def oneStart : List Op :=
  [scalar (.auipc 29 0x4000) 4, scalar (.addi 29 29 (-0x340#64)) 4,
   scalar (.addi 29 29 40) 4, move 30 9, scalar (.addi 7 0 4) 2]

def oneLoop : List Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2,
   scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-14#64)) 4]

def loopArguments : List Op :=
  [scalar (.slli 12 19 5) 4, scalar (.add 12 12 9) 2,
   scalar (.addi 10 12 (-32#64)) 4, scalar (.addi 11 2 32) 2]

def guard : Op := scalar (.branch .geu 19 18 24) 4

def advanceIndex : List Op := [scalar (.addi 19 19 1) 2, scalar (.jump (-22#64)) 2]
def exit : List Op := [scalar (.addi 10 0 0) 2] ++ (epilogue 80).map .core

def code : List Op :=
  enter ++ logInit ++ logTest ++ logRepeat ++ exponentLoads ++ exponentShift ++ exponentStores ++ prepareGenerator ++
    [nearCall riscvFromU64Delta riscvFromU64Call] ++ preparePower ++ [nearCall riscvPowerDelta riscvPowerCall] ++
    oneStart ++ oneLoop ++ [scalar (.addi 19 0 1) 2, guard] ++ loopArguments ++
    [nearCall riscvMultiplyDelta riscvMultiplyCall] ++ advanceIndex ++ exit

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0x33, 0x56, 0x56, 0x00] then some (.core (.shiftRight 12 12 5))
  else if bytes = #[0xb3, 0xd6, 0x56, 0x00] then some (.core (.shiftRight 13 13 5))
  else if bytes = #[0x33, 0x57, 0x57, 0x00] then some (.core (.shiftRight 14 14 5))
  else if bytes = #[0xb3, 0xd7, 0x57, 0x00] then some (.core (.shiftRight 15 15 5))
  else if bytes = #[0x33, 0x98, 0x66, 0x00] then some (.shiftLeft 16 13 6)
  else if bytes = #[0x33, 0x18, 0x67, 0x00] then some (.shiftLeft 16 14 6)
  else if bytes = #[0x33, 0x98, 0x67, 0x00] then some (.shiftLeft 16 15 6)
  else (Crypto.Kzg.FrPow.RISCV64.decodeChunk bytes).map .core

def decoded := decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions
def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some code := by
  decide +kernel

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

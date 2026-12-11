import Models.Ed25519PointMulImage
import Proofs.Ed25519PublicKey.RISCV64NativeCode
import Proofs.Ed25519PublicKey.RISCV64PointSnapshot
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.RISCV64.Generated.SailEd25519PointMulDecode

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Poly1305.RISCV64 (Op callerEnter callerLeave scalar)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp decodeNative nativeInstruction snapshotCode)
open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort

def neutralGroup (first : Addr) (off : Nat) : List Op :=
  [scalar (.addi 5 0 first) 2,
    scalar (.store .double 5 2 (BitVec.ofNat 64 off)) 2,
    scalar (.store .double 0 2 (BitVec.ofNat 64 (off + 8))) 2,
    scalar (.store .double 0 2 (BitVec.ofNat 64 (off + 16))) 2,
    scalar (.store .double 0 2 (BitVec.ofNat 64 (off + 24))) 2]

def entryCode : List Op := callerEnter 384 ++
  [scalar (.add 8 0 12) 2, scalar (.add 9 0 10) 2] ++ snapshotCode 11#5 256 16 ++
  neutralGroup 0 0 ++ neutralGroup 1 32 ++ neutralGroup 1 64 ++ neutralGroup 0 96 ++
  [scalar (.addi 18 0 255#64) 4]

def doubleCode : List Op :=
  [scalar (.add 10 0 2) 2, scalar (.addi 11 2 128#64) 2,
    .core (.core (.jal 1#5 (BitVec.ofNat 64 doubleOffset - 176#64)))]

def addCode : List Op :=
  [scalar (.addi 10 2 128#64) 2, scalar (.addi 11 2 256#64) 2, scalar (.add 12 0 2) 2,
    .core (.core (.jal 1#5 (BitVec.ofNat 64 addOffset - 186#64)))]

def maskCode : List NativeOp :=
  [.core (.core (.core (scalar (.srli 5 18 3#6) 4))),
   .core (.core (.core (scalar (.add 5 5 9) 2))),
   .core (.core (.core (scalar (.load .byte 5 5 0) 4))),
   .core (.core (.core (scalar (.andi 6 18 7#64) 4))),
   .core (.shiftRight 5 5 6),
   .core (.core (.core (scalar (.andi 5 5 1#64) 4))),
   .core (.core (.core (scalar (.addi 5 5 (-1#64)) 2))),
   .core (.core (.core (scalar (.add 7 0 2) 2))),
   .core (.core (.core (scalar (.addi 13 2 128#64) 2)))]

def selectCode : List Op :=
  [scalar (.load .double 29 7 0) 4, scalar (.load .double 30 7 128#64) 4,
    scalar (.xor 30 30 29) 4, scalar (.and 30 30 5) 4, scalar (.xor 29 29 30) 4,
    scalar (.store .double 29 7 0) 4, scalar (.addi 7 7 8#64) 2,
    scalar (.branch .ltu 7 13 (-26#64)) 4]

def latchCode : List NativeOp :=
  [.core (.core (.core (scalar (.addi 18 18 (-1#64)) 2))),
    .core (.core (.branchNonnegative 18#5 (-78#64)))]

def outputCode : List Op :=
  (List.range 16).flatMap (fun i =>
    [scalar (.load .double 5 2 (BitVec.ofNat 64 (8 * i))) 2,
      scalar (.store .double 5 8 (BitVec.ofNat 64 (8 * i))) 4]) ++
  [scalar (.addi 10 0 0) 2]

private def wrap (ops : List Op) : List NativeOp := ops.map fun op => .core (.core (.core op))

set_option maxRecDepth 8192 in
theorem pointMul_decodes : instructions.mapM decodeNative = some
    (wrap entryCode ++ wrap doubleCode ++ wrap addCode ++ maskCode ++ wrap selectCode ++
      latchCode ++ wrap outputCode ++ wrap (callerLeave 384)) := by decide +kernel

theorem sail_decode (m : Machine) (profile : DecodeProfile m) (i : Nat) (bound : i < instructions.length) :
    ChunkImageDecodeAt nativeInstruction decodeNative instructions m i := by
  apply ed25519pointmulDecodeAtStarts m profile
  have starts := Option.some.inj ed25519pointmulDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr bound

end Crypto.Ed25519.PointMul.RISCV64

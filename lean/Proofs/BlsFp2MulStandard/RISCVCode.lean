import Proofs.BlsFp2MulStandard.CallSites
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp2MulStandard.RISCV64

open Image
open Crypto.RISCV64 (Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (scalar)

def move (dst src : Reg) : Op := .core (scalar (.add dst 0 src) 2)
def offset (dst src : Reg) (disp : Nat) (width : Nat) : Op :=
  .core (scalar (.addi dst src (BitVec.ofNat 64 disp)) width)

def argAddress (dst src : Reg) (disp : Nat) (width : Nat) : Op :=
  if disp = 0 then move dst src else offset dst src disp width

def address (dst : Reg) : Slot → Op
  | .left off => argAddress dst 18 off 4
  | .right off => argAddress dst 19 off 4
  | .temporary off => argAddress dst 2 off 2
  | .result off => argAddress dst 9 off 4

def capture : List Op :=
  [.core (scalar (.addi 2 2 (-224#64)) 2),
   .core (scalar (.store .double 1 2 192#64) 2),
   .core (scalar (.store .double 9 2 200#64) 2),
   .core (scalar (.store .double 18 2 208#64) 2),
   .core (scalar (.store .double 19 2 216#64) 2),
   move 18 10, move 19 11, move 9 12]

def arguments (site : Site) : List Op :=
  let parts := site.arguments
  [address 10 parts.left, address 11 parts.right, address 12 parts.result]

def call (site : Site) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (site.op.rvDelta - site.rvOffset)))))

def finish : List Op :=
  [offset 10 0 0 2,
   .core (scalar (.load .double 19 2 216#64) 2),
   .core (scalar (.load .double 18 2 208#64) 2),
   .core (scalar (.load .double 9 2 200#64) 2),
   .core (scalar (.load .double 1 2 192#64) 2),
   offset 2 2 224 2, .core (scalar .ret 2)]

def code : List Op :=
  capture ++ sites.flatMap (fun site => arguments site ++ [call site]) ++ finish

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2MulStandard.RISCV64

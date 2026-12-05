import Proofs.BlsFp2Square.CallSites
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp2Square.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)

def move (dst src : Reg) : Op := .core (scalar (.add dst 0 src) 2)
def address (dst src : Reg) (disp : Addr) (width : Nat) : Op := .core (scalar (.addi dst src disp) width)

def capture : List Op := (callerEnter 192).map .core ++ [move 9 10, move 18 11]

def arguments : Site → List Op
  | .sum => [move 10 2, move 11 18, address 12 18 48 4]
  | .difference => [address 10 2 48 2, move 11 18, address 12 18 48 4]
  | .cross => [address 10 2 96 2, move 11 18, address 12 18 48 4]
  | .real => [move 10 9, move 11 2, address 12 2 48 2]
  | .imaginary => [address 10 9 48 4, address 11 2 96 2, address 12 2 96 2]

def call (site : Site) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (site.op.rvDelta - site.rvOffset)))))

def code : List Op :=
  capture ++ (sites.map (fun site => arguments site ++ [call site])).flatten ++ (callerLeave 192).map .core

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2Square.RISCV64

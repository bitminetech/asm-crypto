import Proofs.BlsFinalExponentiation.CallSites
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
abbrev RVOp := Crypto.AES128CTR.RISCV64.Op

def capacity : List RVOp := [
  scalar (.load .double 5 11 0) 4, scalar (.addi 6 0 4096) 2, scalar (.addi 6 6 (-1208#64)) 4,
  scalar (.branch .geu 5 6 8) 4, scalar (.addi 10 0 1) 2, scalar (.jump 266) 2].map .core

def capture : List RVOp := (callerEnter 0).map .core ++ capacity ++
  [scalar (.add 9 0 12) 2, scalar (.add 18 0 10) 2, scalar (.addi 19 11 8) 4,
   scalar (.auipc 20 0x5000) 4, scalar (.addi 20 20 0x6ba) 4].map .core

def baseReg : Argument → Reg
  | .data .input => 18
  | .data .result => 9
  | .data _ => 19
  | .exponent _ => 20

def address (dst src : Reg) (offset : Nat) : List RVOp :=
  if offset = 0 then [.core (scalar (.add dst 0 src) 2)]
  else if offset < 2048 then [.core (scalar (.addi dst src (BitVec.ofNat 64 offset)) 4)]
  else if offset = 2304 then
    [scalar (.addi 31 0 9) 2, scalar (.slli 31 31 8) 2, scalar (.add dst src 31) 4].map .core
  else [scalar (.addi 31 0 4096) 2, scalar (.addi 31 31 (BitVec.ofInt 64 (offset - (4096 : Int)))) 4,
        scalar (.add dst src 31) 4].map .core

def arguments (site : Site) : List RVOp :=
  ([10, 11, 12].zip site.arguments).flatMap (fun (r, a) => address r (baseReg a) a.offset)

def call (site : Site) (offset : Nat) : RVOp :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (site.op.riscvDelta - offset)))))

def leave : List RVOp :=
  (callerLeave 0).map .core

def code : List RVOp :=
  capture ++ ((plan.zip riscvCallSites).map (fun (site, off) => arguments site ++ [call site off])).flatten ++
    leave

set_option maxRecDepth 16000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFinalExponentiation.RISCV64

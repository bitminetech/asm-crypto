import Proofs.BlsClearCofactor.RISCVLinked
import Proofs.BlsClearCofactor.Layout


set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.BlsClearCofactorImage
open Crypto.P256.PointMul.RISCV64 (decodeChunk)
open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (scalar)

def saved : List (Reg × Nat) := [(1,0),(8,8),(9,16),(18,24),(19,32),(20,40),(21,48),(22,56),
  (23,64),(24,72),(25,80),(26,88),(27,96)]
def enter : List Crypto.X25519.Invert.RISCV64.Op := scalar (.addi 2 2 (-112#64)) 2 ::
  saved.map (fun x => scalar (.store .double x.1 2 (BitVec.ofNat 64 x.2)) 2)
def savePointers : List Crypto.X25519.Invert.RISCV64.Op :=
  [scalar (.add 9 0 12) 2, scalar (.add 18 0 10) 2, scalar (.add 19 0 11) 2]
def start := enter ++ savePointers
def leave : List Crypto.X25519.Invert.RISCV64.Op := saved.map (fun x => scalar (.load .double x.1 2 (BitVec.ofNat 64 x.2)) 2) ++
  [scalar (.addi 2 2 112) 2, scalar .ret 2]
def finish := scalar (.addi 10 0 0) 2 :: leave

def addrReg : Slot → Reg
  | .input => 18
  | .result => 9
  | _ => 19

def arg (r : Reg) (i : Slot) : Crypto.X25519.Invert.RISCV64.Op :=
  if i.offset == 0 then scalar (.add r 0 (addrReg i)) 2
  else scalar (.addi r (addrReg i) (BitVec.ofNat 64 i.offset)) 4

def setup : Crypto.BlsClearCofactor.Op → List Crypto.X25519.Invert.RISCV64.Op
  | .signed a b d | .add a b d => [arg 10 a,arg 11 b,arg 12 d]
  | .psi a d | .neg a d | .double a d => [arg 10 a,arg 11 d]
  | .psi2 a => [arg 10 a,scalar (.addi 0 0 0) 2]

def delta : Callee → Int
  | .signed => riscvSignedDelta
  | .psi => riscvPsiDelta
  | .double => riscvDoubleDelta
  | .psi2 => riscvPsi2Delta
  | .neg => riscvNegDelta
  | .add => riscvAddDelta

def callOffset (n : Site) := riscvCalls[n.val]'n.isLt
def startOffset (n : Nat) := if n = 0 then 34 else (riscvCalls[n-1]?.getD 0) + 4

def jump (n : Site) : Crypto.X25519.Invert.RISCV64.Op :=
  .core (.core (.core (.core (.jal 1 (BitVec.ofInt 64 (delta (op n).callee - callOffset n))))))
def block (n : Site) := setup (op n) ++ [jump n]
def body := (List.finRange 12).flatMap block
theorem partition : riscvInstructions.mapM decodeChunk = some (start ++ body ++ finish) := by
  decide +kernel

#print axioms partition
end Crypto.BlsClearCofactor.RISCV64

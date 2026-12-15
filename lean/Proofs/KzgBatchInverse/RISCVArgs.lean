import Proofs.KzgBatchInverse.RISCVStep
import Proofs.KzgBatchInverse.Site
import Proofs.BlsG1Mul.RISCVStandardCall

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Kzg.BatchInverse.Image
set_option maxRecDepth 19000
set_option maxHeartbeats 3500000

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

def site : Site → Nat
  | .forward => 150
  | .invert => 178
  | .output => 254
  | .suffix => 288

def startPC : Site → Nat
  | .forward => 144
  | .invert => 174
  | .output => 248
  | .suffix => 282

def argSize : Site → Nat
  | .forward => 6
  | .invert => 4
  | .output => 6
  | .suffix => 6

def delta (c : Site) := match c with
  | .invert => riscvInverseDelta
  | _ => riscvMulDelta

def callCode : Site → List Op
  | .forward => forwardCall
  | .invert => inverseCall
  | .output => outputCall
  | .suffix => suffixCall

def arguments : Site → List Op
  | .forward => forwardArgs
  | .invert => inverseArgs
  | .output => outputArgs
  | .suffix => suffixArgs

def argCode : Site → List Op
  | .forward => [scalar (.add 10 0 2) 2,
      scalar (.add 11 0 21) 2,
      scalar (.addi 12 2 32) 2]
  | .invert => [scalar (.add 10 0 2) 2,
      scalar (.addi 11 2 32) 2]
  | .output => [scalar (.add 10 0 22) 2,
      scalar (.addi 11 2 32) 2,
      scalar (.add 12 0 2) 2]
  | .suffix => [scalar (.addi 10 2 32) 2,
      scalar (.add 11 0 21) 2,
      scalar (.add 12 0 2) 2]

theorem arg_bytes (c : Site) : arguments c = argCode c := by cases c <;> decide +kernel

theorem call_bytes (c : Site) :
    callCode c = [linkedCall (delta c) (site c)] := by
  cases c <;> decide +kernel

def prepared (c : Site) (s : CPU) :=
  let sp := s.reg 2#5
  let t := (s.put 10 (c.first sp (s.reg 22#5))).put 11 (c.second sp (s.reg 21#5))
  let u := match c with | .invert => t | _ => t.put 12 (c.third sp (s.reg 12#5))
  u.advance (argSize c)

theorem prepare_effect (c : Site) (s : CPU) : execute (arguments c) s = prepared c s := by
  rw [arg_bytes]
  cases c <;> simp (config := {decide := true}) [prepared,Site.first,Site.second,Site.third,argCode,
    argSize,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.RISCV64

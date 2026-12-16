import Proofs.KzgFft.RISCVOperations
import Proofs.KzgFft.Operands

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Kzg.Fft.Image
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6400000
open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op scalar runCode)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

def site : Field → Nat
  | .mul => 132
  | .sub => 150
  | .add => 164
  | .double => 250
  | .scale => 266

def startPC : Field → Nat
  | .mul => 118
  | .sub => 136
  | .add => 154
  | .double => 244
  | .scale => 256

def argSize : Field → Nat
  | .mul => 14
  | .sub => 14
  | .add => 10
  | .double => 6
  | .scale => 10

def delta : Field → Int
  | .mul => riscvMulDelta
  | .sub => riscvSubDelta
  | .add => riscvAddDelta
  | .double => riscvAddDelta
  | .scale => riscvMulDelta

def arguments : Field → List Op
  | .mul => productArgs
  | .sub => diffArgs
  | .add => sumArgs
  | .double => doubleArgs
  | .scale => scaleArgs

def callCode : Field → List Op
  | .mul => productCall
  | .sub => diffCall
  | .add => sumCall
  | .double => doubleCall
  | .scale => scaleCall

theorem call_bytes (c : Field) :
    callCode c = [.core (linkedCall (delta c) (site c))] := by
  cases c <;> decide +kernel

def first (s : CPU) : Field → BitVec 64
  | .mul => (s.reg 25#5 <<< 5) + s.reg 9#5
  | .sub => (s.reg 24#5 <<< 5) + s.reg 9#5
  | .add => (s.reg 24#5 <<< 5) + s.reg 9#5
  | .double => s.reg 2#5
  | .scale => (s.reg 23#5 <<< 5) + s.reg 9#5

def second (s : CPU) : Field → BitVec 64
  | .mul => (s.reg 29#5 <<< 5) + s.reg 19#5
  | .sub => s.reg 2#5
  | .add => s.reg 2#5
  | .double => s.reg 2#5
  | .scale => s.reg 2#5 + 32#64

def third (s : CPU) : Field → BitVec 64
  | .mul => s.reg 2#5
  | .sub => (s.reg 25#5 <<< 5) + s.reg 9#5
  | .add => s.reg 2#5 + 32#64
  | .double => s.reg 2#5 + 32#64
  | .scale => s.reg 2#5

def Prepared (c : Field) (s t : CPU) : Prop :=
  t.reg 10#5 = first s c ∧ t.reg 11#5 = second s c ∧ t.reg 12#5 = third s c ∧
  t.pc = s.pc + BitVec.ofNat 64 (argSize c) ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧
  t.reg 25#5 = s.reg 25#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 ∧ t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 ∧ t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧ t.reg 24#5 = s.reg 24#5

theorem prepare_effect (c : Field) (s : CPU) : Prepared c s (runCode (arguments c) s) := by
  cases c <;> simp (config := {decide := true}) [Prepared,first,second,third,argSize,
    arguments,productArgs_bytes,productArgsOps,diffArgs_bytes,diffArgsOps,sumArgs_bytes,sumArgsOps,doubleArgs_bytes,doubleArgsOps,scaleArgs_bytes,scaleArgsOps,
    runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

end Crypto.Kzg.Fft.RISCV64

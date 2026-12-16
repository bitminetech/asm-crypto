import Proofs.KzgQuotientInDomain.RISCVLatch
import Proofs.KzgQuotientInDomain.Site

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Kzg.QuotientInDomain.Image
set_option maxRecDepth 22000
set_option maxHeartbeats 6400000
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

def site : Site → Nat
  | .sub => 72
  | .mul => 86
  | .batch => 110
  | .diff => 148
  | .scale => 158
  | .weight => 172
  | .add => 182

def startPC : Site → Nat
  | .sub => 62
  | .mul => 76
  | .batch => 98
  | .diff => 132
  | .scale => 152
  | .weight => 162
  | .add => 176

def argSize : Site → Nat
  | .sub => 10
  | .mul => 10
  | .batch => 12
  | .diff => 16
  | .scale => 6
  | .weight => 10
  | .add => 6

def delta : Site → Int
  | .sub => riscvSubDelta
  | .mul => riscvMulDelta
  | .batch => riscvBatchDelta
  | .diff => riscvSubDelta
  | .scale => riscvMulDelta
  | .weight => riscvMulDelta
  | .add => riscvAddDelta

def arguments : Site → List Op
  | .sub => subArgs
  | .mul => mulArgs
  | .batch => batchArgs
  | .diff => diffArgs
  | .scale => scaleArgs
  | .weight => weightArgs
  | .add => addArgs

def callCode : Site → List Op
  | .sub => subCall
  | .mul => mulCall
  | .batch => batchCall
  | .diff => diffCall
  | .scale => scaleCall
  | .weight => weightCall
  | .add => addCall

theorem call_bytes (c : Site) :
    callCode c = [linkedCall (delta c) (site c)] := by
  cases c <;> decide +kernel

def first (s : CPU) : Site → BitVec 64
  | .sub => s.reg 18#5
  | .mul => s.reg 18#5
  | .batch => s.reg 22#5
  | .diff => (s.reg 24#5 <<< 5) + s.reg 19#5
  | .scale => s.reg 2#5
  | .weight => s.reg 2#5 + 32#64
  | .add => s.reg 9#5

def second (s : CPU) : Site → BitVec 64
  | .sub => (s.reg 24#5 <<< 5) + s.reg 21#5
  | .mul => s.reg 2#5
  | .batch => s.pc + 7158#64
  | .diff => s.reg 20#5
  | .scale => s.reg 25#5
  | .weight => (s.reg 24#5 <<< 5) + s.reg 23#5
  | .add => s.reg 2#5

def third (s : CPU) : Site → BitVec 64
  | .sub => s.reg 2#5
  | .mul => (s.reg 24#5 <<< 5) + s.reg 22#5
  | .batch => s.reg 23#5
  | .diff => s.reg 2#5
  | .scale => s.reg 2#5 + 32#64
  | .weight => s.reg 2#5
  | .add => s.reg 2#5 + 32#64

def Prepared (c : Site) (s t : CPU) : Prop :=
  t.reg 10#5 = first s c ∧ t.reg 11#5 = second s c ∧ t.reg 12#5 = third s c ∧
  t.pc = s.pc + BitVec.ofNat 64 (argSize c) ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧
  t.reg 25#5 = (if c = .diff then (s.reg 24#5 <<< 5) + s.reg 21#5 else s.reg 25#5) ∧
  t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 ∧ t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 ∧ t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧ t.reg 24#5 = s.reg 24#5

theorem prepare_effect (c : Site) (s : CPU) : Prepared c s (execute (arguments c) s) := by
  cases c <;> simp (config := {decide := true}) [Prepared,first,second,third,argSize,
    arguments,subArgs_bytes,subArgsOps,mulArgs_bytes,mulArgsOps,batchArgs_bytes,batchArgsOps,diffArgs_bytes,diffArgsOps,scaleArgs_bytes,scaleArgsOps,weightArgs_bytes,weightArgsOps,addArgs_bytes,addArgsOps,
    execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

end Crypto.Kzg.QuotientInDomain.RISCV64

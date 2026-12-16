import Proofs.KzgEvaluate.RISCVLatch
import Proofs.KzgEvaluate.Site

namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Kzg.Evaluate.Image
set_option maxRecDepth 22000
set_option maxHeartbeats 6400000
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

def site : Site → Nat
  | .sub => 146
  | .batch => 170
  | .scale => 204
  | .weight => 218
  | .add => 228
  | .power => 280
  | .minus => 290
  | .factor => 300
  | .finish => 322

def startPC : Site → Nat
  | .sub => 134
  | .batch => 158
  | .scale => 192
  | .weight => 208
  | .add => 222
  | .power => 274
  | .minus => 284
  | .factor => 294
  | .finish => 316

def argSize : Site → Nat
  | .sub => 12
  | .batch => 12
  | .scale => 12
  | .weight => 10
  | .add => 6
  | .power => 6
  | .minus => 6
  | .factor => 6
  | .finish => 6

def delta : Site → Int
  | .sub => riscvSubDelta
  | .batch => riscvBatchDelta
  | .scale => riscvMulDelta
  | .weight => riscvMulDelta
  | .add => riscvAddDelta
  | .power => riscvPowerDelta
  | .minus => riscvSubDelta
  | .factor => riscvMulDelta
  | .finish => riscvMulDelta

def arguments : Site → List Op
  | .sub => subArgs
  | .batch => batchArgs
  | .scale => scaleArgs
  | .weight => weightArgs
  | .add => addArgs
  | .power => powerArgs
  | .minus => minusArgs
  | .factor => factorArgs
  | .finish => finishArgs

def callCode : Site → List Op
  | .sub => subCall
  | .batch => batchCall
  | .scale => scaleCall
  | .weight => weightCall
  | .add => addCall
  | .power => powerCall
  | .minus => minusCall
  | .factor => factorCall
  | .finish => finishCall

theorem call_bytes (c : Site) :
    callCode c = [linkedCall (delta c) (site c)] := by
  cases c <;> decide +kernel

def first (s : CPU) : Site → BitVec 64
  | .sub => s.reg 19#5
  | .batch => s.reg 21#5
  | .scale => (s.reg 23#5 <<< 5) + s.reg 18#5
  | .weight => s.reg 2#5
  | .add => s.reg 9#5
  | .power => s.reg 19#5
  | .minus => s.reg 2#5
  | .factor => s.reg 9#5
  | .finish => s.reg 2#5

def second (s : CPU) : Site → BitVec 64
  | .sub => (s.reg 23#5 <<< 5) + s.reg 20#5
  | .batch => s.pc + 7498#64
  | .scale => (s.reg 23#5 <<< 5) + s.reg 20#5
  | .weight => (s.reg 23#5 <<< 5) + s.reg 22#5
  | .add => s.reg 2#5 + 64#64
  | .power => s.reg 2#5 + 64#64
  | .minus => s.reg 20#5
  | .factor => s.reg 2#5 + 64#64
  | .finish => s.reg 2#5 + 64#64

def third (s : CPU) : Site → BitVec 64
  | .sub => (s.reg 23#5 <<< 5) + s.reg 21#5
  | .batch => s.reg 22#5
  | .scale => s.reg 2#5
  | .weight => s.reg 2#5 + 64#64
  | .add => s.reg 2#5
  | .power => s.reg 2#5
  | .minus => s.reg 2#5 + 64#64
  | .factor => s.reg 2#5
  | .finish => s.reg 9#5

def Prepared (c : Site) (s t : CPU) : Prop :=
  t.reg 10#5 = first s c ∧ t.reg 11#5 = second s c ∧ t.reg 12#5 = third s c ∧
  t.pc = s.pc + BitVec.ofNat 64 (argSize c) ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧
  t.reg 25#5 = s.reg 25#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 ∧ t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 ∧ t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧ t.reg 24#5 = s.reg 24#5

theorem prepare_effect (c : Site) (s : CPU) : Prepared c s (execute (arguments c) s) := by
  cases c <;> simp (config := {decide := true}) [Prepared,first,second,third,argSize,
    arguments,subArgs_bytes,subArgsOps,batchArgs_bytes,batchArgsOps,scaleArgs_bytes,scaleArgsOps,weightArgs_bytes,weightArgsOps,addArgs_bytes,addArgsOps,powerArgs_bytes,powerArgsOps,minusArgs_bytes,minusArgsOps,factorArgs_bytes,factorArgsOps,finishArgs_bytes,finishArgsOps,
    execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc] <;> exact BitVec.add_comm _ _

end Crypto.Kzg.Evaluate.RISCV64

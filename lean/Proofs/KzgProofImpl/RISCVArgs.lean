import Proofs.KzgProofImpl.RISCVLatch
import Proofs.KzgProofImpl.Operands

namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Kzg.ProofImpl.Image
set_option maxRecDepth 22000
set_option maxHeartbeats 6400000
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

def site : Site → Nat
  | .shift => 92
  | .den => 112
  | .batch => 148
  | .scale => 262

def startPC : Site → Nat
  | .shift => 72
  | .den => 96
  | .batch => 124
  | .scale => 232

def argSize : Site → Nat
  | .shift => 20
  | .den => 16
  | .batch => 24
  | .scale => 30

def delta : Site → Int
  | .shift => riscvSubDelta
  | .den => riscvSubDelta
  | .batch => riscvBatchDelta
  | .scale => riscvMulDelta

def arguments : Site → List Op
  | .shift => shiftArgs
  | .den => denArgs
  | .batch => batchArgs
  | .scale => scaleArgs

def callCode : Site → List Op
  | .shift => shiftCall
  | .den => denCall
  | .batch => batchCall
  | .scale => scaleCall

theorem call_bytes (c : Site) :
    callCode c = [linkedCall (delta c) (site c)] := by
  cases c <;> decide +kernel

def first (s : CPU) : Site → BitVec 64
  | .shift => s.reg 18#5 + (s.reg 23#5 <<< 5)
  | .den => s.reg 20#5 + s.reg 24#5
  | .batch => s.reg 20#5 + 262144#64
  | .scale => s.reg 20#5 + 131072#64 + s.reg 24#5

def second (s : CPU) : Site → BitVec 64
  | .shift => s.reg 22#5
  | .den => s.reg 19#5
  | .batch => s.pc + 6860#64
  | .scale => s.reg 20#5 + 393216#64 + s.reg 24#5

def third (s : CPU) : Site → BitVec 64
  | .shift => s.reg 20#5 + 131072#64 + (s.reg 23#5 <<< 5)
  | .den => s.reg 20#5 + 262144#64 + s.reg 24#5
  | .batch => s.reg 20#5 + 393216#64
  | .scale => s.reg 20#5 + 524288#64 + s.reg 24#5

def Prepared (c : Site) (s t : CPU) : Prop :=
  t.reg 10#5 = first s c ∧ t.reg 11#5 = second s c ∧ t.reg 12#5 = third s c ∧
  t.pc = s.pc + BitVec.ofNat 64 (argSize c) ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧
  t.reg 25#5 = s.reg 25#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 ∧ t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 ∧ t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧ t.reg 24#5 = if c = .shift then s.reg 23#5 <<< 5 else s.reg 24#5

theorem prepare_effect (c : Site) (s : CPU) : Prepared c s (execute (arguments c) s) := by
  cases c <;> simp (config := {decide := true}) [Prepared,first,second,third,argSize,
    arguments,shiftArgs_bytes,shiftArgsOps,denArgs_bytes,denArgsOps,batchArgs_bytes,batchArgsOps,scaleArgs_bytes,scaleArgsOps,
    execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

end Crypto.Kzg.ProofImpl.RISCV64

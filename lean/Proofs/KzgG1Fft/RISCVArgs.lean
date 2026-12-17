import Proofs.KzgG1Fft.RISCVOperations
import Proofs.KzgG1Fft.Site

namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Kzg.G1Fft.Image
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6400000
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

def site : Site → Nat
  | .canonical => 108
  | .mul => 118
  | .neg => 126
  | .diff => 136
  | .sum => 146

def startPC : Site → Nat
  | .canonical => 108
  | .mul => 112
  | .neg => 122
  | .diff => 130
  | .sum => 140

def argSize : Site → Nat
  | .canonical => 0
  | .mul => 6
  | .neg => 4
  | .diff => 6
  | .sum => 6

def delta : Site → Int
  | .canonical => riscvCanonicalDelta
  | .mul => riscvMulDelta
  | .neg => riscvNegDelta
  | .diff => riscvAddDelta
  | .sum => riscvAddDelta

def arguments : Site → List Op
  | .canonical => []
  | .mul => productArgs
  | .neg => negArgs
  | .diff => diffArgs
  | .sum => sumArgs

def callCode : Site → List Op
  | .canonical => canonicalCall
  | .mul => productCall
  | .neg => negCall
  | .diff => diffCall
  | .sum => sumCall

theorem call_bytes (c : Site) :
    callCode c = [linkedCall (delta c) (site c)] := by
  cases c <;> decide +kernel

def first (s : CPU) : Site → BitVec 64
  | .canonical => s.reg 10#5
  | .mul => s.reg 25#5
  | .neg => s.reg 2#5
  | .diff => s.reg 24#5
  | .sum => s.reg 24#5

def second (s : CPU) : Site → BitVec 64
  | .canonical => s.reg 11#5
  | .mul => s.reg 2#5 + 288#64
  | .neg => s.reg 2#5 + 144#64
  | .diff => s.reg 2#5 + 144#64
  | .sum => s.reg 2#5

def third (s : CPU) : Site → BitVec 64
  | .canonical => s.reg 12#5
  | .mul => s.reg 2#5
  | .neg => s.reg 12#5
  | .diff => s.reg 25#5
  | .sum => s.reg 2#5 + 144#64

def Prepared (c : Site) (s t : CPU) : Prop :=
  t.reg 10#5 = first s c ∧ t.reg 11#5 = second s c ∧ t.reg 12#5 = third s c ∧
  t.pc = s.pc + BitVec.ofNat 64 (argSize c) ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧
  t.reg 25#5 = s.reg 25#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 ∧ t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 ∧ t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧ t.reg 24#5 = s.reg 24#5

theorem prepare_effect (c : Site) (s : CPU) : Prepared c s (execute (arguments c) s) := by
  cases c <;> simp (config := {decide := true}) [Prepared,first,second,third,argSize,
    arguments,productArgs_bytes,productArgsOps,negArgs_bytes,negArgsOps,diffArgs_bytes,diffArgsOps,sumArgs_bytes,sumArgsOps,
    execute,Op.step,Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

end Crypto.Kzg.G1Fft.RISCV64

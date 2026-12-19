import Proofs.KzgVerifyImpl.RISCVArrival

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

namespace Crypto.Kzg.VerifyImpl.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)


open Crypto.KzgVerifyImpl.Image


inductive Chunk where
  | key | generator | one | h | realH | q | realQ
  deriving DecidableEq

def Chunk.setup : Chunk → List Op
  | .key => startKey
  | .generator => startGenerator
  | .one => startOne 96 104
  | .h => startTwist 162 152
  | .realH => startOne 196 344
  | .q => startTwist 314 584
  | .realQ => startOne 348 776

def Chunk.start : Chunk → Nat
  | .key => 262
  | .generator => 62
  | .one => 96
  | .h => 162
  | .realH => 196
  | .q => 314
  | .realQ => 348

def Chunk.body : Chunk → Nat
  | .key => 272
  | .generator => 78
  | .one => 114
  | .h => 178
  | .realH => 214
  | .q => 330
  | .realQ => 366

def Chunk.finish : Chunk → Nat
  | .key => 290
  | .generator => 96
  | .one => 132
  | .h => 196
  | .realH => 232
  | .q => 348
  | .realQ => 384

def Chunk.words : Chunk → Nat
  | .key => 18
  | .generator => 12
  | .one => 6
  | .h => 24
  | .realH => 6
  | .q => 24
  | .realQ => 6

def Chunk.shift : Chunk → Nat
  | .key => 440
  | .generator => 8
  | .one => 104
  | .h => 152
  | .realH => 344
  | .q => 584
  | .realQ => 776

def Chunk.input : Chunk → Addr → CPU → Addr
  | .key => fun _ s => s.reg 18#5 + 144#64
  | .generator => fun base _ => base + 7984#64
  | .one => fun base _ => base + 7552#64
  | .h => fun base _ => base + 7792#64
  | .realH => fun base _ => base + 7552#64
  | .q => fun base _ => base + 7792#64
  | .realQ => fun base _ => base + 7552#64

def Chunk.output (c : Chunk) (s : CPU) : Addr := s.reg 20#5 + BitVec.ofNat 64 c.shift

theorem setup_checked (c : Chunk) :
    checkFragment c.start c.setup = true := by
  cases c <;> decide +kernel

structure Started (base : Addr) (c : Chunk) (s t : CPU) : Prop where
  src : t.reg 29#5 = c.input base s
  dst : t.reg 30#5 = c.output s
  mem : t.mem = s.mem
  pc : t.pc = base + BitVec.ofNat 64 c.body
  stack : t.reg 2#5 = s.reg 2#5
  key : t.reg 9#5 = s.reg 9#5
  msg : t.reg 18#5 = s.reg 18#5
  sig : t.reg 19#5 = s.reg 19#5
  work : t.reg 20#5 = s.reg 20#5
  valid : t.reg 21#5 = s.reg 21#5
  pool : t.reg 5#5 = (if c == .generator then base + 7984#64 else if c == .h || c == .q then base + 7792#64 else s.reg 5#5)
  count : t.reg 7#5 = BitVec.ofNat 64 c.words

theorem setup_effect (base : Addr) (c : Chunk) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 c.start) :
    Started base c s (execute c.setup s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Chunk.setup,Chunk.input,Chunk.output,Chunk.shift,Chunk.body,Chunk.words,pc,
      startKey,startGenerator,startOne,startTwist,locate,scalar,execute,Op.step,
      Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,
      pc_put,pc_advance,BitVec.add_assoc]

#print axioms setup_checked
#print axioms setup_effect

end Crypto.Kzg.VerifyImpl.RISCV64

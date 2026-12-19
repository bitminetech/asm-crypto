import Proofs.BlsCoreVerifyPoint.RISCVWordReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)


open Crypto.BlsCoreVerifyPoint.Image


inductive Chunk where
  | key | generator | one

def Chunk.setup : Chunk → List Op
  | .key => startKey
  | .generator => startGenerator
  | .one => startOne

def Chunk.start : Chunk → Nat
  | .key => 70
  | .generator => 132
  | .one => 166

def Chunk.body : Chunk → Nat
  | .key => 78
  | .generator => 148
  | .one => 184

def Chunk.finish : Chunk → Nat
  | .key => 96
  | .generator => 166
  | .one => 202

def Chunk.words : Chunk → Nat
  | .key => 18
  | .generator => 12
  | .one => 6

def Chunk.shift : Chunk → Nat
  | .key => 584
  | .generator => 8
  | .one => 104

def Chunk.input : Chunk → Addr → CPU → Addr
  | .key => fun _ s => s.reg 9#5
  | .generator => fun base _ => base + 17584#64
  | .one => fun base _ => base + 17152#64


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
  count : t.reg 7#5 = BitVec.ofNat 64 c.words

theorem setup_effect (base : Addr) (c : Chunk) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 c.start) :
    Started base c s (execute c.setup s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Chunk.setup,Chunk.input,Chunk.output,Chunk.shift,Chunk.body,Chunk.words,pc,
      startKey,startGenerator,startOne,locate,scalar,execute,Op.step,
      Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,
      pc_put,pc_advance,BitVec.add_assoc]
  all_goals rfl

#print axioms setup_checked
#print axioms setup_effect

end Crypto.BlsCoreVerifyPoint.RISCV64

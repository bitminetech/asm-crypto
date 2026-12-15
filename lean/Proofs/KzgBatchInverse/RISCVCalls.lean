import Proofs.KzgBatchInverse.RISCVArgs

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse.Image
set_option maxRecDepth 25000
set_option maxHeartbeats 4500000

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute Op)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall call_effect)

def receiver (base : Address) (c : Site) := base + BitVec.ofInt 64 (delta c)
def link (base : Address) (c : Site) := base + BitVec.ofNat 64 (site c + 4)

theorem position (c : Site) : startPC c + argSize c = site c := by cases c <;> rfl

def entered (c : Site) (s : CPU) := execute [linkedCall (delta c) (site c)] (prepared c s)

theorem invoke (c : Site) (s : CPU) :
    execute (arguments c ++ callCode c) s = entered c s := by
  rw [append_ops,prepare_effect,call_bytes];rfl

structure Entered (base : Address) (c : Site) (s t : CPU) : Prop where
  pc : t.pc = receiver base c
  stack : t.reg 2#5 = s.reg 2#5
  first : t.reg 10#5 = c.first (s.reg 2#5) (s.reg 22#5)
  second : t.reg 11#5 = c.second (s.reg 2#5) (s.reg 21#5)
  third : t.reg 12#5 = c.third (s.reg 2#5) (s.reg 12#5)
  dest : t.reg 9#5 = s.reg 9#5
  source : t.reg 18#5 = s.reg 18#5
  count : t.reg 19#5 = s.reg 19#5
  index : t.reg 20#5 = s.reg 20#5
  input : t.reg 21#5 = s.reg 21#5
  output : t.reg 22#5 = s.reg 22#5
  returnPC : t.reg 1#5 = link base c
  mem : t.mem = s.mem

theorem entered_effect (base : Address) (c : Site) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (startPC c)) :
    Entered base c s (entered c s) := by
  cases c <;> simp only [startPC] at pc <;> constructor <;>
    simp (config := {decide := true}) [entered,receiver,link,site,delta,prepared,
      Site.first,Site.second,Site.third,argSize,
      linkedCall,riscvMulDelta,riscvInverseDelta,execute,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,
      pc,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.RISCV64

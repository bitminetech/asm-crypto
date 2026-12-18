import Proofs.BlsFp2Mul.RISCVCopy
import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsG2Uncompress.RISCVEntry


import Proofs.BlsAggregate.RISCVCapture
import Proofs.BlsAggregate.RISCVFragments

namespace Crypto.BlsAggregate.RISCV64

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

open Crypto.BlsAggregate.Image
open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy copyLoop)

inductive OneSite where
  | infinityX | infinityY

def OneSite.offset : OneSite → Nat
  | .infinityX => 74
  | .infinityY => 126

def OneSite.low : OneSite → Addr
  | .infinityX => -98#64
  | .infinityY => -150#64

def OneSite.destination : OneSite → CPU → Addr
  | .infinityX => fun s => s.reg 2#5
  | .infinityY => fun s => s.reg 2#5 + 96#64

def OneSite.destOp : OneSite → Op
  | .infinityX => move 30 2
  | .infinityY => scalar (.addi 30 2 96) 4

def OneSite.setup (site : OneSite) : List Op :=
  [scalar (.auipc 29 0x6000) 4, scalar (.addi 29 29 site.low) 4,
   scalar (.addi 29 29 56) 4, site.destOp, scalar (.addi 7 0 6) 2]

def OneSite.code (site : OneSite) : List Op := site.setup ++ copyLoop

theorem one_code (site : OneSite) : span (if site.offset = 74 then 20 else 37) 11 = site.code := by cases site <;> decide +kernel

structure Ready (site : OneSite) (base : Addr) (s t : CPU) : Prop where
  source : t.reg 29#5 = base + BitVec.ofNat 64 riscvOneDelta.toNat
  dest : t.reg 30#5 = site.destination s
  count : t.reg 7#5 = 6#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem

set_option maxRecDepth 15000 in
theorem setup_effect (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : Ready site base s (execute site.setup s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [OneSite.setup, OneSite.destOp, OneSite.low, OneSite.offset,
      OneSite.destination, execute, scalar, move, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, reg_put, reg_advance, BitVec.add_assoc, pc]

set_option maxHeartbeats 3000000 in
theorem store_one (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6)) :
    let t := execute site.setup s
    (runCopy t 6).mem = copyWords s.mem (site.destination s) (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6 ∧
      (runCopy t 6).reg 2#5 = s.reg 2#5 := by
  let t := execute site.setup s
  have setup := setup_effect site base s pc
  have src := setup.source
  change t.reg 29#5 = _ at src
  have dst := setup.dest
  have count := setup.count
  have stack := setup.stack
  have mem := setup.memory
  change t.reg 30#5 = _ at dst
  change t.reg 7#5 = 6#64 at count
  change t.reg 2#5 = s.reg 2#5 at stack
  change t.mem = s.mem at mem
  have facts := Crypto.BlsFp2Mul.RISCV64.copy_six t count (by simpa [target, dst] using destValid)
    (by simpa [source, src] using sourceValid)
    (Or.inr (by simpa [target, source, dst, src] using separate)) 6 (by decide)
  refine ⟨?_, facts.stack.trans stack⟩
  simpa [target, source, dst, src, mem] using facts.memory

#print axioms one_code
#print axioms setup_effect
#print axioms store_one

end Crypto.BlsAggregate.RISCV64

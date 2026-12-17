import Proofs.BlsFp2Mul.RISCVCopy
import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsG2Uncompress.RISCVEntry

set_option maxRecDepth 30000

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy copyLoop)

inductive OneSite where
  | infinityX | infinityY | finiteZ

def OneSite.offset : OneSite → Nat
  | .infinityX => 0xac
  | .infinityY => 0xe0
  | .finiteZ => 0x186

def OneSite.low : OneSite → Addr
  | .infinityX => 1996#64
  | .infinityY => 1944#64
  | .finiteZ => 1778#64

def OneSite.destination : OneSite → CPU → Addr
  | .infinityX => fun s => s.reg 18#5
  | .infinityY => fun s => s.reg 18#5 + 96#64
  | .finiteZ => fun s => s.reg 2#5 + 192#64

def OneSite.destOp : OneSite → Op
  | .infinityX => move 30 18
  | .infinityY => insn (.addi 30 18 96) 4
  | .finiteZ => insn (.addi 30 2 192) 4

def OneSite.setup (site : OneSite) : List Op :=
  [insn (.auipc 29 0x7000) 4, insn (.addi 29 29 site.low) 4,
   insn (.addi 29 29 56) 4, site.destOp, insn (.addi 7 0 6) 2]

def OneSite.code (site : OneSite) : List Op := site.setup ++ copyLoop

theorem one_code (site : OneSite) : site.code <:+: code := by cases site <;> decide +kernel

structure Ready (site : OneSite) (base : Addr) (s t : CPU) : Prop where
  source : t.reg 29#5 = base + BitVec.ofNat 64 riscvOneDelta
  dest : t.reg 30#5 = site.destination s
  count : t.reg 7#5 = 6#64
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem

set_option maxRecDepth 15000 in
theorem setup_effect (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : Ready site base s (execute site.setup s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [OneSite.setup, OneSite.destOp, OneSite.low, OneSite.offset,
      OneSite.destination, execute, insn, move, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, reg_put, reg_advance, BitVec.add_assoc, pc]

set_option maxHeartbeats 3000000 in
theorem store_one (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6)) :
    let t := execute site.setup s
    (runCopy t 6).mem = copyWords s.mem (site.destination s) (base + BitVec.ofNat 64 riscvOneDelta) 6 ∧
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

theorem stored_one_bytes (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6)) :
    (Crypto.BlsFpNeg.ARM64.readWords (runCopy (execute site.setup s) 6).mem (site.destination s)).bytes =
      (Crypto.BlsFpNeg.ARM64.readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes := by
  rw [(store_one site base s pc sourceValid destValid separate).1]
  exact congrArg Crypto.BlsFpNeg.Words.bytes (Crypto.BlsG1Uncompress.ARM64.copied_field _ _ _)

theorem stored_one_outside (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6).Valid)
    (destValid : (copiedRegion (site.destination s) 6).Valid)
    (separate : (copiedRegion (site.destination s) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6))
    (p : Addr) (outside : ¬(copiedRegion (site.destination s) 6).Contains p) :
    (runCopy (execute site.setup s) 6).mem.cells p = s.mem.cells p := by
  rw [(store_one site base s pc sourceValid destValid separate).1]
  exact Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ destValid p outside

#print axioms one_code
#print axioms setup_effect
#print axioms store_one
#print axioms stored_one_bytes
#print axioms stored_one_outside

end Crypto.BlsG2Uncompress.RISCV64

import Proofs.BlsG1Uncompress.RISCVNegStandardGrants

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFpAdd.RISCV64.Standard (Readable)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)

def negPool (base : Addr) : Addr := negStandardTarget base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset

structure NegStandardPlacement (base : Addr) (s : CPU) where
  upper : (s.reg 2#5).toNat + 192 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  inputRead : ∀ p, (Region.mk (s.reg 2#5 + 144#64) 48).Contains p → s.mem.canRead p 1 = true
  resultWrite : ∀ p, (Region.mk (s.reg 2#5 + 48#64) 48).Contains p → s.mem.canWrite p 1 = true
  code : Crypto.P256.ModAdd.RISCV64.Linked.Loaded Crypto.BlsFpNeg.StandardImage.riscvInstructions (negStandardTarget base) s.mem
  codeAlign : (negStandardTarget base).toNat % 2 = 0
  executable : s.mem.canExec (negStandardTarget base) (Crypto.Keccak256.byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2) = true
  pool : Readable ⟨negPool base, 48⟩ s.mem
  poolAlign : (negPool base).toNat % 8 = 0
  constants : memoryWords s (negPool base) = Crypto.BlsFpNeg.modulusWords
  inputBound : (memoryWords s (s.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus
  resultPool : (Region.mk (s.reg 2#5 + 48#64) 48).Disjoint (Region.mk (negPool base) 48)

attribute [local irreducible] negStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute memoryWords

theorem neg_standard_placement {base : Addr} {s : CPU} (h : NegStandardPlacement base s) :
    NegLocal (negStandardTarget base) (negStandardEntered base s) := by
  have regs := neg_standard_entered base s
  have geo := neg_standard_geometry base s h.upper
  have align := neg_standard_alignment base s h.stackAlign h.upper
  have mem : memoryWords (negStandardEntered base s) = memoryWords s := by
    funext p; unfold memoryWords; rw [regs.2.2.2.2.2]
  refine {
    pc := regs.1
    code := ?_
    baseAligned := h.codeAlign
    executable := ?_
    input := ⟨geo.1, ?_⟩
    pool := ?_
    resultValid := geo.2.1
    resultWrite := ?_
    inputAligned := align.1
    resultAligned := align.2
    poolAligned := ?_
    constants := ?_
    inputBound := ?_
    resultPool := ?_ }
  · simpa only [regs.2.2.2.2.2] using h.code
  · simpa only [regs.2.2.2.2.2] using h.executable
  · intro p hit; rw [regs.2.2.2.2.2]; apply h.inputRead; simpa only [regs.2.2.2.1] using hit
  · simpa only [regs.1, regs.2.2.2.2.2, negPool] using h.pool
  · intro p hit; rw [regs.2.2.2.2.2]; apply h.resultWrite; simpa only [regs.2.2.2.2.1] using hit
  · simpa only [regs.1, negPool] using h.poolAlign
  · simpa only [regs.1, mem, negPool] using h.constants
  · simpa only [regs.2.2.2.1, mem] using h.inputBound
  · simpa only [regs.1, regs.2.2.2.2.1, negPool] using h.resultPool

end Crypto.BlsG1Uncompress.RISCV64

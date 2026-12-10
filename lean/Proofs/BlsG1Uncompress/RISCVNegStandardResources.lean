import Proofs.BlsG1Uncompress.RISCVNegStandardPlacement
import Proofs.BlsG1Uncompress.RISCVExtendedFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFpAdd.RISCV64.Standard (Readable)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)

structure NegStandardResources (base : Addr) (s : CPU) where
  upper : (s.reg 2#5).toNat + 192 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  sourceRead : ∀ p, (Region.mk (s.reg 2#5 + 48#64) 48).Contains p → s.mem.canRead p 1 = true
  destWrite : ∀ p, (Region.mk (s.reg 2#5 + 144#64) 48).Contains p → s.mem.canWrite p 1 = true
  inputRead : ∀ p, (Region.mk (s.reg 2#5 + 144#64) 48).Contains p → s.mem.canRead p 1 = true
  resultWrite : ∀ p, (Region.mk (s.reg 2#5 + 48#64) 48).Contains p → s.mem.canWrite p 1 = true
  code : Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpNeg.StandardImage.riscvInstructions (negStandardTarget base) s
  codeAlign : (negStandardTarget base).toNat % 2 = 0
  executable : s.mem.canExec (negStandardTarget base) (Crypto.Keccak256.byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2) = true
  pool : Readable ⟨negPool base, 48⟩ s.mem
  poolAlign : (negPool base).toNat % 8 = 0
  constants : memoryWords s (negPool base) = Crypto.BlsFpNeg.modulusWords
  constantsReadonly : ∀ i < 48, let p := s.mem.perm (negPool base + BitVec.ofNat 64 i); (p.w && !p.x) = false
  resultPool : (Region.mk (s.reg 2#5 + 48#64) 48).Disjoint (Region.mk (negPool base) 48)

theorem neg_standard_resources_after {base : Addr} {s t : CPU} {events : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (h : NegStandardResources base s) (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (bounded : (memoryWords t (t.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus) :
    NegStandardPlacement base t := by
  have constants := run.readonly_limbs (negPool base) h.constantsReadonly
  have image := run.keeps_executable_image h.code h.executable
  refine {
    upper := ?_
    stackAlign := ?_
    inputRead := ?_
    resultWrite := ?_
    code := ?_
    codeAlign := h.codeAlign
    executable := image.2
    pool := ⟨h.pool.extent, ?_⟩
    poolAlign := h.poolAlign
    constants := ?_
    inputBound := bounded
    resultPool := ?_ }
  · simpa only [stack] using h.upper
  · simpa only [stack] using h.stackAlign
  · intro p hit; exact run.keeps_read_byte p (h.inputRead p (by simpa only [stack] using hit))
  · intro p hit; exact run.keeps_write p 1 (h.resultWrite p (by simpa only [stack] using hit))
  · exact image.1
  · intro p hit; exact run.keeps_read_byte p (h.pool.read p hit)
  · change Crypto.BlsFpMul.RISCV64.readLimbs t.mem (negPool base) = _
    rw [constants]
    exact h.constants
  · simpa only [stack] using h.resultPool


theorem neg_resources_preserved {base : Addr} {s t : CPU} {events : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (h : NegStandardResources base s) (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (stack : t.reg 2#5 = s.reg 2#5) : NegStandardResources base t := by
  have constants := run.readonly_limbs (negPool base) h.constantsReadonly
  have image := run.keeps_executable_image h.code h.executable
  refine {
    upper := ?_
    stackAlign := ?_
    sourceRead := ?_
    destWrite := ?_
    inputRead := ?_
    resultWrite := ?_
    code := image.1
    codeAlign := h.codeAlign
    executable := image.2
    pool := ⟨h.pool.extent, ?_⟩
    poolAlign := h.poolAlign
    constants := ?_
    constantsReadonly := ?_
    resultPool := ?_ }
  · simpa only [stack] using h.upper
  · simpa only [stack] using h.stackAlign
  · intro p hit; exact run.keeps_read_byte p (h.sourceRead p (by simpa only [stack] using hit))
  · intro p hit; exact run.keeps_write p 1 (h.destWrite p (by simpa only [stack] using hit))
  · intro p hit; exact run.keeps_read_byte p (h.inputRead p (by simpa only [stack] using hit))
  · intro p hit; exact run.keeps_write p 1 (h.resultWrite p (by simpa only [stack] using hit))
  · intro p hit; exact run.keeps_read_byte p (h.pool.read p hit)
  · change Crypto.BlsFpMul.RISCV64.readLimbs t.mem (negPool base) = _
    rw [constants]; exact h.constants
  · intro i hi
    simpa only [run.perm] using h.constantsReadonly i hi
  · simpa only [stack] using h.resultPool

end Crypto.BlsG1Uncompress.RISCV64

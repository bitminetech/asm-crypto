import Proofs.BlsG1Uncompress.RISCVSqrtStandardGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSqrt.RISCV64.Standard

structure SqrtStandardPlacement (base : Addr) (s : CPU) where
  room : 1216 ≤ (s.reg 2#5).toNat
  upper : (s.reg 2#5).toNat + 192 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  workingRead : ∀ p, (sqrtStandardWorking s).Contains p → s.mem.canRead p 1 = true
  workingWrite : ∀ p, (sqrtStandardWorking s).Contains p → s.mem.canWrite p 1 = true
  stackRAM : RAMWindow (frame (sqrtStandardEntered base s)).base 1216
  inputRAM : RAMWindow (inputArea (sqrtStandardEntered base s)).base 48
  outputRAM : RAMWindow (outputArea (sqrtStandardEntered base s)).base 48
  codeAligned : (sqrtStandardTarget base).toNat % 2 = 0
  returnAligned : (sqrtStandardResume base).toNat % 2 = 0
  image : ∀ i : Image, loaded i.bytes (i.address (sqrtStandardTarget base)) s
  imagePlacement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address (sqrtStandardTarget base)) s.mem
  powerImage : Crypto.BlsFpPow.RISCV64.Standard.Code (calleeBase (sqrtStandardTarget base) 0) s
  powerPlacement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions (calleeBase (sqrtStandardTarget base) 0) s.mem
  literal : Window (exponentArea (sqrtStandardTarget base))
  pool : Window (poolArea (sqrtStandardTarget base))
  one : Window (oneArea (sqrtStandardTarget base))
  sharedApart : ∀ p, ((∃ i, (imageArea (sqrtStandardTarget base) i).Contains p) ∨
    (powerArea (sqrtStandardTarget base)).Contains p ∨ (exponentArea (sqrtStandardTarget base)).Contains p ∨
    (poolArea (sqrtStandardTarget base)).Contains p ∨ (oneArea (sqrtStandardTarget base)).Contains p) →
    ¬(sqrtStandardWorking s).Contains p
  exponentRead : ∀ p, (exponentArea (sqrtStandardTarget base)).Contains p → s.mem.canRead p 1 = true
  oneRead : ∀ p, (oneArea (sqrtStandardTarget base)).Contains p → s.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea (sqrtStandardTarget base)).Contains p → s.mem.canRead p 1 = true
  exponentMatch : (readLimbs s.mem (exponentArea (sqrtStandardTarget base)).base).value = Crypto.BlsFpSqrt.exponent
  oneMatch : (readLimbs s.mem (oneArea (sqrtStandardTarget base)).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs s.mem (poolArea (sqrtStandardTarget base)).base = Crypto.BlsFpNeg.modulusWords
  inverseMatch : s.mem.read64 ((poolArea (sqrtStandardTarget base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputReduced : (readLimbs s.mem (s.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus

attribute [local irreducible] sqrtStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem sqrt_standard_caller {base : Addr} {s : CPU} (h : SqrtStandardPlacement base s) :
    StandardSqrtCaller (sqrtStandardTarget base) (sqrtStandardEntered base s) := by
  let actual := sqrtStandardEntered base s
  have regs := sqrt_standard_entered base s
  have geo := sqrt_standard_geometry base s h.room h.upper
  have align := sqrt_standard_alignment base s h.stackAlign h.upper
  have separate : ∀ p, (scope (sqrtStandardTarget base) actual).exclusive p →
      ¬(scope (sqrtStandardTarget base) actual).shared p := by
    intro p exclusive shared
    change (outputArea actual).Contains p ∨ (frame actual).Contains p at exclusive
    have shared' : ((∃ i, (imageArea (sqrtStandardTarget base) i).Contains p) ∨
      (powerArea (sqrtStandardTarget base)).Contains p ∨ (exponentArea (sqrtStandardTarget base)).Contains p ∨
      (poolArea (sqrtStandardTarget base)).Contains p ∨ (oneArea (sqrtStandardTarget base)).Contains p) ∨
      ((inputArea actual).Contains p ∧ ¬(outputArea actual).Contains p) := by
      change (∃ i, (imageArea (sqrtStandardTarget base) i).Contains p) ∨
        (powerArea (sqrtStandardTarget base)).Contains p ∨ (exponentArea (sqrtStandardTarget base)).Contains p ∨
        (poolArea (sqrtStandardTarget base)).Contains p ∨ (oneArea (sqrtStandardTarget base)).Contains p ∨
        ((inputArea actual).Contains p ∧ ¬(outputArea actual).Contains p) at shared
      rcases shared with v | v | v | v | v | v
      · exact .inl (.inl v)
      · exact .inl (.inr (.inl v))
      · exact .inl (.inr (.inr (.inl v)))
      · exact .inl (.inr (.inr (.inr (.inl v))))
      · exact .inl (.inr (.inr (.inr (.inr v))))
      · exact .inr v
    rcases exclusive with out | stk
    · rcases shared' with fixed | ⟨_, notOut⟩
      · exact h.sharedApart p fixed (geo.2.2.2.2.2.2.2.2.2 p out)
      · exact notOut out
    · rcases shared' with fixed | ⟨input, _⟩
      · exact h.sharedApart p fixed (geo.2.2.2.2.2.2.2.1 p stk)
      · exact geo.2.2.2.2.1 p ⟨stk, input⟩
  refine {
    pc := regs.1
    codeAligned := h.codeAligned
    image := ?_
    imagePlacement := ?_
    powerImage := ?_
    powerPlacement := ?_
    returnAligned := ?_
    stackAligned := align.1
    stackAvailable := ?_
    stackRAM := h.stackRAM
    input := ⟨geo.2.1, align.2.1, h.inputRAM⟩
    output := ⟨geo.2.2.1, align.2.2, h.outputRAM⟩
    literal := h.literal
    pool := h.pool
    one := h.one
    aliases := geo.2.2.2.1
    stackInput := geo.2.2.2.2.1
    stackOutput := geo.2.2.2.2.2.1
    separated := separate
    inputRead := ?_
    stackRead := ?_
    stackWrite := ?_
    outputWrite := ?_
    exponentRead := ?_
    oneRead := ?_
    poolRead := ?_
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    inputReduced := ?_ }
  · intro i; simpa only [loaded, regs.2.2.2.2.2] using h.image i
  · intro i; simpa only [regs.2.2.2.2.2] using h.imagePlacement i
  · simpa only [Crypto.BlsFpPow.RISCV64.Standard.Code, loaded, regs.2.2.2.2.2] using h.powerImage
  · simpa only [regs.2.2.2.2.2] using h.powerPlacement
  · simpa only [regs.2.1] using h.returnAligned
  · simpa only [regs.2.2.1] using h.room
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.workingRead p (geo.2.2.2.2.2.2.2.2.1 p hit)
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.workingRead p (geo.2.2.2.2.2.2.2.1 p hit)
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.workingWrite p (geo.2.2.2.2.2.2.2.1 p hit)
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.workingWrite p (geo.2.2.2.2.2.2.2.2.2 p hit)
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.exponentRead p hit
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.oneRead p hit
  · intro p hit; rw [regs.2.2.2.2.2]; exact h.poolRead p hit
  · simpa only [regs.2.2.2.2.2] using h.exponentMatch
  · simpa only [regs.2.2.2.2.2] using h.oneMatch
  · simpa only [regs.2.2.2.2.2] using h.poolMatch
  · simpa only [regs.2.2.2.2.2] using h.inverseMatch
  · simpa only [inputValue, inputArea, regs.2.2.2.1, regs.2.2.2.2.2] using h.inputReduced

end Crypto.BlsG1Uncompress.RISCV64

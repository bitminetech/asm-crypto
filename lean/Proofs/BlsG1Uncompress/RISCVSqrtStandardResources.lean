import Proofs.BlsG1Uncompress.RISCVSqrtStandardPlacement
import Proofs.BlsG1Uncompress.RISCVStandardMixedFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSqrt.RISCV64.Standard

structure SqrtStandardResources (base : Addr) (s : CPU) where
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
  exponentReadonly : ∀ i < 48, let p := s.mem.perm ((exponentArea (sqrtStandardTarget base)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false
  oneReadonly : ∀ i < 48, let p := s.mem.perm ((oneArea (sqrtStandardTarget base)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false
  poolReadonly : ∀ i < 56, let p := s.mem.perm ((poolArea (sqrtStandardTarget base)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false

attribute [local irreducible] sqrtStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem sqrt_standard_resources_after {base : Addr} {s t : CPU} {events : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (h : SqrtStandardResources base s) (run : StandardMixedReplay base polyChildren scalarChildren s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (bounded : (readLimbs t.mem (t.reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus) :
    SqrtStandardPlacement base t := by
  have regsS := sqrt_standard_entered base s
  have regsT := sqrt_standard_entered base t
  have work : sqrtStandardWorking t = sqrtStandardWorking s := by simp only [sqrtStandardWorking, stack]
  have frameEq : frame (sqrtStandardEntered base t) = frame (sqrtStandardEntered base s) := by
    simp only [frame, Crypto.HMACSHA256.stackRegion, regsT.2.2.1, regsS.2.2.1, stack]
  have inputEq : inputArea (sqrtStandardEntered base t) = inputArea (sqrtStandardEntered base s) := by
    simp only [inputArea, regsT.2.2.2.1, regsS.2.2.2.1, stack]
  have outputEq : outputArea (sqrtStandardEntered base t) = outputArea (sqrtStandardEntered base s) := by
    simp only [outputArea, regsT.2.2.2.2.1, regsS.2.2.2.2.1, stack]
  have exponent := run.readonly_limbs (exponentArea (sqrtStandardTarget base)).base h.exponentReadonly
  have one := run.readonly_limbs (oneArea (sqrtStandardTarget base)).base h.oneReadonly
  have pool := run.readonly_limbs (poolArea (sqrtStandardTarget base)).base (fun i hi => h.poolReadonly i (by omega))
  have inverse := run.readonly_word ((poolArea (sqrtStandardTarget base)).base + 48#64) (fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.poolReadonly (48 + i.val) (by have := i.isLt; omega))
  refine {
    room := ?_
    upper := ?_
    stackAlign := ?_
    workingRead := ?_
    workingWrite := ?_
    stackRAM := ?_
    inputRAM := ?_
    outputRAM := ?_
    codeAligned := h.codeAligned
    returnAligned := h.returnAligned
    image := ?_
    imagePlacement := ?_
    powerImage := ?_
    powerPlacement := ?_
    literal := h.literal
    pool := h.pool
    one := h.one
    sharedApart := ?_
    exponentRead := ?_
    oneRead := ?_
    poolRead := ?_
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    inputReduced := bounded }
  · simpa only [stack] using h.room
  · simpa only [stack] using h.upper
  · simpa only [stack] using h.stackAlign
  · intro p hit; exact run.keeps_read p 1 (h.workingRead p (work ▸ hit))
  · intro p hit; exact run.keeps_write p 1 (h.workingWrite p (work ▸ hit))
  · simpa only [frameEq] using h.stackRAM
  · simpa only [inputEq] using h.inputRAM
  · simpa only [outputEq] using h.outputRAM
  · intro i
    exact (run.keeps_executable_image (h.image i) (h.imagePlacement i).executable).1
  · intro i
    exact ⟨(h.imagePlacement i).window, run.keeps_exec _ _ (h.imagePlacement i).executable, (h.imagePlacement i).packed⟩
  · exact (run.keeps_executable_image h.powerImage h.powerPlacement.executable).1
  · exact ⟨h.powerPlacement.window, run.keeps_exec _ _ h.powerPlacement.executable, h.powerPlacement.packed⟩
  · intro p hit inside; exact h.sharedApart p hit (work ▸ inside)
  · intro p hit; exact run.keeps_read p 1 (h.exponentRead p hit)
  · intro p hit; exact run.keeps_read p 1 (h.oneRead p hit)
  · intro p hit; exact run.keeps_read p 1 (h.poolRead p hit)
  · rw [exponent]; exact h.exponentMatch
  · rw [one]; exact h.oneMatch
  · rw [pool]; exact h.poolMatch
  · rw [inverse]; exact h.inverseMatch

end Crypto.BlsG1Uncompress.RISCV64

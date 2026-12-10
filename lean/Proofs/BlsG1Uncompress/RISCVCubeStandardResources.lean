import Proofs.BlsG1Uncompress.RISCVCubeStandardPlacement
import Proofs.BlsG1Uncompress.RISCVLinkedFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (codeRegion constantRegion poolAddress)

structure CubeStandardResources (base : Addr) (s : CPU) where
  room : 80 ≤ (s.reg 2#5).toNat
  upper : (s.reg 2#5).toNat + 192 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  workingRead : ∀ p, (cubeStandardWorking s).Contains p → s.mem.canRead p 1 = true
  workingWrite : ∀ p, (cubeStandardWorking s).Contains p → s.mem.canWrite p 1 = true
  image : Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions (cubeStandardTarget base) s
  codeValid : (codeRegion (cubeStandardTarget base)).Valid
  codeAlign : (cubeStandardTarget base).toNat % 2 = 0
  executable : s.mem.canExec (cubeStandardTarget base) (codeRegion (cubeStandardTarget base)).bytes = true
  returnAlign : (cubeStandardResume base).toNat % 2 = 0
  constantsValid : (constantRegion (cubeStandardEntered base s)).Valid
  constantsAlign : (constantRegion (cubeStandardEntered base s)).base.toNat % 8 = 0
  codeApart : ∀ p, (codeRegion (cubeStandardTarget base)).Contains p → ¬(cubeStandardWorking s).Contains p
  constantsApart : ∀ p, (constantRegion (cubeStandardEntered base s)).Contains p → ¬(cubeStandardWorking s).Contains p
  constantsRead : ∀ p, (constantRegion (cubeStandardEntered base s)).Contains p → s.mem.canRead p 1 = true
  constants : readLimbs s.mem (poolAddress (cubeStandardEntered base s)) = Crypto.BlsFpNeg.modulusWords
  inverse : s.mem.read64 (poolAddress (cubeStandardEntered base s) + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  constantsReadonly : ∀ i < 56,
    let p := s.mem.perm ((constantRegion (cubeStandardEntered base s)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false

attribute [local irreducible] cubeStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem cube_standard_constants_same (base : Addr) (s t : CPU) :
    constantRegion (cubeStandardEntered base s) = constantRegion (cubeStandardEntered base t) := by
  simp only [constantRegion, poolAddress, (cube_standard_entered base s).1, (cube_standard_entered base t).1]

theorem cube_standard_resources_after {base : Addr} {s t : CPU} {events : List (List Access)}
    {children : List (List (Array UInt8) × Addr)}
    (h : CubeStandardResources base s) (run : LinkedReplay base children s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (bounded : (readLimbs t.mem (t.reg 2#5)).value < Crypto.BlsFpNeg.modulus) :
    CubeStandardPlacement base t := by
  have work : cubeStandardWorking t = cubeStandardWorking s := by simp only [cubeStandardWorking, stack]
  have constants : constantRegion (cubeStandardEntered base t) = constantRegion (cubeStandardEntered base s) :=
    cube_standard_constants_same base t s
  have address : poolAddress (cubeStandardEntered base t) = poolAddress (cubeStandardEntered base s) := by
    simpa only [poolAddress, (cube_standard_entered base s).1, (cube_standard_entered base t).1]
  have limb := run.readonly_limbs (poolAddress (cubeStandardEntered base s)) (fun i hi => h.constantsReadonly i (by omega))
  have inverse := run.readonly_word (poolAddress (cubeStandardEntered base s) + 48#64) (fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.constantsReadonly (48 + i.val) (by have := i.isLt; omega))
  refine {
    room := ?_
    upper := ?_
    stackAlign := ?_
    workingRead := ?_
    workingWrite := ?_
    image := (run.keeps_executable_image h.image h.executable).1
    codeValid := h.codeValid
    codeAlign := h.codeAlign
    executable := run.keeps_exec _ _ h.executable
    returnAlign := h.returnAlign
    constantsValid := ?_
    constantsAlign := ?_
    codeApart := ?_
    constantsApart := ?_
    constantsRead := ?_
    constants := ?_
    inverse := ?_
    rightBound := bounded }
  · simpa only [stack] using h.room
  · simpa only [stack] using h.upper
  · simpa only [stack] using h.stackAlign
  · intro p hit; exact run.keeps_read p 1 (h.workingRead p (work ▸ hit))
  · intro p hit; exact run.keeps_write p 1 (h.workingWrite p (work ▸ hit))
  · simpa only [constants] using h.constantsValid
  · simpa only [constants] using h.constantsAlign
  · intro p hit inside; exact h.codeApart p hit (work ▸ inside)
  · intro p hit inside; exact h.constantsApart p (constants ▸ hit) (work ▸ inside)
  · intro p hit; exact run.keeps_read p 1 (h.constantsRead p (constants ▸ hit))
  · rw [address, limb]; exact h.constants
  · rw [address, inverse]; exact h.inverse

end Crypto.BlsG1Uncompress.RISCV64

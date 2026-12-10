import Proofs.BlsG1Uncompress.RISCVSquareStandardPlacement
import Proofs.BlsG1Uncompress.RISCVLinkedFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (codeRegion constantRegion poolAddress)

structure SquareStandardResources (base : Addr) (s : CPU) where
  room : 80 ≤ (s.reg 2#5).toNat
  upper : (s.reg 2#5).toNat + 192 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  workingRead : ∀ p, (squareStandardWorking s).Contains p → s.mem.canRead p 1 = true
  workingWrite : ∀ p, (squareStandardWorking s).Contains p → s.mem.canWrite p 1 = true
  image : Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions (squareStandardTarget base) s
  codeValid : (codeRegion (squareStandardTarget base)).Valid
  codeAlign : (squareStandardTarget base).toNat % 2 = 0
  executable : s.mem.canExec (squareStandardTarget base) (codeRegion (squareStandardTarget base)).bytes = true
  returnAlign : (squareStandardResume base).toNat % 2 = 0
  constantsValid : (constantRegion (squareStandardEntered base s)).Valid
  constantsAlign : (constantRegion (squareStandardEntered base s)).base.toNat % 8 = 0
  codeApart : ∀ p, (codeRegion (squareStandardTarget base)).Contains p → ¬(squareStandardWorking s).Contains p
  constantsApart : ∀ p, (constantRegion (squareStandardEntered base s)).Contains p → ¬(squareStandardWorking s).Contains p
  constantsRead : ∀ p, (constantRegion (squareStandardEntered base s)).Contains p → s.mem.canRead p 1 = true
  constants : readLimbs s.mem (poolAddress (squareStandardEntered base s)) = Crypto.BlsFpNeg.modulusWords
  inverse : s.mem.read64 (poolAddress (squareStandardEntered base s) + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  constantsReadonly : ∀ i < 56,
    let p := s.mem.perm ((constantRegion (squareStandardEntered base s)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false

attribute [local irreducible] squareStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem square_standard_constants_same (base : Addr) (s t : CPU) :
    constantRegion (squareStandardEntered base s) = constantRegion (squareStandardEntered base t) := by
  simp only [constantRegion, poolAddress, (square_standard_entered base s).1, (square_standard_entered base t).1]

theorem square_standard_resources_after {base : Addr} {s t : CPU} {events : List (List Access)}
    {children : List (List (Array UInt8) × Addr)}
    (h : SquareStandardResources base s) (run : LinkedReplay base children s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (bounded : (readLimbs t.mem (t.reg 2#5)).value < Crypto.BlsFpNeg.modulus) :
    SquareStandardPlacement base t := by
  have work : squareStandardWorking t = squareStandardWorking s := by simp only [squareStandardWorking, stack]
  have constants : constantRegion (squareStandardEntered base t) = constantRegion (squareStandardEntered base s) :=
    square_standard_constants_same base t s
  have address : poolAddress (squareStandardEntered base t) = poolAddress (squareStandardEntered base s) := by
    simpa only [poolAddress, (square_standard_entered base s).1, (square_standard_entered base t).1]
  have limb := run.readonly_limbs (poolAddress (squareStandardEntered base s)) (fun i hi => h.constantsReadonly i (by omega))
  have inverse := run.readonly_word (poolAddress (squareStandardEntered base s) + 48#64) (fun i => by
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

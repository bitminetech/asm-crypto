import Proofs.BlsG1Uncompress.RISCVAddStandardPlacement
import Proofs.BlsG1Uncompress.RISCVLinkedFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpAdd.RISCV64.Standard (codeRegion modulusRegion entryConstantAddr Readable)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

structure AddStandardResources (base : Addr) (s : CPU) where
  room : 80 ≤ (s.reg 2#5).toNat
  upper : (s.reg 2#5).toNat + 192 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  workingRead : ∀ p, (cubeStandardWorking s).Contains p → s.mem.canRead p 1 = true
  workingWrite : ∀ p, (cubeStandardWorking s).Contains p → s.mem.canWrite p 1 = true
  code : Crypto.P256.ModAdd.RISCV64.Linked.Loaded Crypto.BlsFpAdd.StandardImage.riscvInstructions (addStandardTarget base) s.mem
  codeAlign : (addStandardTarget base).toNat % 2 = 0
  executable : s.mem.canExec (addStandardTarget base) (codeRegion (addStandardTarget base)).bytes = true
  four : Readable (⟨base + BitVec.ofNat 64 riscvFourDelta, 48⟩ : Crypto.Baseline.Region) s.mem
  fourValue : (readLimbs s.mem (base + BitVec.ofNat 64 riscvFourDelta)).value = 4 * 2 ^ 384 % Crypto.BlsFpNeg.modulus
  fourAlign : (base + BitVec.ofNat 64 riscvFourDelta).toNat % 8 = 0
  fourReadonly : ∀ i < 48, let p := s.mem.perm (base + BitVec.ofNat 64 riscvFourDelta + BitVec.ofNat 64 i); (p.w && !p.x) = false
  fourBound : (readLimbs s.mem (base + BitVec.ofNat 64 riscvFourDelta)).value < Crypto.BlsFpNeg.modulus
  modulus : Readable (modulusRegion (addStandardTarget base)) s.mem
  modulusAlign : (entryConstantAddr (addStandardTarget base)).toNat % 8 = 0
  modulusReadonly : ∀ i < 48, let p := s.mem.perm (entryConstantAddr (addStandardTarget base) + BitVec.ofNat 64 i); (p.w && !p.x) = false
  constants : readLimbs s.mem (entryConstantAddr (addStandardTarget base)) = Crypto.BlsFpNeg.modulusWords

theorem add_standard_resources_after {base : Addr} {s t : CPU} {events : List (List Access)}
    {children : List (List (Array UInt8) × Addr)}
    (h : AddStandardResources base s) (run : LinkedReplay base children s events t)
    (pc : t.pc = base + 0x11a#64) (stack : t.reg 2#5 = s.reg 2#5)
    (bounded : (readLimbs t.mem (t.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus) :
    AddStandardPlacement base t := by
  have work : cubeStandardWorking t = cubeStandardWorking s := by simp only [cubeStandardWorking, stack]
  have four := run.readonly_limbs (base + BitVec.ofNat 64 riscvFourDelta) h.fourReadonly
  have modulus := run.readonly_limbs (entryConstantAddr (addStandardTarget base)) h.modulusReadonly
  have image := run.keeps_executable_image h.code h.executable
  refine {
    pc := pc
    room := ?_
    upper := ?_
    stackAlign := ?_
    workingRead := ?_
    workingWrite := ?_
    code := image.1
    codeAlign := h.codeAlign
    executable := image.2
    four := ⟨h.four.extent, ?_⟩
    fourValue := ?_
    fourAlign := h.fourAlign
    modulus := ⟨h.modulus.extent, ?_⟩
    modulusAlign := h.modulusAlign
    constants := ?_
    leftBound := bounded
    rightBound := ?_ }
  · simpa only [stack] using h.room
  · simpa only [stack] using h.upper
  · simpa only [stack] using h.stackAlign
  · intro p hit; exact run.keeps_read p 1 (h.workingRead p (work ▸ hit))
  · intro p hit; exact run.keeps_write p 1 (h.workingWrite p (work ▸ hit))
  · intro p hit; exact run.keeps_read p 1 (h.four.read p hit)
  · change (Crypto.BlsFpMul.RISCV64.readLimbs t.mem (base + BitVec.ofNat 64 riscvFourDelta)).value = _
    rw [four]; exact h.fourValue
  · intro p hit; exact run.keeps_read p 1 (h.modulus.read p hit)
  · exact modulus.trans h.constants
  · change (Crypto.BlsFpMul.RISCV64.readLimbs t.mem (base + BitVec.ofNat 64 riscvFourDelta)).value < _
    rw [four]; exact h.fourBound

end Crypto.BlsG1Uncompress.RISCV64

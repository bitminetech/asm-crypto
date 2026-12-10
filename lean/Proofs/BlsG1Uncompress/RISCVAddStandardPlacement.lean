import Proofs.BlsG1Uncompress.RISCVAddStandardReplay
import Proofs.BlsG1Uncompress.RISCVCubeStandardGeometry

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpAdd.RISCV64.Standard (codeRegion leftRegion rightRegion resultRegion modulusRegion entryConstantAddr Readable)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

structure AddStandardPlacement (base : Addr) (s : CPU) where
  pc : s.pc = base + 0x11a#64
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
  modulus : Readable (modulusRegion (addStandardTarget base)) s.mem
  modulusAlign : (entryConstantAddr (addStandardTarget base)).toNat % 8 = 0
  constants : readLimbs s.mem (entryConstantAddr (addStandardTarget base)) = Crypto.BlsFpNeg.modulusWords
  leftBound : (readLimbs s.mem (s.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus
  rightBound : (readLimbs s.mem (base + BitVec.ofNat 64 riscvFourDelta)).value < Crypto.BlsFpNeg.modulus

attribute [local irreducible] addStandardEntered Crypto.BlsFp2Sgn0.RISCV64.execute

theorem add_standard_caller {base : Addr} {s : CPU} (h : AddStandardPlacement base s) :
    StandardAddActual (addStandardTarget base) (addStandardEntered base s) := by
  have upper := h.upper
  have room := h.room
  let actual := addStandardEntered base s
  have regs := add_standard_entered base s h.pc
  have left : actual.reg 10#5 = s.reg 2#5 + 48#64 := regs.2.2.2.1
  have right : actual.reg 11#5 = base + BitVec.ofNat 64 riscvFourDelta := regs.2.2.2.2.1
  have result : actual.reg 12#5 = s.reg 2#5 + 144#64 := regs.2.2.2.2.2.1
  have mem : actual.mem = s.mem := regs.2.2.2.2.2.2
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add144 : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have sub : (s.reg 2#5 - 80#64).toNat = (s.reg 2#5).toNat - 80 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 80 h.room
  have leftValid : (leftRegion actual).Valid := by
    simp only [leftRegion, left, Crypto.Baseline.Region.Valid, add48]; omega
  have resultValid : (resultRegion actual).Valid := by
    simp only [resultRegion, result, Crypto.Baseline.Region.Valid, add144]; omega
  have leftWork : ∀ p, (leftRegion actual).Contains p → (cubeStandardWorking s).Contains p := by
    intro p hit
    simp only [leftRegion, left, cubeStandardWorking, Crypto.Baseline.Region.Contains, add48, sub] at hit ⊢
    omega
  have resultWork : ∀ p, (resultRegion actual).Contains p → (cubeStandardWorking s).Contains p := by
    intro p hit
    simp only [resultRegion, result, cubeStandardWorking, Crypto.Baseline.Region.Contains, add144, sub] at hit ⊢
    omega
  refine {
    pc := regs.1
    code := ?_
    baseAligned := h.codeAlign
    executable := ?_
    left := ⟨leftValid, ?_⟩
    right := ?_
    modulus := ?_
    resultValid := resultValid
    resultWrite := ?_
    leftAligned := ?_
    rightAligned := ?_
    resultAligned := ?_
    modulusAligned := h.modulusAlign
    constants := ?_
    leftBound := ?_
    rightBound := ?_ }
  · simpa only [regs.2.2.2.2.2.2] using h.code
  · simpa only [regs.2.2.2.2.2.2, codeRegion] using h.executable
  · intro p hit; rw [mem]; exact h.workingRead p (leftWork p hit)
  · simpa only [rightRegion, regs.2.2.2.2.1, regs.2.2.2.2.2.2] using h.four
  · simpa only [regs.2.2.2.2.2.2] using h.modulus
  · intro p hit; rw [mem]; exact h.workingWrite p (resultWork p hit)
  · rw [left, add48]; have := h.stackAlign; omega
  · simpa only [regs.2.2.2.2.1] using h.fourAlign
  · rw [result, add144]; have := h.stackAlign; omega
  · simpa only [regs.2.2.2.2.2.2] using h.constants
  · simpa only [regs.2.2.2.2.2.2, regs.2.2.2.1] using h.leftBound
  · simpa only [regs.2.2.2.2.2.2, regs.2.2.2.2.1] using h.rightBound

end Crypto.BlsG1Uncompress.RISCV64

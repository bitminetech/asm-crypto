import Proofs.BlsG2Neg.ARM64Linked
import Proofs.BlsG2Neg.Layout
import Proofs.BlsG1Neg.ARM64Frame
import Proofs.BlsG2Neg.ARM64Coordinate

namespace Crypto.BlsG2Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulusWords ofLE_words)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.BlsG1Neg.ARM64 (WordGrants)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions writeWords)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

abbrev FpInvocation := Crypto.BlsFp2NegStandard.ARM64.Invocation

def inputAddress (s : Arm64.State) := s.readReg64 .x0
def outputAddress (s : Arm64.State) := s.readReg64 .x1
def frameRegion (s : Arm64.State) : Region := ⟨s.sp - 96#64, 96⟩
def wrapperRegion (base : Word) : Region := ⟨base, 188⟩
def fpCode (base : Word) := Crypto.BlsFp2NegStandard.ARM64.imageRegion (calleeBase base)
def fpModulus (base : Word) := Crypto.BlsFp2NegStandard.ARM64.modulusRegion (calleeBase base)

def scope (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (fpCode base).Contains p ∨ (fpModulus base).Contains p ∨
    ((pointRegion (inputAddress s)).Contains p ∧ ¬(pointRegion (outputAddress s)).Contains p)
  exclusive p := (pointRegion (outputAddress s)).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapperImage : (Image.wrapper.program base).CodeLoaded cpu.mem
  fpImage : (Image.callee.program base).CodeLoaded cpu.mem
  inputValid : (pointRegion (inputAddress cpu)).Valid
  outputValid : (pointRegion (outputAddress cpu)).Valid
  frameValid : (frameRegion cpu).Valid
  wrapperValid : (wrapperRegion base).Valid
  fpValid : (fpCode base).Valid
  modulusValid : (fpModulus base).Valid
  stackAligned : cpu.spAligned = true
  frameAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputAddress cpu).toNat % 8 = 0
  outputAligned : (outputAddress cpu).toNat % 8 = 0
  inputPoint : Valid (pointAt cpu.mem (inputAddress cpu))
  pointsDisjoint : (pointRegion (inputAddress cpu)).Disjoint (pointRegion (outputAddress cpu))
  frameInput : (frameRegion cpu).Disjoint (pointRegion (inputAddress cpu))
  frameOutput : (frameRegion cpu).Disjoint (pointRegion (outputAddress cpu))
  frameWrapper : (frameRegion cpu).Disjoint (wrapperRegion base)
  frameFp : (frameRegion cpu).Disjoint (fpCode base)
  frameModulus : (frameRegion cpu).Disjoint (fpModulus base)
  outputWrapper : (pointRegion (outputAddress cpu)).Disjoint (wrapperRegion base)
  outputFp : (pointRegion (outputAddress cpu)).Disjoint (fpCode base)
  outputModulus : (pointRegion (outputAddress cpu)).Disjoint (fpModulus base)
  readInput : ∀ p, (pointRegion (inputAddress cpu)).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (pointRegion (outputAddress cpu)).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  readModulus : ∀ p, (fpModulus base).Contains p → cpu.mem.canRead p 1 = true
  modulus : readWords cpu.mem (fpModulus base).base = modulusWords
  permissions : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

theorem prefix_decodes : checkStraightLine (routineImage arm64Instructions) 0 beforeCall = true := by
  decide +kernel

theorem suffix_decodes : checkStraightLine (routineImage arm64Instructions) (arm64CallOffset + 4) afterCall = true := by
  decide +kernel

theorem Invocation.frame_writes {base : Word} (c : Invocation base) :
    ∀ i : Fin 12, c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  exact caller_region_write _ _ c.frameValid c.writeFrame _ _ (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)

theorem Invocation.frame_reads {base : Word} (c : Invocation base) :
    ∀ i : Fin 12, c.cpu.mem.canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  exact caller_region_read _ _ c.frameValid c.readFrame _ _ (by have := i.isLt; change 8 * i.val + 8 ≤ 96; omega)

theorem Invocation.coordinateGrants {base : Word} (c : Invocation base) (i : Fin 3) :
    WordGrants c.cpu.mem (coordinate (inputAddress c.cpu) i) (coordinate (outputAddress c.cpu) i) 12 := by
  intro j inside
  have width : 8 * j + 8 ≤ 96 := by omega
  exact ⟨caller_region_read _ _ (coordinate_valid c.inputValid i) (fun p h => c.readInput p (coordinate_inside c.inputValid i h)) _ _ width,
    caller_region_write _ _ (coordinate_valid c.outputValid i) (fun p h => c.writeOutput p (coordinate_inside c.outputValid i h)) _ _ width⟩

theorem Invocation.canonicalY {base : Word} (c : Invocation base) :
    (readCoefficients c.cpu.mem (coordinate (inputAddress c.cpu) 1)).canonical := by
  have y := c.inputPoint.2.1
  simpa only [pointAt, ValidCoordinate, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFpNeg.Valid, Crypto.BlsFp2Add.Coefficients.canonical, ofLE_words] using y

theorem Invocation.sameOrDisjoint {base} (c : Invocation base) :
    inputAddress c.cpu = outputAddress c.cpu ∨
      (pointRegion (inputAddress c.cpu)).Disjoint (pointRegion (outputAddress c.cpu)) :=
  Or.inr c.pointsDisjoint

end Crypto.BlsG2Neg.ARM64

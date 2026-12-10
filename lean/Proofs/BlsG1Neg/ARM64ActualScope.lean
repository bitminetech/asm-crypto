import Proofs.BlsG1Neg.ARM64ActualReturn
import Proofs.BlsFpNeg.ARM64StandardEqual
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Neg.ARM64 (Word wholePoint pointAt coordinate coordinateRegion coordinate_valid coordinate_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (routineImage)

def frameRegion (s : Arm64.State) : Region := ⟨s.sp - 144#64, 144⟩
def wrapperRegion (base : Word) : Region := ⟨base, 184⟩
def childRegion (base : Word) := Crypto.BlsFpNeg.ARM64.Standard.Actual.imageRegion (childBase base)
def modulusRegion (base : Word) := Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (childBase base)
def scope (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (childRegion base).Contains p ∨ (modulusRegion base).Contains p ∨
    (wholePoint (s.readReg64 .x0)).Contains p
  exclusive p := (wholePoint (s.readReg64 .x1)).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapperImage : (routineImage image base).CodeLoaded cpu.mem
  childImage : (Crypto.BlsFpNeg.ARM64.Standard.Actual.image (childBase base)).CodeLoaded cpu.mem
  inputValid : (wholePoint (cpu.readReg64 .x0)).Valid
  outputValid : (wholePoint (cpu.readReg64 .x1)).Valid
  frameValid : (frameRegion cpu).Valid
  wrapperValid : (wrapperRegion base).Valid
  childValid : (childRegion base).Valid
  modulusValid : (modulusRegion base).Valid
  stackAligned : cpu.spAligned = true
  frameAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  outputAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  inputPoint : Crypto.BlsG1Neg.Valid (pointAt cpu.mem (cpu.readReg64 .x0))
  disjoint : (wholePoint (cpu.readReg64 .x0)).Disjoint (wholePoint (cpu.readReg64 .x1))
  frameInput : (frameRegion cpu).Disjoint (wholePoint (cpu.readReg64 .x0))
  frameOutput : (frameRegion cpu).Disjoint (wholePoint (cpu.readReg64 .x1))
  frameWrapper : (frameRegion cpu).Disjoint (wrapperRegion base)
  frameChild : (frameRegion cpu).Disjoint (childRegion base)
  frameModulus : (frameRegion cpu).Disjoint (modulusRegion base)
  outputWrapper : (wholePoint (cpu.readReg64 .x1)).Disjoint (wrapperRegion base)
  outputChild : (wholePoint (cpu.readReg64 .x1)).Disjoint (childRegion base)
  outputModulus : (wholePoint (cpu.readReg64 .x1)).Disjoint (modulusRegion base)
  readInput : ∀ p, (wholePoint (cpu.readReg64 .x0)).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (wholePoint (cpu.readReg64 .x1)).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  readModulus : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  modulus : Crypto.BlsFpNeg.ARM64.Standard.Actual.readWords cpu.mem (modulusRegion base).base = Crypto.BlsFpNeg.modulusWords
  permissions : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Word} (c : Invocation base) := BorrowEnvironment (scope base c.cpu) (fun _ => True)

end Crypto.BlsG1Neg.ARM64Actual

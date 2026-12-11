import Proofs.BlsFp12Conjugate.ARMLinked
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment runDecoded caller_region_read caller_region_write)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

def wrapperRegion (base : Word) : Region := ⟨base, 228⟩
def calleeRegion (base : Word) : Region := Crypto.BlsFp6NegStandard.ARM64.imageRegion (calleeAddr base)
def modulusRegion (base : Word) : Region := ⟨calleeAddr base + BitVec.ofInt 64 Crypto.BlsFp6NegStandard.arm64ReferenceDelta, 48⟩
def frameRegion (s : Arm64.State) : Region := ⟨stackBase s, 96⟩

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (calleeRegion base).Contains p ∨
    (modulusRegion base).Contains p ∨
    ((whole (sourceAddr s)).Contains p ∧ ¬(whole (targetAddr s)).Contains p)
  exclusive p := (whole (targetAddr s)).Contains p ∨ (frameRegion s).Contains p

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  wrapper : (Image.wrapper.program base).CodeLoaded cpu.mem
  callee : (Image.callee.program base).CodeLoaded cpu.mem
  stackAligned : cpu.spAligned = true
  frameAligned : stackBase cpu &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (sourceAddr cpu).toNat % 8 = 0
  outputAligned : (targetAddr cpu).toNat % 8 = 0
  modulusAligned : (modulusRegion base).base.toNat % 8 = 0
  sourceValid : (whole (sourceAddr cpu)).Valid
  targetValid : (whole (targetAddr cpu)).Valid
  frameValid : (frameRegion cpu).Valid
  wrapperValid : (wrapperRegion base).Valid
  calleeValid : (calleeRegion base).Valid
  modulusValid : (modulusRegion base).Valid
  shares : targetAddr cpu = sourceAddr cpu ∨ (whole (targetAddr cpu)).Disjoint (whole (sourceAddr cpu))
  frameInput : (frameRegion cpu).Disjoint (whole (sourceAddr cpu))
  frameOutput : (frameRegion cpu).Disjoint (whole (targetAddr cpu))
  frameModulus : (frameRegion cpu).Disjoint (modulusRegion base)
  outputModulus : (whole (targetAddr cpu)).Disjoint (modulusRegion base)
  canonicalInput : (readLimbs cpu.mem (sourceAddr cpu)).canonical
  modulus : readWords cpu.mem (modulusRegion base).base = modulusWords
  readableInput : ∀ p, (whole (sourceAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  writableOutput : ∀ p, (whole (targetAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  readableFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writableFrame : ∀ p, (frameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  readableModulus : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

theorem Invocation.writes_frame {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (stackBase c.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  apply caller_region_write _ _ c.frameValid c.writableFrame
  have := i.isLt
  change 8 * i.val + 8 ≤ 96
  omega

theorem Invocation.reads_frame {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canRead (stackBase c.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  apply caller_region_read _ _ c.frameValid c.readableFrame
  have := i.isLt
  change 8 * i.val + 8 ≤ 96
  omega

theorem Invocation.reads_low {base : Word} (c : Invocation base) (i : Fin 36) :
    c.cpu.mem.canRead (sourceAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  apply caller_region_read _ _ c.sourceValid c.readableInput
  have := i.isLt
  change 8 * i.val + 8 ≤ 576
  omega

theorem Invocation.writes_low {base : Word} (c : Invocation base) (i : Fin 36) :
    c.cpu.mem.canWrite (targetAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  apply caller_region_write _ _ c.targetValid c.writableOutput
  have := i.isLt
  change 8 * i.val + 8 ≤ 576
  omega

def prepared (s : Arm64.State) : Arm64.State := runDecoded beforeCall s

theorem prepared_effect {base : Word} (c : Invocation base) : Prepared c.cpu (prepared c.cpu) :=
  prepare_effect _ c.stackAligned c.frameAligned c.writes_frame c.targetValid c.sourceValid c.shares
    c.reads_low c.writes_low

end Crypto.BlsFp12Conjugate.ARM64

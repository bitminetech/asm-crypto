import Proofs.KzgComputeCells.ARMDelegation
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State Program)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrFromDigest (radixSquared)

structure ComputeCellsImage (base : Word) (cpu : State) : Prop where
  loaded : ∀ image, (imageAt base image).CodeLoaded cpu.mem
  modulusAligned : (Child.constantsRegion (parserBase base)).base.toNat % 8 = 0
  radixAligned : (Child.radixRegion (parserBase base)).base.toNat % 8 = 0
  radixMatch : (readLimbs cpu.mem (Child.radixRegion (parserBase base)).base).value = radixSquared
  constantsMatch : readLimbs cpu.mem (Child.constantsRegion (parserBase base)).base = modulusWords
  inverseMatch : cpu.mem.read64 ((Child.constantsRegion (parserBase base)).base + 32#64) =
    BitVec.ofNat 64 negInverse

end Crypto.Kzg.BlobToPoly.ARM64

namespace Crypto.Kzg.EvalToCoeff.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_write codeLoaded_of_cells codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)

structure ComputeCellsImage (base : Word) (s : State) : Prop where
  rootsAlign : (rootsBase base).toNat % 8 = 0
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : s.mem.read64 (inverseFlag base).base = 1#64
  code : ∀ tag, (imageAt base tag).CodeLoaded s.mem
  rootsOrderAlignment : (input base arm64RootsOrderDelta).base.toNat % 8 = 0
  reversalOrderAlignment : (input base arm64ReversalOrderDelta).base.toNat % 8 = 0
  reversalStrideAlignment : (input base arm64ReversalStrideDelta).base.toNat % 8 = 0
  rootsOrder : s.mem.read64 (input base arm64RootsOrderDelta).base = 4096
  reversalOrder : s.mem.read64 (input base arm64ReversalOrderDelta).base = 4096
  reversalStride : s.mem.read64 (input base arm64ReversalStrideDelta).base = 32
  exponentBytes : ∀ i : Fin 4,
    s.mem.read64 (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.exponentAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  oneBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.rootOne (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrPow.ARM64.oneRegion (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.powerBase (rootsBase base))).base =
    Crypto.Kzg.FrInverse.oneWords
  radixBytes : (readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulusBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base = Crypto.Kzg.FrSub.modulusWords
  inverseBytes : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  fft : FftImage base s

end Crypto.Kzg.EvalToCoeff.ARM64

namespace Crypto.Kzg.ExtendedCells.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_write codeLoaded_of_cells codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)

structure ComputeCellsImage (base : Word) (s : State) : Prop where
  rootsAlign : (rootsBase base).toNat % 8 = 0
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : s.mem.read64 (inverseFlag base).base = 0#64
  code : ∀ tag, (imageAt base tag).CodeLoaded s.mem
  rootsOrderAlignment : (input base arm64RootsOrderDelta).base.toNat % 8 = 0
  reversalOrderAlignment : (input base arm64ReversalOrderDelta).base.toNat % 8 = 0
  reversalStrideAlignment : (input base arm64ReversalStrideDelta).base.toNat % 8 = 0
  rootsOrder : s.mem.read64 (input base arm64RootsOrderDelta).base = 8192
  reversalOrder : s.mem.read64 (input base arm64ReversalOrderDelta).base = 8192
  reversalStride : s.mem.read64 (input base arm64ReversalStrideDelta).base = 32
  exponentBytes : ∀ i : Fin 4,
    s.mem.read64 (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.exponentAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  oneBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.rootOne (rootsBase base)).base = Crypto.Kzg.FrInverse.oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrPow.ARM64.oneRegion (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.powerBase (rootsBase base))).base =
    Crypto.Kzg.FrInverse.oneWords
  radixBytes : (readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulusBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base = Crypto.Kzg.FrSub.modulusWords
  inverseBytes : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.Qualified.ARM64.modulusPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  fft : FftImage base s
  encoder : EncoderImage base s

end Crypto.Kzg.ExtendedCells.ARM64

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def SameImage (base : Word) (s u : State) : Prop :=
  ∀ r, Fixed base s r → ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p ∧ u.mem.perm p = s.mem.perm p

/-- The linker and loader supply only immutable code, literal pools and execution permissions.
The image predicates leave the workspace, stack contents and caller registers unconstrained. -/
structure LoadedImage (base : Word) (s : State) : Prop where
  countAlign : (countAddress base).toNat % 8 = 0
  align : base.toNat % 4 = 0
  wrapper : (imageAt base .wrapper).CodeLoaded s.mem
  count : s.mem.read64 (countAddress base) = 4096
  parseImage : ∀ u, SameImage base s u →
    Crypto.Kzg.BlobToPoly.ARM64.ComputeCellsImage (parseBase base) u
  coeffImage : ∀ u, SameImage base s u →
    Crypto.Kzg.EvalToCoeff.ARM64.ComputeCellsImage (coeffBase base) u
  extendImage : ∀ u, SameImage base s u →
    Crypto.Kzg.ExtendedCells.ARM64.ComputeCellsImage (extendBase base) u

end Crypto.Kzg.ComputeCells.ARM64

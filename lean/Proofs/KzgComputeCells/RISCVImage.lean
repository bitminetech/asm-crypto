import Proofs.KzgComputeCells.RISCVDelegation
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

structure ComputeCellsImage (base : Addr) (cpu : CPU) : Prop where
  images : ∀ i : Image, loaded i.bytes (i.address base) cpu
  executable : ∀ i : Image, cpu.mem.canExec (i.address base) (imageArea base i).bytes = true
  codeAlign : ∀ i : Image, (i.address base).toNat % 2 = 0
  poolAlign : (poolArea base).base.toNat % 8 = 0
  radixAlign : (radixArea base).base.toNat % 8 = 0
  radix : (readLimbs cpu.mem (radixArea base).base).value = radixSquared
  constants : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverse : cpu.mem.read64 ((poolArea base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  placement : ∀ i : Image, ChunkCodePlacement i.bytes (i.address base) cpu.mem

end Crypto.Kzg.BlobToPoly.RISCV64

namespace Crypto.Kzg.EvalToCoeff.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.Baseline (Region BorrowScope AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Routine)
open Crypto.RISCV64.SailPort

structure ComputeCellsImage (base : Addr) (s : CPU) : Prop where
  wrapperAlign : base.toNat % 2 = 0
  rootsAlign : (rootsBase base).toNat % 8 = 0
  inputAlign : (inputAddress base riscvRootsOrderDelta).toNat % 8 = 0
  orderAlign : (inputAddress base riscvReversalOrderDelta).toNat % 8 = 0
  strideAlign : (inputAddress base riscvReversalStrideDelta).toNat % 8 = 0
  rootOrder : s.mem.read64 (inputAddress base riscvRootsOrderDelta) = 4096#64
  reverseOrder : s.mem.read64 (inputAddress base riscvReversalOrderDelta) = 4096#64
  reverseStride : s.mem.read64 (inputAddress base riscvReversalStrideDelta) = 32#64
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : s.mem.read64 (inverseFlag base).base = 1#64
  wrapperBytes : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s
  reversalBytes : Crypto.Poly1305.RISCV64.loaded Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s
  rootsBytes : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedCodeLoaded (rootsBase base) s.mem
  wrapperExec : s.mem.canExec base (codeRegion base).bytes = true
  reversalExec : s.mem.canExec (reversalBase base) (reversalRegion base).bytes = true
  rootExec : ∀ r : Routine,
    s.mem.canExec (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).base
      (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).bytes = true
  exponentBytes : ∀ i : Fin 4, s.mem.read64 (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.exponentAddress (rootsBase base) +
    BitVec.ofNat 64 (8 * i.val)) = Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.oneAddress (rootsBase base)) =
    Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.powerOnePool (rootsBase base)).base =
    Crypto.Kzg.FrInverse.oneWords
  radix : (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.multiplyPool (rootsBase base)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.multiplyPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  parentPlacement : ChunkCodePlacement riscvInstructions base s.mem
  reversalPlacement : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s.mem
  rootsPlacement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address (rootsBase base)) s.mem
  fft : FftImage base s

end Crypto.Kzg.EvalToCoeff.RISCV64

namespace Crypto.Kzg.ExtendedCells.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.Baseline (Region BorrowScope AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Routine)
open Crypto.RISCV64.SailPort

structure ComputeCellsImage (base : Addr) (s : CPU) : Prop where
  wrapperAlign : base.toNat % 2 = 0
  rootsAlign : (rootsBase base).toNat % 8 = 0
  inputAlign : (inputAddress base riscvRootsOrderDelta).toNat % 8 = 0
  orderAlign : (inputAddress base riscvReversalOrderDelta).toNat % 8 = 0
  strideAlign : (inputAddress base riscvReversalStrideDelta).toNat % 8 = 0
  rootOrder : s.mem.read64 (inputAddress base riscvRootsOrderDelta) = 8192#64
  reverseOrder : s.mem.read64 (inputAddress base riscvReversalOrderDelta) = 8192#64
  reverseStride : s.mem.read64 (inputAddress base riscvReversalStrideDelta) = 32#64
  flagAlign : (inverseFlag base).base.toNat % 8 = 0
  flagValue : s.mem.read64 (inverseFlag base).base = 0#64
  encoderBytes : ∀ r : Crypto.Kzg.FrToBytes.RISCV64.Image, Crypto.Poly1305.RISCV64.loaded r.bytes (r.address (encodeBase base)) s
  encoderExec : ∀ r : Crypto.Kzg.FrToBytes.RISCV64.Image,
    s.mem.canExec (r.address (encodeBase base)) (Crypto.Kzg.FrToBytes.RISCV64.imageRegion (encodeBase base) r).bytes = true
  wrapperBytes : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s
  reversalBytes : Crypto.Poly1305.RISCV64.loaded Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s
  rootsBytes : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.LinkedCodeLoaded (rootsBase base) s.mem
  wrapperExec : s.mem.canExec base (codeRegion base).bytes = true
  reversalExec : s.mem.canExec (reversalBase base) (reversalRegion base).bytes = true
  rootExec : ∀ r : Routine,
    s.mem.canExec (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).base
      (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (rootsBase base) r).bytes = true
  exponentBytes : ∀ i : Fin 4, s.mem.read64 (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.exponentAddress (rootsBase base) +
    BitVec.ofNat 64 (8 * i.val)) = Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  tableOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.oneAddress (rootsBase base)) =
    Crypto.Kzg.FrInverse.oneWords
  powerOne : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.powerOnePool (rootsBase base)).base =
    Crypto.Kzg.FrInverse.oneWords
  radix : (Crypto.P256.ModAdd.RISCV64.readLimbs s.mem
    (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.generatorRadix (rootsBase base)).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulus : Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.multiplyPool (rootsBase base)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : s.mem.read64 ((Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.multiplyPool (rootsBase base)).base + 32#64) =
    BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  encoderPlacement : ∀ r : Crypto.Kzg.FrToBytes.RISCV64.Image, ChunkCodePlacement r.bytes (r.address (encodeBase base)) s.mem
  parentPlacement : ChunkCodePlacement riscvInstructions base s.mem
  reversalPlacement : ChunkCodePlacement Crypto.KzgBitReversal.riscvInstructions (reversalBase base) s.mem
  rootsPlacement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address (rootsBase base)) s.mem
  fft : FftImage base s
  encoder : EncoderImage base s

end Crypto.Kzg.ExtendedCells.RISCV64

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

def SameImage (base : Addr) (s u : CPU) : Prop :=
  ∀ r, Fixed base s r → ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p ∧ u.mem.perm p = s.mem.perm p

/-- The linker and loader supply only immutable code, literal pools and execution permissions.
The image predicates leave the workspace, stack contents and caller registers unconstrained. -/
structure LoadedImage (base : Addr) (s : CPU) : Prop where
  countAlign : (countAddress base).toNat % 8 = 0
  align : base.toNat % 2 = 0
  wrapper : Crypto.Poly1305.RISCV64.loaded riscvInstructions base s
  executable : s.mem.canExec base (codeRegion base).bytes = true
  placement : Crypto.RISCV64.SailPort.ChunkCodePlacement riscvInstructions base s.mem
  count : s.mem.read64 (countAddress base) = 4096
  parseImage : ∀ u, SameImage base s u →
    Crypto.Kzg.BlobToPoly.RISCV64.ComputeCellsImage (parseBase base) u
  coeffImage : ∀ u, SameImage base s u →
    Crypto.Kzg.EvalToCoeff.RISCV64.ComputeCellsImage (coeffBase base) u
  extendImage : ∀ u, SameImage base s u →
    Crypto.Kzg.ExtendedCells.RISCV64.ComputeCellsImage (extendBase base) u

end Crypto.Kzg.ComputeCells.RISCV64

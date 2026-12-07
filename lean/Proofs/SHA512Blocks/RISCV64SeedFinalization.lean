import Proofs.SHA512Blocks.RISCV64SeedPreparation
import Proofs.SHA512Blocks.RISCV64Subcall
import Proofs.SHA512Block.RISCV64SeedDigestSail
import Proofs.Ed25519PublicKey.RISCV64BorrowedSHA

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op checkFragment decodeChunk execute)
open Crypto.SHA512Block.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase BorrowedSailTrace)

def passBuffersImage := (final.drop 74).take 3
def passBuffersCode : List Crypto.Poly1305.RISCV64.Op :=
  [Crypto.SHA512Block.RISCV64.scalar (.add 10 0 8) 2, Crypto.SHA512Block.RISCV64.scalar (.add 11 0 18) 2,
    Crypto.SHA512Block.RISCV64.scalar (.addi 12 0 1#64) 2]

def resetIndexImage := (final.drop 80).take 1
def resetIndexCode : List Crypto.Poly1305.RISCV64.Op :=
  [Crypto.SHA512Block.RISCV64.scalar (.addi 5 0 0) 2]

theorem passBuffersCheck :
    checkFragment passBuffersImage 0 passBuffersCode = true ∧
      (passBuffersImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem resetIndexCheck :
    checkFragment resetIndexImage 0 resetIndexCode = true ∧
      (resetIndexImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem passBuffersBound (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < passBuffersImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk passBuffersImage s i := by
  have size : passBuffersImage.length = 3 := by decide
  rw [size] at index
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · sail_decode16 (0x8522#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk passBuffersImage[i]!) 0)
  · sail_decode16 (0x85ca#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk passBuffersImage[i]!) 1)
  · sail_decode16 (0x4605#16) in s under profile as polyInstruction
      agrees ((fun i => decodeChunk passBuffersImage[i]!) 2)

theorem resetIndexBound (s : RegisterMachine) (i : Nat) (profile : DecodeProfile s)
    (index : i < resetIndexImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk resetIndexImage s i := by
  have size : resetIndexImage.length = 1 := by decide
  rw [size] at index
  have zero : i = 0 := by omega
  subst i
  sail_decode16 (0x4281#16) in s under profile as polyInstruction
    agrees ((fun i => decodeChunk resetIndexImage[i]!) 0)

theorem digestParcels :
    (final.drop 81 |>.take 5) = digestLoadImage ∧
      (final.drop 86 |>.take 5) = digestByteImage ∧
      (final.drop 91 |>.take 3) = digestAdvanceImage := by decide +kernel

def buffersReady (s : CPU) := execute passBuffersCode (preparedSeed s)
def compressorEntry (s : CPU) := execute shortCallCode (buffersReady s)
def compressorReturned (s : CPU) := RISCV64.returned (compressorEntry s) 1
def digestEntry (s : CPU) := execute resetIndexCode (compressorReturned s)
def emittedSeed (s : CPU) := emitDigest (digestEntry s) 8

structure FixedFinalPlacement (s : CPU) where
  prepare : FixedSeedPreparation s
  buffers : Part passBuffersImage passBuffersCode (preparedSeed s)
  call : Part shortCallImage shortCallCode (buffersReady s)
  compressor : Subcall (compressorEntry s) 1#64
  reset : Part resetIndexImage resetIndexCode (compressorReturned s)
  digest : DigestPlacement (digestEntry s)

set_option maxRecDepth 8192 in
theorem fixedFinal_borrowed {scope : BorrowScope} (s : CPU) (inv : FixedFinalPlacement s)
    (rights : ScopedPermissions scope s.mem) : BorrowedPhase scope.protected s (emittedSeed s) := by
  have prepared : ScopedSeedPhase scope s (preparedSeed s) := fixedPreparation_borrowed s inv.prepare
  have arguments : ScopedSeedPhase scope (preparedSeed s) (buffersReady s) :=
    ScopedSeedPhase.segment inv.buffers passBuffersCheck.1 passBuffersCheck.2 passBuffersBound
  have call : ScopedSeedPhase scope (buffersReady s) (compressorEntry s) := shortCall_borrowed _ inv.call
  obtain ⟨frontEvents, front⟩ := BorrowedPhase.fromSeed (prepared.trans (arguments.trans call)) rights
  have compressorRights := rights.preserved front.permissions
  obtain ⟨compressionEvents, compression, _, _⟩ :=
    inv.compressor.publicTrace inv.compressor compressorRights compressorRights ⟨rfl, fun _ _ => rfl⟩
  have reset : ScopedSeedPhase scope (compressorReturned s) (digestEntry s) :=
    ScopedSeedPhase.segment inv.reset resetIndexCheck.1 resetIndexCheck.2 resetIndexBound
  have digest : ScopedSeedPhase scope (digestEntry s) (emittedSeed s) := digest_borrowed _ inv.digest
  have tailRights := compressorRights.preserved compression.permissions
  obtain ⟨afterEvents, finish⟩ := BorrowedPhase.fromSeed (reset.trans digest) tailRights
  exact ⟨frontEvents ++ compressionEvents ++ afterEvents, (front.append compression).append finish⟩

end Crypto.SHA512Blocks.RISCV64.Caller

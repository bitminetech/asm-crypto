import Proofs.Ed25519PublicKey.RISCV64CallerSHADigestFinish
import Proofs.Ed25519PublicKey.RISCV64CallerSHAFinalInput

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (roundConstant)

private abbrev updateImage := Crypto.SHA512SeedImage.RISCV64.update
private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final
private abbrev blockImage := Crypto.SHA512SeedImage.RISCV64.blocks

structure CallerSHAFinalize (s final : CPU) (seed : Vector UInt8 32) where
  input : SeedFinalizeInput (seedFinalizeEntered final) seed
  saved : SeedFinalizeSaved final
  placement : SeedFinalizeCallPlacement final

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKeySHA_finalizeMemory (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (caller : PublicKeyEntryMemory s) (pcAligned : s.pc.toNat % 8 = 0)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (updateText : CallerText updateImage (s.pc - 2768#64) 208 s)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (finalText : CallerText finalImage (s.pc - 2560#64) 310 s)
    (blocks : CallerText blockImage (s.pc - 2240#64) 1536 s)
    (table : RAMWindow (s.pc - 704#64) 640)
    (tableRead : ∀ i < 80, s.mem.canRead (s.pc - 704#64 + wordOffset i) 8 = true)
    (words : ∀ i : Fin 80, s.mem.read64 ((literalRegion .rvLinux s.pc .roundConstants).base + wordOffset i.val) =
      roundConstant i) :
    CallerSHAFinalize s (seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s))) seed := by
  have args := publicKeySHA_finalDispatch s seed call geometry rights bytes updateText stackRead finalText
  have input := publicKeySHA_finalInput s seed call geometry rights bytes updateText stackRead finalText words
  have pad := publicKeySHA_paddingPlacement s seed call geometry rights bytes updateText stackRead finalText
  have entry := publicKeySHA_compressorEntry s seed call geometry rights bytes updateText stackRead finalText blocks
  have reset := publicKeySHA_digestResetMemory entry caller pcAligned rights stackRead table tableRead input.1
  have out := publicKeySHA_digestOutputAddress s seed call geometry rights bytes input.1
  have digest := publicKeySHA_digestMemory reset caller pcAligned stackRead out
  have finish := publicKeySHA_digestFinish entry reset caller digest stackRead input.1
  exact ⟨input.1, input.2, args.save, ⟨pad, entry.call, reset.compressor, reset.reset, finish.digest⟩, finish.status, finish.leave⟩

theorem CallerSHAFinalize.sail {s final : CPU} {seed : Vector UInt8 32} (call : CallerSHAFinalize s final seed) :
    SeedPhase final (seedFinalizeReturned final) :=
  seedFinalizeCall_sail final seed call.input call.placement

end Crypto.Ed25519.PublicKey.RISCV64

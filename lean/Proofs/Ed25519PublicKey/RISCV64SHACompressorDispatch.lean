import Proofs.Ed25519PublicKey.RISCV64CallerSHAPadding
import Proofs.Ed25519PublicKey.RISCV64SHAFramePreservation

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private abbrev finalImage := Crypto.SHA512SeedImage.RISCV64.final

set_option maxRecDepth 8192 in
theorem seedCompressorCall_fromText {base : Addr} {s : CPU} (seed : Vector UInt8 32)
    (memory : CallerText finalImage base 310 s) (entry : SeedFinalPlacement s)
    (pc : s.pc = base + 28#64) (even : s.pc.toNat % 2 = 0)
    (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (copied : SeedPrefixAvailable s seed)
    {scope : BorrowScope} (rights : ScopedPermissions scope s.mem) :
    Part enterSeedCompressorImage enterSeedCompressor (seedFinalPrepared s) := by
  obtain ⟨_, prepared⟩ := seedFinalPrepare_borrowed s entry rights
  have loaded := memory.borrowed prepared
  have data := seedFinalPrepared_effect s seed count copied
  have site : (seedFinalPrepared s).pc = base + 222#64 := by
    rw [data.pc, pc, BitVec.add_assoc]
    rfl
  have aligned : (seedFinalPrepared s).pc.toNat % 2 = 0 := by
    rw [data.pc]
    exact forwardEven s.pc 194 even (by decide)
  have split : finalImage.take 72 ++ enterSeedCompressorImage ++ finalImage.drop 76 = finalImage := by decide +kernel
  exact segmentFromLoadedText base (finalImage.take 72) enterSeedCompressorImage (finalImage.drop 76)
    enterSeedCompressor site aligned (by rw [split]; exact loaded.loaded) 310 loaded.ram loaded.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

end Crypto.Ed25519.PublicKey.RISCV64

import Proofs.Ed25519ScalarReduce.ARMSetup
import Proofs.Ed25519PublicKey.ARM64SnapshotRead
import Proofs.ModularAdd.ARMMemory

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (CoordinateSnapshotGrant copyAsWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem copied_limbs (s : Arm64.State) (off : Nat) (grants : CoordinateSnapshotGrant s .x0 off off) :
    readLimbs (runDecoded (copyBlock (BitVec.ofNat 12 off)) s).mem (copyTarget s off) =
      readLimbs s.mem (copySource s off) := by
  rw [(copyBlock_effect s off grants).memory, copyAsWords]
  let dest := copyTarget s off
  let source := copySource s off
  let word := fun j : Nat => s.mem.read64 (source + BitVec.ofNat 64 (8 * j))
  have w0 : (writeWords s.mem dest word 4).read64 dest = s.mem.read64 source := by
    simpa [word] using writeWords_word s.mem dest word 4 0 (by decide) (by decide)
  have w1 := writeWords_word s.mem dest word 4 1 (by decide) (by decide)
  have w2 := writeWords_word s.mem dest word 4 2 (by decide) (by decide)
  have w3 := writeWords_word s.mem dest word 4 3 (by decide) (by decide)
  change readLimbs (writeWords s.mem dest word 4) dest = readLimbs s.mem source
  simp only [readLimbs, w0, w1, w2, w3, word, Nat.reduceMul]

theorem copied_outside (s : Arm64.State) (off : Nat) (grants : CoordinateSnapshotGrant s .x0 off off)
    (p : BitVec 64) (outside : 32 ≤ (p - copyTarget s off).toNat) :
    (runDecoded (copyBlock (BitVec.ofNat 12 off)) s).mem.cells p = s.mem.cells p := by
  rw [(copyBlock_effect s off grants).memory, copyAsWords]
  exact writeWords_outside _ _ _ 4 p outside

end Crypto.Ed25519.ScalarReduce.ARM64

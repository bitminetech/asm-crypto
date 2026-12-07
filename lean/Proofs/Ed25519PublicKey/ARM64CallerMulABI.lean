import Proofs.Ed25519PublicKey.ARM64MulFrameRetention
import Proofs.Ed25519PublicKey.ARM64CallerMulResult

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word savedRegister read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word)

attribute [local irreducible] publicKeyMultiplyEntry mulOutput mulFinished mulPrefix mulEntered
attribute [local irreducible] mulReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem publicKey_mulABI {windows base s} (path : PublicKeyPlacement windows base s)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (frame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s))
    (baseCopy : SnapshotSequenceGrant (mulPointers (publicKeyMultiplyEntry windows s)) .x2 256)
    (neutral : MulNeutralGrant (publicKeyMultiplyEntry windows s))
    (resources : ∀ n < 256, MulRoundResources (mulPrefix (publicKeyMultiplyEntry windows s) n))
    (tail : MulReturnMath (publicKeyMultiplyEntry windows s)) :
    SeedFrameRestored (publicKeyMultiplyEntry windows s) (mulOutput (publicKeyMultiplyEntry windows s))
      (mulReturned (publicKeyMultiplyEntry windows s)) := by
  let entry := publicKeyMultiplyEntry windows s
  have entrySP := mulEntry_stack path aligned frameAligned writable
  have dst : entry.readReg64 .x0 = s.sp - 224#64 := by
    have args := publicKeyMultiply_arguments windows s
    have beforeSP := args.2.2.2.2.1.symm.trans entrySP
    rw [show entry.readReg64 .x0 = _ from args.1, beforeSP,
      show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  exact pointMulABI_fromCaller s.sp entry path.mul entrySP dst frame baseCopy neutral resources tail

end Crypto.Ed25519.PublicKey.ARM64

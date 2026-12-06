import Proofs.SHA512Block.ARM64SeedFrame

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Reference.SHA512Block (Word)

theorem seedFrame_keepsWordAbove (f : SeedRoutine) (s : Arm64.State) (grants : SeedFrameGrants s)
    (off : Nat) (within : off ≤ 512) :
    (runDecoded f.save s).mem.read64 (s.sp + BitVec.ofNat 64 off) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 off) := by
  have frame := seedFrame_enter f s grants
  rw [frame.memory]
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have shifted : s.sp + BitVec.ofNat 64 (off + j.val) = s.sp - 96#64 + BitVec.ofNat 64 (96 + (off + j.val)) := by
    have step : BitVec.ofNat 64 (96 + (off + j.val)) = 96#64 + BitVec.ofNat 64 (off + j.val) :=
      BitVec.ofNat_add 96 (off + j.val)
    rw [step, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [shifted, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

end Crypto.SHA512Block.ARM64

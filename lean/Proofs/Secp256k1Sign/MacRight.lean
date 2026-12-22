import Proofs.Secp256k1Sign.MacRetention
import Proofs.HMACSHA256.ARM64Ranges

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.HMACSHA256.ARM64 (GrantsPreserved writeWords_canRead writeWords_canWrite)
open Crypto.ARM64.Imported (canRead_write8 canRead_write64 canWrite_write8 canWrite_write64)

theorem prepare_rights (kind : HeaderKind) (m : Memory) (sp reg len : BitVec 64) :
    GrantsPreserved m (prepareMac kind m sp reg len) := by
  constructor
  · intro p n
    cases kind <;> simp [prepareMac,canWrite_write8,canWrite_write64]
  · intro p n h
    unfold prepareMac
    apply canRead_write64
    apply canRead_write64
    split
    · exact canRead_write8 _ _ _ _ _ h
    · exact h

theorem tag_rights (m : Memory) (sp : BitVec 64) (key : Bool) :
    GrantsPreserved m (copyTag m sp key) := by
  exact ⟨writeWords_canWrite _ _ _ _,writeWords_canRead _ _ _ _⟩

end Crypto.Secp256k1.Sign

import Proofs.BlsG1Add.ARMStandardResources
import Proofs.BlsG1Mul.ARMStandardOneReplay
import Proofs.BlsG1Mul.ARMAddView

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64

theorem one_pool_address (base : BitVec 64) (s : State)
    (off : Nat) (delta : BitVec 64)
    (site : (off = 44 ∧ delta = 0xca2c#64) ∨ (off = 80 ∧ delta = 0xca08#64) ∨
      (off = 148 ∧ delta = 0xc9c4#64) ∨ (off = 184 ∧ delta = 0xc9a0#64) ∨
      (off = 316 ∧ delta = 0xc91c#64) ∨ (off = 352 ∧ delta = 0xc8f8#64))
    (pc : s.pc = base + BitVec.ofNat 64 off) :
    pool s delta = (Crypto.BlsG1Add.Standard.ARM64.onePool (addBase base)).base := by
  rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [pool, pc, Crypto.BlsG1Add.Standard.ARM64.onePool, addBase,
      Crypto.BlsG1MulStandardImage.arm64AddDelta, BitVec.add_assoc]

#print axioms one_pool_address
end Crypto.BlsG1Mul.ARM64.Standard

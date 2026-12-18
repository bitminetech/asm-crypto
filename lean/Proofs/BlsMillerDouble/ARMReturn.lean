import Proofs.BlsMillerDouble.ARMCode
import Proofs.BlsMiller.ARMReturn

set_option autoImplicit false
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller.ARM64 (Returned restore)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Arm64 (State)

theorem return_effect (entry s : State) (live : s.status = .Running)
    (stack : s.sp = (locations entry).work)
    (aligned : ((entry.sp - 96#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead
      (entry.sp - 96#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true)
    (words : ∀ i : Fin 12, s.mem.read64 (entry.sp - 96#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) =
      entry.readReg64 (savedRegister i.val)) :
    Returned entry s (runDecoded release s) := by
  apply restore entry s 768 live _ aligned readable words
  rw [stack]
  change entry.sp - 864#64 + 768#64 = entry.sp - 96#64
  bv_omega

#print axioms return_effect

end Crypto.BlsMillerDouble.ARM64

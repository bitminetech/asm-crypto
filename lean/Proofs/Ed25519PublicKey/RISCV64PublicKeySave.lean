import Proofs.Ed25519PublicKey.RISCV64PublicKeyReference

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_saved savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

private theorem publicKeySaved_word (s : CPU) (i : Fin 13) :
    (publicKeySaved s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register :=
  caller_enter_saved s 192 i

attribute [local irreducible] publicKeySaved publicKeyEncoded

theorem publicKeyFrameAtReturn_of_preservation (s : CPU)
    (stack : (publicKeyEncoded s).reg 2#5 = reservedStack s 192)
    (linkAligned : (s.reg 1#5).toNat % 2 = 0)
    (preserved : ∀ i : Fin 13, let addr := savedBase s + BitVec.ofNat 64 (8 * i.val)
      (publicKeyEncoded s).mem.read64 addr = (publicKeySaved s).mem.read64 addr) :
    PublicKeyFrameAtReturn s :=
  ⟨stack, linkAligned, fun i => (preserved i).trans (publicKeySaved_word s i)⟩

end Crypto.Ed25519.PublicKey.RISCV64

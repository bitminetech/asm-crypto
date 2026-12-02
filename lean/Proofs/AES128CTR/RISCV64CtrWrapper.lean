import Proofs.AES128CTR.RISCV64WrapperSuccess

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20 (atByte)

def executeCtrWrapper (base : BitVec 64) (s : CPU) : CPU :=
  if (wrapperGuard s).pc = wrapperPC base 0x82 then executeCtrReject s else executeCtrSuccess s

set_option maxRecDepth 8192 in
theorem wrapper_effect (base : BitVec 64) (s : CPU) (key : AES128Key) (input : ByteArray)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0) (link : (s.reg 1#5).toNat % 2 = 0)
    (fields : WrapperHeaderRead s)
    (success : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat →
      input.size = (wrapperInputCount s).toNat ∧
      (∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec) ∧
      (∀ (i : Nat) (h : i < input.size), s.mem.read8 (atByte (wrapperSource s) i) = input[i].toBitVec) ∧
      WrapperSuccessAccess s key) :
    if (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat then
      WrapperRejectionResult s (executeCtrWrapper base s)
    else WrapperSuccessResult s (executeCtrWrapper base s) key input := by
  have branch := (wrapper_guard_effect base s pc fields).2
  unfold executeCtrWrapper
  by_cases insufficient : (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat
  · obtain ⟨rejected, effect⟩ := wrapper_reject_effect base s pc fields link insufficient
    rw [if_pos insufficient, if_pos rejected]
    exact effect
  · have distinct : wrapperPC base 0x58 ≠ wrapperPC base 0x82 := by
      unfold wrapperPC
      intro h
      exact (by decide : BitVec.ofNat 64 (ctrOffset + 0x58) ≠ BitVec.ofNat 64 (ctrOffset + 0x82))
        ((BitVec.add_right_inj base).mp h)
    rw [if_neg insufficient, branch, if_neg insufficient, if_neg distinct]
    have room := Nat.le_of_not_gt insufficient
    obtain ⟨length, encodedKey, encodedInput, access⟩ := success room
    exact wrapper_success_effect base s key input pc aligned link room length encodedKey encodedInput access

end Crypto.AES128CTR.RISCV64

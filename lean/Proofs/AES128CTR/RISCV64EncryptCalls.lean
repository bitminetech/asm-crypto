import Proofs.AES128CTR.RISCV64EncryptControl

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.RISCV64 (aligned_link)

def encryptSboxEntry (s : CPU) : CPU := encryptSboxCall.step (runDecoded encryptSboxArguments s)
def encryptMixEntry (s : CPU) : CPU := encryptMixCall.step (runDecoded encryptMixArguments s)

def encryptScheduleRegister (s : CPU) : BitVec 64 := s.reg 9#5
def encryptDataRegister (s : CPU) : BitVec 64 := s.reg 18#5
def encryptRoundRegister (s : CPU) : BitVec 64 := s.reg 19#5

def EncryptCallerRegister (r : Reg) : Prop := r = 2#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5

structure EncryptCallEffect (s out : CPU) (link callee : BitVec 64) : Prop where
  pc : out.pc = callee
  link : out.reg 1#5 = link
  mem : out.mem = s.mem
  registers : ∀ r, EncryptCallerRegister r → out.reg r = s.reg r
  data : out.reg 10#5 = encryptDataRegister s

theorem encrypt_pc_plus (base : BitVec 64) (offset delta : Nat) :
    encryptPC base offset + BitVec.ofNat 64 delta = encryptPC base (offset + delta) := by
  rw [encryptPC, encryptPC, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem encrypt_return_even (base : BitVec 64) (offset : Nat) (aligned : base.toNat % 2 = 0)
    (instruction : (encrypt4Offset + offset) % 2 = 0) : (encryptPC base offset).toNat % 2 = 0 := by
  rw [encryptPC, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem encrypt_sbox_return (base : BitVec 64) (aligned : base.toNat % 2 = 0) :
    encryptPC base 0x5a &&& 0xfffffffffffffffe#64 = encryptPC base 0x5a :=
  aligned_link _ (encrypt_return_even _ _ aligned (by decide))

theorem encrypt_mix_return (base : BitVec 64) (aligned : base.toNat % 2 = 0) :
    encryptPC base 0x7a &&& 0xfffffffffffffffe#64 = encryptPC base 0x7a :=
  aligned_link _ (encrypt_return_even _ _ aligned (by decide))

set_option maxRecDepth 8192 in
theorem encrypt_sbox_call_effect (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0x54) :
    EncryptCallEffect s (encryptSboxEntry s) (encryptPC base 0x5a) (base + BitVec.ofNat 64 sboxOffset) := by
  have next : s.pc + 2#64 = encryptPC base 0x56 := by rw [pc]; exact encrypt_pc_plus base 0x54 2
  unfold encryptSboxEntry encryptSboxCall
  rw [encrypt_sbox_arguments_effect, aes_call_effect]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · change (s.pc + 2#64) + 0x4da#64 = _
    rw [next, encryptPC, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.2.1
  · change (((s.advance 2).put 10#5 (s.reg 18#5)).put 1#5 ((s.pc + 2#64) + 4#64)).reg 1#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, next, encrypt_pc_plus base 0x56 4]
  · intro r use
    change (((s.advance 2).put 10#5 (s.reg 18#5)).put 1#5 _).reg r = _
    rcases use with rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  · change (((s.advance 2).put 10#5 (s.reg 18#5)).put 1#5 _).reg 10#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, encryptDataRegister]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem encrypt_mix_call_effect (base : BitVec 64) (s : CPU) (round : Fin 10) (pc : s.pc = encryptPC base 0x5a)
    (index : encryptRoundRegister s = BitVec.ofNat 64 (round.val + 1)) :
    let out := encryptMixEntry s
    EncryptCallEffect s out (encryptPC base 0x7a) (base + BitVec.ofNat 64 mixOffset) ∧
    out.reg 11#5 = encryptRoundKey s round ∧ out.reg 12#5 = bitsliceDirectionAddress base (round.val != 9) := by
  have next : s.pc + 28#64 = encryptPC base 0x76 := by rw [pc]; exact encrypt_pc_plus base 0x5a 28
  dsimp only [encryptMixEntry, encryptMixCall]
  rw [encrypt_mix_arguments_effect s round index, aes_call_effect]
  let literal := s.pc + 18#64 + 0x1000#64 + (-0xf4#64)
  let args := ((((s.advance 28).put 10#5 (encryptDataRegister s)).put 11#5 (encryptRoundKey s round)).put
    5#5 literal).put 12#5 ((encryptColumnMode round <<< 3) + literal)
  let ready := args.put 1#5 (args.pc + 4#64)
  have stable (r : Reg) (value : BitVec 64) (h : ready.reg r = value) :
      ({ ready with pc := args.pc + 0x9da#64 } : CPU).reg r = value := h
  refine ⟨⟨?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
  · change (s.pc + 28#64) + 0x9da#64 = _
    rw [next, encryptPC, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.2.2.1
  · apply stable
    have cursor : args.pc = encryptPC base 0x76 := next
    have resume : args.pc + 4#64 = encryptPC base 0x7a := by rw [cursor]; exact encrypt_pc_plus base 0x76 4
    simp (config := {decide := true}) [ready, Crypto.RISCV64.reg_put, resume]
  · intro r use
    apply stable
    rcases use with rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [ready, args, Crypto.RISCV64.reg_put]
  · apply stable
    simp (config := {decide := true}) [ready, args, Crypto.RISCV64.reg_put]
  · apply stable
    simp (config := {decide := true}) [ready, args, Crypto.RISCV64.reg_put]
  · apply stable
    simp only [ready, args]
    rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide),
      Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl]
    dsimp only [literal]
    rw [pc]
    by_cases final : round.val = 9
    · simp only [encryptColumnMode, final, if_pos, bne_self_eq_false, bitsliceDirectionAddress, if_false]
      rw [show (0#64 <<< 3) = 0#64 by decide, BitVec.zero_add, encryptPC, BitVec.add_assoc,
        BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · have enabled : (round.val != 9) = true := by simp [bne, final]
      simp only [encryptColumnMode, if_neg final, enabled, bitsliceDirectionAddress, if_true]
      rw [show (1#64 <<< 3) = 8#64 by decide, BitVec.add_comm 8#64, encryptPC, BitVec.add_assoc,
        BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      rfl

end Crypto.AES128CTR.RISCV64

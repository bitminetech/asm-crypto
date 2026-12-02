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
    encryptPC base 0x54 &&& 0xfffffffffffffffe#64 = encryptPC base 0x54 :=
  aligned_link _ (encrypt_return_even _ _ aligned (by decide))

theorem encrypt_mix_return (base : BitVec 64) (aligned : base.toNat % 2 = 0) :
    encryptPC base 0x68 &&& 0xfffffffffffffffe#64 = encryptPC base 0x68 :=
  aligned_link _ (encrypt_return_even _ _ aligned (by decide))

set_option maxRecDepth 8192 in
theorem encrypt_sbox_call_effect (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0x4e) :
    EncryptCallEffect s (encryptSboxEntry s) (encryptPC base 0x54) (base + BitVec.ofNat 64 sboxOffset) := by
  have next : s.pc + 2#64 = encryptPC base 0x50 := by rw [pc]; exact encrypt_pc_plus base 0x4e 2
  unfold encryptSboxEntry encryptSboxCall
  rw [encrypt_sbox_arguments_effect, aes_call_effect]
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · change (s.pc + 2#64) + 0x4c0#64 = _
    rw [next, encryptPC, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.2.1
  · change (((s.advance 2).put 10#5 (s.reg 18#5)).put 1#5 ((s.pc + 2#64) + 4#64)).reg 1#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, next, encrypt_pc_plus base 0x50 4]
  · intro r use
    change (((s.advance 2).put 10#5 (s.reg 18#5)).put 1#5 _).reg r = _
    rcases use with rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  · change (((s.advance 2).put 10#5 (s.reg 18#5)).put 1#5 _).reg 10#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, encryptDataRegister]

set_option maxRecDepth 8192 in
theorem encrypt_mix_call_effect (base : BitVec 64) (s : CPU) (round : Fin 10) (pc : s.pc = encryptPC base 0x54)
    (index : encryptRoundRegister s = BitVec.ofNat 64 (round.val + 1)) :
    let out := encryptMixEntry s
    EncryptCallEffect s out (encryptPC base 0x68) (base + BitVec.ofNat 64 mixOffset) ∧
    out.reg 11#5 = encryptRoundKey s round ∧ out.reg 12#5 = encryptColumnMode round := by
  have next : s.pc + 16#64 = encryptPC base 0x64 := by rw [pc]; exact encrypt_pc_plus base 0x54 16
  dsimp only [encryptMixEntry, encryptMixCall]
  rw [encrypt_mix_arguments_effect s round index, aes_call_effect]
  let args := (((s.advance 16).put 10#5 (encryptDataRegister s)).put 11#5 (encryptRoundKey s round)).put 12#5 (encryptColumnMode round)
  let ready := args.put 1#5 (args.pc + 4#64)
  have stable (r : Reg) (value : BitVec 64) (h : ready.reg r = value) :
      ({ ready with pc := args.pc + 0x9cc#64 } : CPU).reg r = value := h
  refine ⟨⟨?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩
  · change (s.pc + 16#64) + 0x9cc#64 = _
    rw [next, encryptPC, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.2.2.1
  · apply stable
    have cursor : args.pc = encryptPC base 0x64 := next
    have resume : args.pc + 4#64 = encryptPC base 0x68 := by rw [cursor]; exact encrypt_pc_plus base 0x64 4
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
    simp (config := {decide := true}) [ready, args, Crypto.RISCV64.reg_put]

end Crypto.AES128CTR.RISCV64

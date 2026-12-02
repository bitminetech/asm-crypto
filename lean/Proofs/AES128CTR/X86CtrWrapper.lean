import Proofs.AES128CTR.X86CtrWrapperSuccess

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64 (savedReg)

def executeCtrWrapper (base : Val) (s : Cpu) : Cpu :=
  if (wrapperGuard s).rip = wrapperPC base 0x6f then executeCtrReject s else executeCtrSuccess s

structure WrapperRejectionResult (s out : Cpu) : Prop where
  status : out.regs.get .rax = 1#64
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, 48 ≤ (p - savedBase s).toNat → out.mem.read p = s.mem.read p
  live : out.ms = none

set_option maxRecDepth 8192 in
theorem wrapper_effect (base : Val) (s : Cpu) (key : AES128Key) (input : ByteArray)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (target : canonical (wrapperPC base 0x6f) = true) (fields : WrapperHeaderRead s)
    (success : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat →
      input.size = (wrapperInputCount s).toNat ∧
      (∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec) ∧
      (∀ (i : Nat) (h : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec) ∧
      WrapperSuccessAccess base s key) :
    if (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat then
      WrapperRejectionResult s (executeCtrWrapper base s)
    else WrapperSuccessResult s (executeCtrWrapper base s) key input := by
  have branch := (wrapper_guard_effect base s live pc fields target).2
  unfold executeCtrWrapper
  by_cases insufficient : (wrapperOutputCapacity s).toNat < 24 + (wrapperInputCount s).toNat
  · obtain ⟨status, stack, ret, running, regs, rejected, frame⟩ :=
      wrapper_reject_effect base s live pc fields target link insufficient
    rw [if_pos insufficient, if_pos rejected]
    exact ⟨status, stack, ret, regs, frame, running⟩
  · have distinct : wrapperPC base 0x36 ≠ wrapperPC base 0x6f := by
      unfold wrapperPC
      intro h
      exact (by decide : BitVec.ofNat 64 (ctrOffset + 0x36) ≠ BitVec.ofNat 64 (ctrOffset + 0x6f))
        ((BitVec.add_right_inj base).mp h)
    rw [if_neg insufficient, branch, if_neg insufficient, if_neg distinct]
    have room := Nat.le_of_not_gt insufficient
    obtain ⟨length, encodedKey, encodedInput, access⟩ := success room
    exact wrapper_success_effect base s key input live pc link room length encodedKey encodedInput access

end Crypto.AES128CTR.X86_64

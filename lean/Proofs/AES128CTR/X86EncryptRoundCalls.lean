import Proofs.AES128CTR.X86EncryptCalls

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.HMACSHA256.X86_64 (store64_outside)

def encryptCallStack (s : Cpu) : Val := s.regs.get .rsp - 8#64

def encryptSboxEntry (s : Cpu) : Cpu := step encryptSboxCall (execute encryptSboxArgs s)
def encryptMixEntry (s : Cpu) : Cpu := step encryptMixCall (execute encryptMixArgs s)

structure EncryptCallEffect (s out : Cpu) (link entry : Val) : Prop where
  pc : out.rip = entry
  stack : out.regs.get .rsp = encryptCallStack s
  memory : out.mem = s.mem.writeSize .q (encryptCallStack s) link
  live : out.ms = none

theorem EncryptCallEffect.link {s out : Cpu} {link entry : Val} (call : EncryptCallEffect s out link entry) :
    out.mem.readSize .q (out.regs.get .rsp) = link := by
  rw [call.memory, call.stack]
  exact readSize_writeSize_q _ _ _

theorem EncryptCallEffect.outside {s out : Cpu} {link entry : Val} (call : EncryptCallEffect s out link entry)
    (p : Val) (away : 8 ≤ (p - encryptCallStack s).toNat) : out.mem.read p = s.mem.read p := by
  rw [call.memory]
  exact store64_outside _ _ _ _ away

private theorem encrypt_pc_add (base : Val) (offset delta : Nat) :
    encryptPC base offset + BitVec.ofNat 64 delta = encryptPC base (offset + delta) := by
  unfold encryptPC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem encrypt_sbox_call_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = encryptPC base 0x3b)
    (target : canonical (base + BitVec.ofNat 64 sboxOffset) = true) :
    let out := encryptSboxEntry s
    EncryptCallEffect s out (encryptPC base 0x43) (base + BitVec.ofNat 64 sboxOffset) ∧
      out.regs.get .rdi = s.regs.get .rbp ∧
      (∀ r, r ≠ .rdi → r ≠ .rsp → out.regs.get r = s.regs.get r) := by
  let args := execute encryptSboxArgs s
  have arguments : args = {s with regs := s.regs.set .rdi (s.regs.get .rbp), rip := s.rip + 3#64} := by
    change step (Crypto.Poly1305.X86_64.move .rdi .rbp) s = _
    exact move_effect s .rdi .rbp live
  have next : args.rip = encryptPC base 0x3e := by
    rw [arguments, show s.rip + 3#64 = encryptPC base 0x3e by rw [pc]; exact encrypt_pc_add base 0x3b 3]
  have ret : args.rip + 5#64 = encryptPC base 0x43 := by rw [next]; exact encrypt_pc_add base 0x3e 5
  have dest : args.rip + 5#64 + 0x5cd#64 = base + BitVec.ofNat 64 sboxOffset := by
    rw [next]
    unfold encryptPC
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.2.1
  obtain ⟨entry, stack, mem, active, reg⟩ :=
    aes_direct_call_effect args 0x5cd#64 (by rw [arguments]; exact live) (by rwa [dest])
  have oldStack : args.regs.get .rsp = s.regs.get .rsp := by
    rw [arguments]
    exact Regs.get_set_ne s.regs .rdi .rsp (s.regs.get .rbp) (by decide)
  dsimp only [encryptSboxEntry, encryptSboxCall]
  refine ⟨⟨entry.trans dest, ?_, ?_, active⟩, ?_, ?_⟩
  · rw [stack, oldStack]
    rfl
  · rw [mem, oldStack, ret, arguments]
    rfl
  · rw [reg _ (by decide), arguments]
    exact Regs.get_set_same s.regs .rdi (s.regs.get .rbp)
  · intro r first second
    rw [reg r second, arguments]
    exact Regs.get_set_ne _ _ _ _ first.symm

theorem encrypt_mix_call_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = encryptPC base 0x43)
    (target : canonical (mixPC base 0) = true) :
    let out := encryptMixEntry s
    EncryptCallEffect s out (encryptPC base 0x69) (mixPC base 0) ∧
      out.regs.get .rdi = s.regs.get .rbp ∧ out.regs.get .rsi = encryptMixKey s ∧
      out.regs.get .rdx = bitsliceDirectionAddress base (s.regs.get .r12 != 10#64) ∧
      (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rax → r ≠ .rsp → out.regs.get r = s.regs.get r) := by
  let args := execute encryptMixArgs s
  obtain ⟨data, key, columns, regs, memory, running, cursor⟩ := encrypt_mix_arguments s live
  have next : args.rip = encryptPC base 0x64 := by rw [cursor, pc]; exact encrypt_pc_add base 0x43 33
  have ret : args.rip + 5#64 = encryptPC base 0x69 := by rw [next]; exact encrypt_pc_add base 0x64 5
  have dest : args.rip + 5#64 + 0xea7#64 = mixPC base 0 := by
    rw [next]
    unfold encryptPC mixPC
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (base + ·) encrypt_call_targets.2.2.1
  obtain ⟨entry, stack, mem, active, keep⟩ := aes_direct_call_effect args 0xea7#64 running (by rwa [dest])
  have oldStack := regs .rsp (by decide) (by decide) (by decide) (by decide)
  dsimp only [encryptMixEntry, encryptMixCall]
  refine ⟨⟨entry.trans dest, ?_, ?_, active⟩, (keep _ (by decide)).trans data,
    (keep _ (by decide)).trans key, ?_, ?_⟩
  · rw [stack, oldStack]
    rfl
  · rw [mem, ret, oldStack, memory]
    rfl
  · rw [keep _ (by decide), columns, pc]
    by_cases last : s.regs.get .r12 = 10#64 <;>
      simp [last, encryptPC, bitsliceDirectionAddress, BitVec.add_assoc] <;> rfl
  · intro r first second third fourth fifth
    exact (keep r fifth).trans (regs r first second third fourth)

end Crypto.AES128CTR.X86_64

import Proofs.Secp256k1Sign.MacOutput
import Proofs.HMACSHA256.X86EntryProfileSerial

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.HMACSHA256.X86_64
open Crypto.Reference
open X86
open Crypto.X86_64 (byteView)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac32 hmacInner

structure MacPointers (s : Cpu) (sp : BitVec 64) : Prop where
  stack : s.regs.get .rsp = sp - 8#64
  scratch : s.regs.get .rdx = sp + 192#64
  tag : s.regs.get .rcx = sp + 392#64
  lower : 896 ≤ sp.toNat
  upper : sp.toNat + 424 ≤ 2^64

theorem mac_child_output {fast s t sp} {c : Mac} (ptr : MacPointers s sp) (small : c.m.size ≤ 97)
    (res : ProfileEntryResult fast s t c.key c.message 200) :
    MacOutput (byteView s.mem) (byteView t.mem) sp c := by
  have digest := res.digest (Mac.enough small)
  rw [ptr.tag] at digest
  refine ⟨digest,?_⟩
  intro p hp
  obtain ⟨work,buf,out⟩ := hp.separate ptr.lower ptr.upper 8 (profileEntryFrameBytes fast) (88 + c.m.size)
    (by cases fast <;> decide) (by omega)
  have same : t.mem.read p = s.mem.read p := by
    apply res.frame
    · simpa only [profileEntryWorkspace,ptr.stack,BitVec.ofNat_eq_ofNat,BitVec.sub_zero] using work
    · simpa only [Mac.message,ptr.scratch] using buf
    · simpa only [entryMac,ptr.tag] using out
  simp only [byteView,Arm64.Memory.ofFn,same]

theorem mac_child_execution {fast os base s sp authority} {c : Mac}
    (ptr : MacPointers s sp) (small : c.m.size ≤ 97)
    (caller : ProfileEntryCaller fast os base s c.key c.message 56 128 200 authority)
    (safe : ∀ p, ProfileEntryImages fast os base p → ¬ authority.writable p) :
    ∃ t, ProfileEntrySerial fast os base authority s c.key c.message 56 200
        (profileEntryScope fast os base s 56 128 200) t ∧
      ProfileEntryResult fast s t c.key c.message 200 ∧
      MacOutput (byteView s.mem) (byteView t.mem) sp c := by
  obtain ⟨t,run,res⟩ := profile_entry_serial _ _ _ _ _ _ _ _ _ _ caller safe
  exact ⟨t,run,res,mac_child_output ptr small res⟩

end Crypto.Secp256k1.Sign.X86_64

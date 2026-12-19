import Proofs.Secp256k1Sign.MacOutput
import Proofs.HMACSHA256.ARM64EntryProfileSerial

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.HMACSHA256.ARM64
open Crypto.Reference

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac32 hmacInner

structure MacPointers (s : Arm64.State) (sp : BitVec 64) : Prop where
  stack : s.sp = sp
  scratch : s.readReg64 .x2 = sp + 192#64
  tag : s.readReg64 .x3 = sp + 392#64
  lower : 896 ≤ sp.toNat
  upper : sp.toNat + 424 ≤ 2^64

theorem mac_child_output {fast s t sp} {c : Mac} (ptr : MacPointers s sp) (small : c.m.size ≤ 97)
    (res : ProfileEntryResult fast s t c.key c.message 200) :
    MacOutput s.mem t.mem sp c := by
  have digest := res.mac (Mac.enough small)
  rw [ptr.tag] at digest
  refine ⟨digest,?_⟩
  intro p hp
  obtain ⟨work,buf,out⟩ := hp.separate ptr.lower ptr.upper 0 (profileEntryFrameBytes fast) (88 + c.m.size)
    (by cases fast <;> decide) (by omega)
  apply res.frame
  · simpa only [profileEntryFrame,ptr.stack,BitVec.ofNat_eq_ofNat,BitVec.sub_zero] using work
  · simpa only [Mac.message,ptr.scratch] using buf
  · simpa only [entryMac,ptr.tag] using out

theorem mac_child_execution {fast os base sp authority} {s : Crypto.ARM64.CallFrame.State} {c : Mac}
    (ptr : MacPointers s.cpu sp) (small : c.m.size ≤ 97)
    (caller : ProfileEntryCaller fast os base s.cpu c.key c.message 56 128 200 authority) :
    ∃ t events, ProfileEntrySerial fast os base s c.key c.message 56 200 authority
        (profileEntryScope fast os base s.cpu 56 128 200) events t ∧
      ProfileEntryResult fast s.cpu t.cpu c.key c.message 200 ∧ t.fpcr = s.fpcr ∧
      MacOutput s.cpu.mem t.cpu.mem sp c := by
  obtain ⟨t,events,run,res,fpcr⟩ := profile_entry_serial _ _ _ s _ _ _ _ _ _ caller
  exact ⟨t,events,run,res,fpcr,mac_child_output ptr small res⟩

end Crypto.Secp256k1.Sign.ARM64

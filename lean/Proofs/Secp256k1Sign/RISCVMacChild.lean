import Proofs.Secp256k1Sign.MacOutput
import Proofs.HMACSHA256.RISCV64EntryExecution

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.HMACSHA256.RISCV64
open Crypto.Reference
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac32 hmacInner

structure MacPointers (s : CPU) (sp : BitVec 64) : Prop where
  stack : s.reg 2#5 = sp
  scratch : s.reg 12#5 = sp + 192#64
  tag : s.reg 13#5 = sp + 392#64
  lower : 896 ≤ sp.toNat
  upper : sp.toNat + 424 ≤ 2^64

theorem mac_child_output {s t sp} {c : Mac} (ptr : MacPointers s sp) (small : c.m.size ≤ 97)
    (res : EntryResult s t 200 (hmacSha256 c.key c.message 200)) :
    MacOutput s.mem t.mem sp c := by
  have enough := Mac.enough small
  unfold EntryResult at res
  rw [hmacSha256,if_neg (Nat.not_lt_of_le enough)] at res
  obtain ⟨_,_,_,_,digest,_,frame⟩ := res
  rw [ptr.tag] at digest
  refine ⟨digest,?_⟩
  intro p hp
  obtain ⟨work,buf,out⟩ := hp.separate ptr.lower ptr.upper 0 896 (88 + c.m.size)
    (by decide) (by omega)
  apply frame
  · simpa only [entryWorkspace,ptr.stack,BitVec.ofNat_eq_ofNat,BitVec.sub_zero] using work
  · simpa only [entryScratchWritten,hmacInner_length,Mac.message,ptr.scratch,← Nat.add_assoc] using buf
  · simpa only [entryMac,ptr.tag] using out

theorem mac_child_execution {base s sp} {c : Mac}
    (ptr : MacPointers s sp) (small : c.m.size ≤ 97)
    (caller : EntryCall base s c.key c.message 56 128 200) :
    ∃ t events, ProgramExecution base s events t ∧
      events.length ≤ entryStepBound c.key.bytes.size c.message.bytes.size 200 ∧
      EntryTrace base s c.key c.message 200 events ∧ PreservesPointers s t ∧
      EntryResult s t 200 (hmacSha256 c.key c.message 200) ∧ MacOutput s.mem t.mem sp c := by
  obtain ⟨t,events,run,bound,res,trace,ptrs⟩ := entry_execution_with_pointers caller
  exact ⟨t,events,run,bound,trace,ptrs,res,mac_child_output ptr small res⟩

end Crypto.Secp256k1.Sign.RISCV64

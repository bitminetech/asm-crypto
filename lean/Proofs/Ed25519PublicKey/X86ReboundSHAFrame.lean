
import Proofs.Ed25519PublicKey.X86ReboundSHAReplay
import Proofs.Ed25519PublicKey.X86CallerExpandSuffix

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.SHA512Blocks.X86_64.Caller (CallerEntry seedDescriptor callScope logicalAuthority caller_granted)
open Crypto.SHA512Block.X86_64 (MachineSeedPath seedDecode)
open Crypto.Reference.SHA512Block (hashSeed)

structure FramedSeed {base : Val} {authority : Authority} (s : Cpu)
    (seed : Vector UInt8 32) (call : CallerEntry base s (seedDescriptor seed) 56 authority) (out : Cpu) : Prop where
  native : Crypto.SHA512Blocks.X86_64.Caller.Seed.Result s seed call out
  frame : ∀ p, ¬ (Crypto.SHA512Blocks.X86_64.Caller.callScope base s 56).exclusive p → out.mem.read p = s.mem.read p

theorem matchedFramedSHA {windows : Bool} {base : Val} {s t : Cpu} {a b : Vector UInt8 32} {authority : Authority}
    (left : CallerEntry (imageBase windows base .sha512) s (seedDescriptor a) 56 authority)
    (right : CallerEntry (imageBase windows base .sha512) t (seedDescriptor b) 56 authority)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (descriptor : s.regs.get .rdi = t.regs.get .rdi)
    (output : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events outA outB, Replay windows base authority s events outA ∧ Replay windows base authority t events outB ∧
      FramedSeed s a left outA ∧ FramedSeed t b right outB ∧ events.length ≤ 25000 := by
  obtain ⟨events, sa, sb, ranA, ranB, resultA, resultB, count⟩ :=
    Crypto.SHA512Blocks.X86_64.Caller.Seed.matched left right stack descriptor output
  have aGrant := caller_granted left
  have bGrant := caller_granted right
  exact ⟨events, sa, sb, Replay.fromSHA aGrant.1 aGrant.2.1 aGrant.2.2 ranA,
    Replay.fromSHA bGrant.1 bGrant.2.1 bGrant.2.2 ranB,
    ⟨resultA, ranA.keepsReadOnly⟩, ⟨resultB, ranB.keepsReadOnly⟩, count⟩

private theorem fromExpandPath {windows base authority s out}
    (path : MachineSeedPath expandDecode (expandImage windows) (imageBase windows base .expand) authority s out) :
    ∃ events, Replay windows base authority s events out := by
  obtain ⟨_, events, proof⟩ := path
  refine ⟨events, ?_⟩
  induction proof with
  | nil => exact .nil _
  | step live fetched form accesses grants more ih =>
    exact .step .expand fetched (.scalar live form accesses) grants ih

theorem expandSuffix_rebound {windows base auth s before seed returnPC}
    (entry : ExpandClampMemory windows (imageBase windows base .expand) auth s)
    (data : ExpandSuffixData s seed before returnPC) (link : canonical returnPC = true)
    (rights : ∀ j < 56, canonical (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + 72#64 + BitVec.ofNat 64 j)) :
    ExpandSuffixResult windows base auth s seed before returnPC ∧
      ∃ events, Replay windows base auth s events (run expandRestore (run expandClamp s)) := by
  have result := expandSuffix_fromMemory entry data link rights
  obtain ⟨clamped⟩ := result.clamp
  obtain ⟨restored⟩ := result.restore
  obtain ⟨first, beforeReturn⟩ := fromExpandPath (MachineSeedPath.fragment clamped)
  obtain ⟨last, endPath⟩ := fromExpandPath (MachineSeedPath.fragment restored)
  exact ⟨result, first ++ last, beforeReturn.append endPath⟩

end Crypto.Ed25519.PublicKey.X86_64.Rebound

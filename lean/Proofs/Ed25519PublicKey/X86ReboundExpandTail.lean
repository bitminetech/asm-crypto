
import Proofs.Ed25519PublicKey.X86ReboundExpandTailData

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (address_delta)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (seedCall machineSeedCall_replays)
open Crypto.SHA512Blocks.X86_64.Caller (CallerEntry seedDescriptor callMemory)
open Crypto.Reference.SHA512Block (hashSeed)

private theorem outside {p : Val} {region : Region}
    (gap : region.bytes ≤ (p - region.base).toNat) : ¬ region.Contains p := by
  rintro ⟨first, last⟩
  rw [BitVec.toNat_sub_of_le (by exact first)] at gap
  omega

private theorem savedGaps (sp : Val) (i : Fin 56) :
    1032 ≤ (sp - 48#64 + BitVec.ofNat 64 i.val - (sp - 128#64 - 1032#64)).toNat ∧
      64 ≤ (sp - 48#64 + BitVec.ofNat 64 i.val - (sp + 8#64)).toNat := by
  have cancel (x a b : Val) : x + a - (x + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      x + a = a + x := by ac_rfl
      _ = (a - b + b) + x := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (x + b) := by ac_rfl
  rw [BitVec.sub_sub sp 128#64 1032#64]
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel]
  revert i
  decide +kernel

theorem savedBeforeSHA {windows base auth s} (p : ExpandPrefixPlacement windows (base + 1040#64) auth s)
    (ready : ExpandSeedSnapshot s) (dest : s.regs.get .rdi = s.regs.get .rsp + 8#64) (i : Fin 56) :
    ¬ (Crypto.SHA512Blocks.X86_64.Caller.callScope (imageBase windows base .sha512)
      (expandSHAEntry windows s) 56).exclusive (savedBase s + BitVec.ofNat 64 i.val) := by
  have call := expandHashEntry_data p ready
  have gap := savedGaps (s.regs.get .rsp) i
  intro writes
  rcases writes with digest | frame
  · apply outside (region := (callMemory (imageBase windows base .sha512) (expandSHAEntry windows s) 56).digest) _ digest
    change 64 ≤ (savedBase s + BitVec.ofNat 64 i.val - (expandSHAEntry windows s).regs.get .rsi).toNat
    rw [call.output, dest]
    exact gap.2
  · apply outside (region := (callMemory (imageBase windows base .sha512) (expandSHAEntry windows s) 56).frame) _ frame
    change 1032 ≤ (savedBase s + BitVec.ofNat 64 i.val - ((expandSHAEntry windows s).regs.get .rsp - 1032#64)).toNat
    rw [call.stack]
    exact gap.1

theorem shaReturnLink {windows base auth s out seed}
    (p : ExpandPrefixPlacement windows (base + 1040#64) auth s)
    (call : CallerEntry (imageBase windows base .sha512) (expandSHAEntry windows s) (seedDescriptor seed) 56 auth)
    (result : FramedSeed (expandSHAEntry windows s) seed call out) :
    out.rip = imageBase windows base .expand + 89#64 := by
  have view := machineSeedCall_replays expandDecode (expandImage windows) (base + 1040#64)
    auth _ 84 (hashOffset windows - 89#64) (by decide) (expand_decodes windows).2.2.2.2.1 p.call
  have link : (expandSHAEntry windows s).mem.readSize .q ((expandSHAEntry windows s).regs.get .rsp) =
      (expandCallSite s).rip + 5#64 := view.returnWord
  rw [result.native.abi.returnPC, link, p.call.site, BitVec.add_assoc]
  cases windows <;> rfl

set_option maxRecDepth 8192 in
theorem reboundExpandTail {windows base authority s out seed}
    (p : ExpandPrefixPlacement windows (base + 1040#64) authority s)
    (ready : ExpandSeedSnapshot s)
    (call : CallerEntry (imageBase windows base .sha512) (expandSHAEntry windows s) (seedDescriptor seed) 56 authority)
    (result : FramedSeed (expandSHAEntry windows s) seed call out)
    (dest : s.regs.get .rdi = s.regs.get .rsp + 8#64)
    (text : loaded (expandImage windows) (imageBase windows base .expand) out)
    (code : CodeAuthority (expandImage windows) (imageBase windows base .expand) authority)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (read : ∀ j < 32, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get .rdi + BitVec.ofNat 64 j))
    (write : ∀ j < 32, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rdi + BitVec.ofNat 64 j))
    (saved : ∀ j < 56, canonical (savedBase s + BitVec.ofNat 64 j) = true ∧
      authority.readable (savedBase s + BitVec.ofNat 64 j)) :
    ExpandSuffixResult windows base authority out seed s (s.mem.readSize .q (s.regs.get .rsp)) ∧
      ∃ events, Replay windows base authority out events (run expandRestore (run expandClamp out)) := by
  have data := reboundSuffixData p ready call result dest (savedBeforeSHA p ready dest)
  have head := call_operands (expandCallSite s) (hashOffset windows - 89#64) p.call.live p.call.canonical
  have output : out.regs.get .rbx = s.regs.get .rdi :=
    (result.native.abi.saved ⟨0, by decide⟩).trans (head.2.2.2.1.trans (expandPrefix_destinationHeld s ready.live))
  have frame : out.regs.get .rsp + 72#64 = savedBase s := by
    rw [data.stack, savedBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine expandSuffix_rebound ⟨text, code, shaReturnLink p call result, result.native.abi.live, ?_, ?_⟩ data link ?_
  · intro j fits
    rw [output]
    exact read j fits
  · intro j fits
    rw [output]
    exact write j fits
  · intro j fits
    rw [frame]
    exact saved j fits

end Crypto.Ed25519.PublicKey.X86_64.Rebound

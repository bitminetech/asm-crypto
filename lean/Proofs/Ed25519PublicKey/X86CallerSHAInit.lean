import Proofs.Ed25519PublicKey.X86SeedWrapperInitAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (wrapperImage wrapperInitImage)
open Crypto.X86_64.FieldReplay (loaded)

structure CallerSHAInitMemory (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  expand : CallerExpandMemory windows base auth s
  wrapperCode : CodeAuthority wrapperImage (imageBase windows base .sha512) auth
  wrapperBytes : loaded wrapperImage (imageBase windows base .sha512) s
  initCode : CodeAuthority wrapperInitImage (imageBase windows base .sha512 + 80#64) auth
  initBytes : loaded wrapperInitImage (imageBase windows base .sha512 + 80#64) s
  stack : ∀ j < 656, canonical ((s.regs.get .rsp - 656#64) + BitVec.ofNat 64 j) = true ∧
    auth.writable ((s.regs.get .rsp - 656#64) + BitVec.ofNat 64 j)
  link : ∀ j < 8, canonical ((s.regs.get .rsp - 656#64) + BitVec.ofNat 64 j) = true ∧
    auth.readable ((s.regs.get .rsp - 656#64) + BitVec.ofNat 64 j)
  iv : ∀ j < 64,
    canonical ((imageBase windows base .sha512 + 0x990#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((imageBase windows base .sha512 + 0x990#64) + BitVec.ofNat 64 j)

theorem linkedExpandHash {windows base auth s} (c : CallerExpandMemory windows base auth s) :
    LinkedPath windows base auth s (expandSHAEntry windows (publicExpandEntry s)) := by
  have root := publicKeyLinkedEntry_fromMemory (windows := windows) c.top
  have position := (expandOffsets windows base).1
  have code := publicKeyExpandPrefix_placement c
  rw [position] at code
  exact root.trans (expandPrefix_linkedPath code)

set_option maxRecDepth 8192 in
theorem publicKeySHAInit_memory {windows base auth s seed}
    (c : CallerSHAInitMemory windows base auth s) (data : CallerHashSeed windows s seed) :
    SeedWrapperInitMemory (imageBase windows base .sha512) auth (expandSHAEntry windows (publicExpandEntry s)) := by
  have prefixPath := linkedExpandHash c.expand
  obtain ⟨_, exactPrefix⟩ := prefixPath
  have setup := publicKeyExpandPrefix_placement c.expand
  let e := publicExpandEntry s
  let h := expandSHAEntry windows e
  have offset := (expandOffsets windows base).2
  have shape := Crypto.HMACSHA256.X86_64.direct_call (expandCallSite e) (hashOffset windows - 89#64)
    setup.call.live setup.call.canonical
  have answer : h = _ := shape
  have live : h.ms = none := by rw [answer]; exact setup.call.live
  have pc : h.rip = imageBase windows base .sha512 := by
    rw [answer]
    change (expandCallSite e).rip + 5#64 + (hashOffset windows - 89#64) = _
    rw [setup.call.site, ← offset]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have rest : 84#64 + (5#64 + (hashOffset windows + (-89#64))) = hashOffset windows := by
      calc
        _ = hashOffset windows + ((84#64 + 5#64) + (-89#64)) := by ac_rfl
        _ = hashOffset windows := by
          rw [show (84#64 + 5#64) + (-89#64) = 0#64 from rfl, BitVec.add_zero]
    rw [rest]
  have stack : h.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show h.regs.get .rsp = _ from data.data.stack, (publicKeyExpandEntry_fromMemory c.expand.top).stack, BitVec.sub_sub]
    rfl
  refine ⟨pc, live, c.wrapperCode, exactPrefix.keepsText c.wrapperBytes c.wrapperCode,
    c.initCode, exactPrefix.keepsText c.initBytes c.initCode, ?_, ?_, c.iv⟩
  · intro j fit
    rw [stack, BitVec.sub_sub]
    exact c.stack j (by omega)
  · intro j fit
    rw [stack, BitVec.sub_sub]
    exact c.link j fit

theorem publicKeySHAInit_placement {windows base auth s seed}
    (c : CallerSHAInitMemory windows base auth s) (data : CallerHashSeed windows s seed) :
    SeedWrapperInitPlacement (imageBase windows base .sha512) auth (expandSHAEntry windows (publicExpandEntry s)) :=
  seedWrapperInit_placement (publicKeySHAInit_memory c data)

end Crypto.Ed25519.PublicKey.X86_64

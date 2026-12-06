import Proofs.Ed25519PublicKey.X86CallerEncodeLocal
import Proofs.Ed25519PublicKey.X86EncoderPublicTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)

structure EncoderNativeImages (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  head : loaded encodeImage (imageBase windows root .pointEncode) s
  code : CodeAuthority encodeImage (imageBase windows root .pointEncode) auth
  power : loaded powerImage (imageBase windows root .fieldPower) s
  powerCode : CodeAuthority powerImage (imageBase windows root .fieldPower) auth
  mul : fieldLoaded .mul (imageBase windows root .fieldMul) s
  mulCode : CodeAuthority (fieldImage .mul) (imageBase windows root .fieldMul) auth
  freeze : Crypto.Ed25519.Freeze.X86_64.loaded freezeImage (imageBase windows root .fieldFreeze) s
  freezeCode : CodeAuthority freezeImage (imageBase windows root .fieldFreeze) auth

private theorem freezeNativeLoaded {a : Val} {s : Cpu} :
    Crypto.Ed25519.Freeze.X86_64.loaded freezeImage a s ↔ loaded freezeImage a s := Iff.rfl

theorem EncoderNativeImages.follow {windows root auth s t} (images : EncoderNativeImages windows root auth s)
    (path : LinkedPath windows root auth s t) : EncoderNativeImages windows root auth t := by
  obtain ⟨_, trace⟩ := path
  have mul := images.mul
  rw [nativeLoaded] at mul
  have leaf := trace.keepsText mul images.mulCode
  rw [← nativeLoaded] at leaf
  exact ⟨trace.keepsText images.head images.code, images.code, trace.keepsText images.power images.powerCode, images.powerCode,
    leaf, images.mulCode, freezeNativeLoaded.mpr (trace.keepsText (freezeNativeLoaded.mp images.freeze) images.freezeCode), images.freezeCode⟩

theorem encoderAffineOffset {call : EncodeCall} (a : call = .affineX ∨ call = .affineY) (windows : Bool) (root : Val) :
    imageBase windows root .pointEncode + call.target = imageBase windows root .fieldMul := by
  rcases a with rfl | rfl <;> cases windows <;> simp only [imageBase, x86Profile, routineExtent, EncodeCall.target, BitVec.add_assoc] <;> rfl

theorem encoderFreezeOffset {call : EncodeCall} (a : call = .freezeX ∨ call = .freezeY) (windows : Bool) (root : Val) :
    imageBase windows root .pointEncode + call.target = imageBase windows root .fieldFreeze := by
  rcases a with rfl | rfl <;> cases windows <;> simp only [imageBase, x86Profile, routineExtent, EncodeCall.target, BitVec.add_assoc] <;> rfl

structure EncoderLeafResult (windows : Bool) (root : Val) (auth : Authority) (call : EncodeCall) (s : Cpu) : Prop where
  branch : CallerEncodeBranch call (imageBase windows root .pointEncode) auth s
  arguments : EncodeBranchValues call s
  place : EncodeCallPlacement call (imageBase windows root .pointEncode) auth s
  path : LinkedPath windows root auth s (encodeAfter call (imageBase windows root .pointEncode) s)
  before : LinkedPath windows root auth s (encodeCallEntry call s)
  pc : (encodeAfter call (imageBase windows root .pointEncode) s).rip =
    imageBase windows root .pointEncode + BitVec.ofNat 64 (call.offset + 5)
  stack : (encodeAfter call (imageBase windows root .pointEncode) s).regs.get .rsp = s.regs.get .rsp
  out : (encodeAfter call (imageBase windows root .pointEncode) s).regs.get .rbx = call.savedOutput s
  point : (encodeAfter call (imageBase windows root .pointEncode) s).regs.get .rbp = call.savedPoint s
  live : (encodeAfter call (imageBase windows root .pointEncode) s).ms = none

structure EncoderAffineRun (windows : Bool) (root : Val) (auth : Authority) (call : EncodeCall) (s : Cpu) : Prop where
  which : call = .affineX ∨ call = .affineY
  native : EncoderLeafResult windows root auth call s
  value : FieldResult .mul (encodeCallEntry call s) (encodeAfter call (imageBase windows root .pointEncode) s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerEncoder_affineRun {windows root auth call s} (which : call = .affineX ∨ call = .affineY)
    (images : EncoderNativeImages windows root auth s) (w : EncoderLocalWindows auth s)
    (pc : s.rip = imageBase windows root .pointEncode + BitVec.ofNat 64 (encoderArgumentOffset call))
    (point : s.regs.get .rbp = s.regs.get .rsp + 224#64) (live : s.ms = none) :
    EncoderAffineRun windows root auth call s := by
  let base := imageBase windows root .pointEncode
  let entered := encodeCallEntry call s
  let after := encodeAfter call base s
  have offset := encoderAffineOffset which windows root
  have target : canonical (base + call.target) = true := by
    rw [show base + call.target = _ from offset]
    simpa only [BitVec.add_zero] using (images.mulCode.code 0 (by decide +kernel)).1
  have branch := callerEncoderBranch_fromMemory images.head images.code pc live (encoderLinkWrite w) target
  have pre := encodeBranch_linked branch
  have bind := encodeBranch_values branch live
  have things := images.follow pre
  have input := callerEncoder_affine which w point branch live (offset.symm ▸ things.mul) (offset.symm ▸ things.mulCode) images.code
  have place := fieldCall_fromMemory input
  have outputEq : after = execute (fieldOperations .mul) entered := by
    rcases which with rfl | rfl <;> rfl
  have calleePlace : EncodeCalleePlacement call base auth entered := by
    rcases which with rfl | rfl <;> exact place
  have named : FieldPlacement .mul (imageBase windows root .fieldMul) auth entered := offset ▸ place
  obtain ⟨events, path, _⟩ := field_linkedTracePublic (windows := windows) (base := root) .mul named named ⟨rfl, rfl, rfl, rfl⟩
  have linked : LinkedPath windows root auth entered after := outputEq.symm ▸ ⟨events, path⟩
  have value : FieldResult .mul entered after := outputEq.symm ▸ field_result place ⟨input.linkCanonical, input.linkApart⟩
  have stack : after.regs.get .rsp = s.regs.get .rsp := by
    rw [value.stack, show entered.regs.get .rsp = _ from branch.stack, BitVec.sub_add_cancel]
  exact ⟨which, ⟨branch, bind, ⟨branch.args, branch.direct, calleePlace⟩, pre.trans linked, pre,
    value.link.trans branch.link, stack, (value.regs 0).trans bind.out, (value.regs 1).trans bind.point, value.live⟩, value⟩

structure EncoderFreezeRun (windows : Bool) (root : Val) (auth : Authority) (call : EncodeCall) (s : Cpu) : Prop where
  which : call = .freezeX ∨ call = .freezeY
  native : EncoderLeafResult windows root auth call s
  value : CallerFreezeResult (encodeCallEntry call s) (encodeAfter call (imageBase windows root .pointEncode) s)
  transfer : FieldReturn (encodeCallEntry call s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerEncoder_freezeRun {windows root auth call s} (which : call = .freezeX ∨ call = .freezeY)
    (images : EncoderNativeImages windows root auth s) (w : EncoderLocalWindows auth s)
    (pc : s.rip = imageBase windows root .pointEncode + BitVec.ofNat 64 (encoderArgumentOffset call))
    (live : s.ms = none) :
    EncoderFreezeRun windows root auth call s := by
  let base := imageBase windows root .pointEncode
  let entered := encodeCallEntry call s
  let after := encodeAfter call base s
  have offset := encoderFreezeOffset which windows root
  have target : canonical (base + call.target) = true := by
    rw [show base + call.target = _ from offset]
    simpa only [BitVec.add_zero] using (images.freezeCode.code 0 (by decide +kernel)).1
  have branch := callerEncoderBranch_fromMemory images.head images.code pc live (encoderLinkWrite w) target
  have pre := encodeBranch_linked branch
  have bind := encodeBranch_values branch live
  have things := images.follow pre
  have input := callerEncoder_freeze which w branch live (offset.symm ▸ things.freeze) (offset.symm ▸ things.freezeCode) images.code
  have place := callerFreeze_placement input
  have outputEq : after = execute Crypto.Ed25519.Freeze.X86_64.program entered := by
    rcases which with rfl | rfl <;> rfl
  have calleePlace : EncodeCalleePlacement call base auth entered := by
    rcases which with rfl | rfl <;> exact place
  have named : FreezePlacement (imageBase windows root .fieldFreeze) auth entered := offset ▸ place
  obtain ⟨events, path⟩ := freeze_replays named
  have linked : LinkedPath windows root auth entered after :=
    outputEq.symm ▸ ⟨events, LinkedReplay.fromFreeze (routine := .fieldFreeze) (fun _ => rfl) path⟩
  have value : CallerFreezeResult entered after := outputEq.symm ▸ callerFreeze_result _ input.live input.transfer
  have stack : after.regs.get .rsp = s.regs.get .rsp := by
    rw [value.stack, show entered.regs.get .rsp = _ from branch.stack, BitVec.sub_add_cancel]
  exact ⟨which, ⟨branch, bind, ⟨branch.args, branch.direct, calleePlace⟩, pre.trans linked, pre,
    value.link.trans branch.link, stack, (value.regs 0).trans bind.out, (value.regs 1).trans bind.point, value.live⟩, value, input.transfer⟩

end Crypto.Ed25519.PublicKey.X86_64

import Proofs.Ed25519PublicKey.X86SHAZeroPadAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure CallerSHAZeroPad (base : Val) (auth : Authority) (s : Cpu) (seed : Vector UInt8 32) : Prop where
  marker : CallerSHAFinalMarker base auth s seed
  zeroes : SHAZeroPadMemory base auth (finalMarked s)
  view : SHAFinalMarkerView (finalSaved s) (finalMarked s)

set_option maxRecDepth 8192 in
theorem publicKeySHA_zeroPadMemory {windows base auth s seed} (caller : CallerSHAFinalMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (pad : ∀ j, 32 ≤ j → j < 128 → canonical ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j)) :
    CallerSHAZeroPad (imageBase windows base .sha512 + 400#64) auth
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed := by
  let image := imageBase windows base .sha512 + 400#64
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let final := wrapperFinalEntry sha
  let saved := finalSaved final
  let ready := finalMarked final
  have marker : canonical (s.regs.get .rsp - 544#64) = true ∧ auth.writable (s.regs.get .rsp - 544#64) := by
    have address : s.regs.get .rsp - 576#64 + BitVec.ofNat 64 32 = s.regs.get .rsp - 544#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [← address]
    exact pad 32 (by decide) (by decide)
  have atMarker := publicKeySHA_finalMarkerMemory caller seedData geometry marker
  have assemble := seedFinalMarker_fromMemory atMarker.ready
  have view : SHAFinalMarkerView saved ready := seedFinalMarker_effect saved atMarker.ready.live atMarker.ready.count
  have dispatch := publicKeySHA_finalDispatch caller seedData geometry
  have start : ready.rip = image + 40#64 := by
    rw [view.pc, show saved.rip = _ from atMarker.ready.pc, BitVec.add_assoc]
    rfl
  have stack : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.copy.update.init.expand.top).stack, BitVec.sub_sub]
    rfl
  have savedCtx : saved.regs.get .rdi = final.regs.get .rdi := by
    rw [show saved = _ from Crypto.Poly1305.X86_64.caller_enter_execution final 8#64 4 dispatch.place.live,
      (Crypto.Poly1305.X86_64.entered_caller_state final 8#64 4).2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have buffer : ready.regs.get .r12 = s.regs.get .rsp - 576#64 := by
    rw [view.buffer, savedCtx, dispatch.place.ctx, stack, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have zeroInput : SeedZeroInput ready := by
    refine ⟨view.count, view.live, ?_, ?_⟩
    · rw [start]
      exact (caller.finalCode.code 40 (by decide +kernel)).1
    · rw [start, BitVec.add_assoc]
      exact (caller.finalCode.code 59 (by decide +kernel)).1
  exact ⟨atMarker, ⟨fragment_keepsText assemble atMarker.ready.code atMarker.ready.text,
    atMarker.ready.code, start, zeroInput, fun j low hi => by rw [buffer]; exact pad j (by omega) hi⟩, view⟩

end Crypto.Ed25519.PublicKey.X86_64

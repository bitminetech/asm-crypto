import Proofs.Ed25519PublicKey.X86SHAFinalMarkerAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure CallerSHAFinalMarker (base : Val) (auth : Authority) (s : Cpu) (seed : Vector UInt8 32) : Prop where
  before : SHAFinalSaveMemory base auth s
  ready : SHAFinalMarkerMemory base auth (finalSaved s)
  seedBytes : SeedFinalCallerSeed (finalSaved s) seed

set_option maxRecDepth 8192 in
theorem publicKeySHA_finalMarkerMemory {windows base auth s seed} (caller : CallerSHAFinalMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (marker : canonical (s.regs.get .rsp - 544#64) = true ∧ auth.writable (s.regs.get .rsp - 544#64)) :
    CallerSHAFinalMarker (imageBase windows base .sha512 + 400#64) auth
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let final := wrapperFinalEntry sha
  let saved := finalSaved final
  have dispatch := publicKeySHA_finalDispatch caller seedData geometry
  have atEntry := publicKeySHA_finalSaveMemory caller seedData geometry
  have before := seedFinal_saveFromMemory atEntry
  have ready := caller_enter_execution final 8#64 4 dispatch.place.live
  have regs := entered_caller_state final 8#64 4
  have seed := seedWrapper_finalSeed dispatch.place (publicKeySHA_updatedSeed caller.copy seedData geometry)
  have ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64 := by
    rw [dispatch.place.ctx, dispatch.place.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stored := finalSaved_seed dispatch.place.live ctx seed
  have beforeContext : saved.regs.get .rdi = final.regs.get .rdi := by
    rw [show saved = _ from ready, regs.2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have shaSP : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.copy.update.init.expand.top).stack, BitVec.sub_sub]
    rfl
  have count : saved.regs.get .rdi + 64#64 = s.regs.get .rsp - 584#64 := by
    rw [beforeContext, dispatch.place.ctx, shaSP, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have mark : saved.regs.get .rdi + 104#64 = s.regs.get .rsp - 544#64 := by
    rw [beforeContext, dispatch.place.ctx, shaSP, BitVec.sub_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have pc : saved.rip = (imageBase windows base .sha512 + 400#64) + 14#64 := by
    rw [show saved = _ from ready, regs.2.1, dispatch.place.pc]
    rfl
  have live : saved.ms = none := by
    rw [show saved = _ from ready, regs.1]
    exact dispatch.place.live
  exact ⟨atEntry, ⟨fragment_keepsText before atEntry.code atEntry.text, atEntry.code, pc, live,
      stored.count, fun j fit => by rw [count]; exact ⟨(caller.copy.count j fit).1, (caller.copy.count j fit).2.1⟩,
      by rw [mark]; exact marker⟩, stored⟩

end Crypto.Ed25519.PublicKey.X86_64

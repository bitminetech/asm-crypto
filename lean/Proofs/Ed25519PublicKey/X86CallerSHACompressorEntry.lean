import Proofs.Ed25519PublicKey.X86CallerSHACompressor
import Proofs.Ed25519PublicKey.X86LinkedHash

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure CallerSHACompressorMemory (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  final : CallerSHAFinalMemory windows base auth s
  compressorStack : ∀ j < 8, canonical (s.regs.get .rsp - 720#64 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp - 720#64 + BitVec.ofNat 64 j)
  compressorCode : CodeAuthority blockImage (imageBase windows base .shaBlocks) auth
  compressorBytes : loaded blockImage (imageBase windows base .shaBlocks) s

structure CallerSHACompressorEntry (windows : Bool) (base : Val) (auth : Authority) (s final : Cpu) : Prop where
  path : LinkedPath windows base auth s (finalBlockEntry final)
  dispatch : SHAFinalCompressorDispatch (imageBase windows base .shaFinal) auth final
  stack : (finalBlockEntry final).regs.get .rsp = s.regs.get .rsp - 720#64
  code : CodeAuthority blockImage (imageBase windows base .shaBlocks) auth
  text : loaded blockImage (imageBase windows base .shaBlocks) (finalBlockEntry final)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem publicKeySHA_compressorEntry {windows base auth s seed}
    (caller : CallerSHACompressorMemory windows base auth s) (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (pad : ∀ j, 32 ≤ j → j < 128 → canonical ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j)) :
    CallerSHACompressorEntry windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) := by
  let final := wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))
  let site := finalCallSite final
  let addr := imageBase windows base .shaFinal
  have earlier := publicKeySHA_finalDispatch caller.final seedData geometry
  have offset := wrapperOffsets windows base
  have padded := publicKeySHA_zeroPadMemory caller.final seedData geometry pad
  have ready : CallerSHAZeroPad addr auth final seed := by
    change CallerSHAZeroPad (imageBase windows base .shaFinal) auth final seed
    rw [← offset.2.2.1]
    exact padded
  have stackSlot (j : Nat) (fit : j < 8) :
      canonical (final.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) = true ∧
        auth.writable (final.regs.get .rsp - 64#64 + BitVec.ofNat 64 j) := by
    rw [show final.regs.get .rsp = _ from earlier.stack, BitVec.sub_sub]
    exact caller.compressorStack j fit
  have target : canonical (addr + 272#64) = true := by
    rw [show addr + 272#64 = imageBase windows base .shaBlocks from offset.2.2.2]
    simpa only [BitVec.add_zero] using (caller.compressorCode.code 0 (by decide +kernel)).1
  have dispatch := seedSHACompressorDispatch ready stackSlot target
  have linked := seedCall_replays finalImage addr auth site 151 116#64 (by decide) wrapper_calls.2.2.2 dispatch.call
  have prelude := LinkedPath.fromScalar (windows := windows) (base := base) (routine := .shaFinal)
    (fun _ => rfl) (finalPrelude_replays addr auth final dispatch.prelude)
  have call := LinkedPath.fromCall (windows := windows) (base := base) (routine := .shaFinal) (fun _ => rfl) linked
  have path := earlier.path.trans (prelude.trans call)
  have sp : (finalBlockEntry final).regs.get .rsp = s.regs.get .rsp - 720#64 := by
    rw [show (finalBlockEntry final).regs.get .rsp = _ from linked.stack, show site.regs.get .rsp = _ from dispatch.stack,
      show final.regs.get .rsp = _ from earlier.stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  obtain ⟨_, traced⟩ := path
  exact ⟨⟨_, traced⟩, dispatch, sp, caller.compressorCode,
    traced.keepsText caller.compressorBytes caller.compressorCode⟩

end Crypto.Ed25519.PublicKey.X86_64

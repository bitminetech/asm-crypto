import Proofs.Ed25519PublicKey.ARM64CallerExpandData
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.SHA512Block.ARM64 (wrapperInitEntry wrapperInitSite wrapperStart_replays wrapperCall_replays)
open Crypto.Reference.SHA512Block (Word initial)

def initHashAddress (windows : Bool) (base : Word) : Word :=
  if windows then base + 27312#64 else base - 64#64

def InitHashLoaded (windows : Bool) (base : Word) (s : Arm64.State) : Prop :=
  ∀ i : Fin 8, s.mem.read64 (initHashAddress windows base + BitVec.ofNat 64 (8 * i.val)) =
    initial.words.get i

theorem initPoolAddress (windows : Bool) (base : Word) :
    base + 832#64 + expandHashOffset windows + 112#64 + 2080#64 = initHashAddress windows base := by
  cases windows <;>
    simp [expandHashOffset, initHashAddress, BitVec.add_assoc, BitVec.sub_eq_add_neg]

attribute [local irreducible] publicKeyExpandEntry expandSHAEntry wrapperInitEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem initWrapperPC {windows base s} (path : PublicKeyPlacement windows base s) :
    (expandSHAEntry windows (publicKeyExpandEntry s)).pc = base + 832#64 + expandHashOffset windows := by
  have native := path.expand
  have expandedText : (expandProgram windows (base + 832#64)).CodeLoaded
      (expandCallSite (publicKeyExpandEntry s)).mem := by
    have serial := publicKey_replays windows base s path
    exact serial.expand.setup.keepCode path.expandText
  unfold expandSHAEntry
  exact (expandCall_replays windows (base + 832#64) (expandCallSite (publicKeyExpandEntry s))
    native.sitePC expandedText native.siteLive).2.target

theorem ivLiteralContains {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (off : Nat) (fit : off < 64) :
    (literalRegion (armProfile windows) base .initialHash).Contains
      (initHashAddress windows base + BitVec.ofNat 64 off) := by
  have valid := geometry.literalExtent .initialHash
  cases windows
  · rw [initHashAddress, if_neg Bool.false_ne_true, BitVec.sub_eq_add_neg]
    exact caller_region_contains_offset _ valid off fit
  · exact caller_region_contains_offset _ valid off fit

set_option maxRecDepth 8192 in
theorem publicKey_initHashWord {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (loaded : InitHashLoaded windows base s) :
    ∀ i : Fin 8, Crypto.SHA512.ARM64.readIV (wrapperInitEntry (expandSHAEntry windows (publicKeyExpandEntry s))) i.val =
      initial.words.get i := by
  let sha := expandSHAEntry windows (publicKeyExpandEntry s)
  let init := wrapperInitEntry sha
  let wb := base + 832#64 + expandHashOffset windows
  have native := publicKey_replays windows base s path
  have shaPC : sha.pc = wb := initWrapperPC path
  have shaAlive : sha.status = .Running := by
    obtain ⟨_, trace⟩ := seedWrapper_linkedInitEntry native.expand.hash
    exact trace.running
  obtain ⟨front, sitePC, siteLive⟩ := wrapperStart_replays wb sha path.expand.wrapper.entryFrame
    shaPC path.expand.wrapperText shaAlive
  have arrived := (wrapperCall_replays .init wb (wrapperInitSite sha) sitePC
    (front.keepCode path.expand.wrapperText) siteLive).2
  have pool : Crypto.SHA512.ARM64.pool init = initHashAddress windows base := by
    unfold Crypto.SHA512.ARM64.pool
    have initPC : init.pc = wb + 112#64 := by
      unfold init wrapperInitEntry
      exact arrived.entry
    rw [initPC]
    exact initPoolAddress windows base
  obtain ⟨events, trace⟩ : LinkedPath s init :=
    native.linkedExpandEntry.trans (native.expand.linkedSHAEntry.trans (seedWrapper_linkedInitEntry native.expand.hash))
  intro i
  unfold Crypto.SHA512.ARM64.readIV
  rw [show Crypto.SHA512.ARM64.pool (wrapperInitEntry sha) = _ from pool, ← loaded i]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let p := initHashAddress windows base + BitVec.ofNat 64 (8 * i.val + j.val)
  have within := ivLiteralContains geometry (8 * i.val + j.val) (by have := i.isLt; have := j.isLt; omega)
  exact trace.frame_outside_exclusive scope p (geometry.separates p (.inr (.inl ⟨.initialHash, within⟩)))

end Crypto.Ed25519.PublicKey.ARM64

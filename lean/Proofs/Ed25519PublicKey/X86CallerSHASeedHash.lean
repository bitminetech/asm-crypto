import Proofs.Ed25519PublicKey.X86SHAHashAtCompression
import Proofs.Ed25519PublicKey.X86SHAWrapperSaved

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512.X86_64 (outputWord readIV pool)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView_read64 savedReg)
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Reference.SHA512Block (initial compress seedBlock)

structure CallerSHAInitialWords (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  immutable : ∀ j < 64, ¬ auth.writable (imageBase windows base .sha512 + 0x990#64 + BitVec.ofNat 64 j)
  words : ∀ i : Fin 8, s.mem.readSize .q (imageBase windows base .sha512 + 0x990#64 + BitVec.ofNat 64 (8 * i.val)) =
    initial.words.get i

private theorem initializedWord_fromTrace {windows base auth s sha} (iv : CallerSHAInitialWords windows base auth s)
    (path : LinkedPath windows base auth s (wrapperInitEntry sha))
    (pc : (wrapperInitEntry sha).rip = imageBase windows base .sha512 + 80#64) (i : Fin 8) :
    outputWord (wrapperInitEntry sha) i.val = initial.words.get i := by
  let addr := imageBase windows base .sha512 + 0x990#64
  have literal : pool (wrapperInitEntry sha) = addr := by
    rw [pool, pc, BitVec.add_assoc]
    rfl
  unfold outputWord readIV
  rw [if_pos i.isLt, literal, ← iv.words i, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rcases path with ⟨_, replay⟩
  have held := replay.keepsReadOnly (addr + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
  simp only [Crypto.X86_64.byteView, Arm64.Memory.ofFn, Option.some.injEq, Prod.mk.injEq, true_and]
  apply held
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact iv.immutable _ (by have := i.isLt; have := j.isLt; omega)

structure CallerSHAFinalFacts (s sha final : Cpu) : Prop where
  iv : ∀ i : Fin 8, final.mem.readSize .q (final.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) = initial.words.get i
  output : final.regs.get .rsi = s.regs.get .rsp - 248#64
  frame : ∀ i : Fin 184, final.mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
    (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val)
  outer : ∀ i : Fin 48, final.mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 (384 + i.val)) =
    (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 (384 + i.val))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem publicKeySHA_finalEnteredFacts {windows base auth s seed}
    (caller : CallerSHAFinalMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (iv : CallerSHAInitialWords windows base auth s) :
    let sha := expandSHAEntry windows (publicExpandEntry s)
    let final := wrapperFinalEntry sha
    CallerSHAFinalFacts s sha final := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let update := wrapperUpdateEntry sha
  let image := imageBase windows base .sha512
  let top := caller.copy.update.init
  have admit := publicKeySHAInit_memory top seedData
  have ref := publicKeySHA_initReferenceRead top seedData geometry
  have start := publicKeySHAUpdate_saveMemory caller.copy.update seedData geometry
  have read := publicKeySHA_updateDescriptorMemory caller.copy.update seedData geometry caller.copy.descriptor caller.copy.count
  have updateTarget : canonical (image + 176#64) = true := by
    simpa only [BitVec.add_zero] using (caller.copy.update.updateCode.code 0 (by decide +kernel)).1
  have linkTarget : canonical (image + 42#64) = true := (top.wrapperCode.code 42 (by decide +kernel)).1
  have entry : WrapperUpdateEntryView image sha := seedWrapperUpdate_entryView admit ref updateTarget
  have data := (publicKeySHA_updateData top seedData ref caller.copy.update.updateCode).1
  have front := seedUpdateCopyFront_fromMemory start read data
  have ctx : update.regs.get .rdi = update.regs.get .rsp + 8#64 := by
    rw [entry.ctx, entry.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have link := wrapperUpdateCopied_link entry data front (wrapperUpdateCall_link admit ref updateTarget)
  have returned := seedUpdate_returnedView data front ctx linkTarget link
  have dispatch := publicKeySHA_finalDispatch caller seedData geometry
  have path := (linkedExpandHash top.expand).trans (seedWrapperInit_enteredPath admit)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (finalEntry_initializedWord admit ref entry data front returned dispatch.place i).trans
      (initializedWord_fromTrace iv path (seedWrapperInit_entryView admit).pc i)
  · refine dispatch.place.output.trans ?_
    have kept : (wrapperUpdated sha).regs.get .rbp = update.regs.get .rbp :=
      returned.saved ⟨1, by decide⟩
    exact kept.trans ((seedWrapperUpdate_output admit ref updateTarget).trans
      (seedData.data.output.trans (publicKeyExpandEntry_fromMemory top.expand.top).scalar))

  · exact wrapperFinalEntry_keepsFrame admit ref entry data front returned dispatch.place
  · intro i
    exact wrapperFinalEntry_keepsCallerCells admit ref entry data front returned dispatch.place
      ⟨384 + i.val, by have := i.isLt; omega⟩

open Crypto.Reference.SHA512Block (State)

structure CallerSHASeedCompression (windows : Bool) (base : Val) (auth : Authority) (s final : Cpu)
    (seed : Vector UInt8 32) where
  block : CallerSHAOneBlock windows base auth s final
  context : final.regs.get .rdi = s.regs.get .rsp - 648#64
  digest : ∀ i : Fin 8, (finalCompressed final).mem.readSize .q
    (final.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) = (compress (seedBlock seed) initial).words.get i

private theorem callerSHA_digestAtContext {windows base auth s final seed}
    (block : CallerSHAOneBlock windows base auth s final)
    (dispatch : SHAFinalCompressorDispatch (imageBase windows base .shaFinal) auth final)
    (message : initialBlock (blockPrepared (finalBlockEntry final)) = seedBlock seed)
    (iv : inputHash (blockPrepared (finalBlockEntry final)) = initial) (i : Fin 8) :
    (finalCompressed final).mem.readSize .q (final.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) =
      (compress (seedBlock seed) initial).words.get i := by
  have h := preparedSHA_compressedSeed block message iv i
  rw [digestWordAddress, hashAddress, (blockPrepared_effect _ dispatch.blocks dispatch.live).hash, dispatch.context] at h
  exact h

set_option maxRecDepth 8192 in
noncomputable def publicKeySHA_seedCompression {windows base auth s seed}
    (caller : CallerSHACompressorMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (pad : ∀ j, 32 ≤ j → j < 128 → canonical ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j))
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (stackWrite : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (iv : CallerSHAInitialWords windows base auth s) (constants : CallerSHAConstants windows base auth s)
    (rounds : CallerSHARounds windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s)))) :
    CallerSHASeedCompression windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let final := wrapperFinalEntry sha
  have shape := publicKeySHA_finalDispatch caller.final seedData geometry
  have context : final.regs.get .rdi = s.regs.get .rsp - 648#64 := by
    rw [show final.regs.get .rdi = _ from shape.place.ctx,
      show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.final.copy.update.init.expand.top).stack,
      BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have ctx : final.regs.get .rdi = final.regs.get .rsp + 8#64 := by
    rw [context, shape.stack, BitVec.sub_eq_add_neg (s.regs.get .rsp) 648#64,
      BitVec.sub_eq_add_neg (s.regs.get .rsp) 656#64, BitVec.add_assoc]
    rfl
  have stack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64 := by
    rw [rounds.schedule.unpack.compressor.stack, shape.stack, BitVec.sub_sub]
    rfl
  have ready : CallerSHAZeroPad (imageBase windows base .shaFinal) auth final seed := by
    rw [← (wrapperOffsets windows base).2.2.1]
    exact publicKeySHA_zeroPadMemory caller.final seedData geometry pad
  have retSite : canonical (imageBase windows base .shaFinal + 156#64) = true := by
    rw [← (wrapperOffsets windows base).2.2.1]
    exact (caller.final.finalCode.code 156 (by decide +kernel)).1
  have hash := publicKeySHA_preparedHash caller seedData geometry rounds.schedule.unpack
  let block := publicKeySHA_compressorPlacement rounds constants hash retSite stackRead stackWrite
  have dispatch := rounds.schedule.unpack.compressor.dispatch
  have msg := preparedSHA_seedBlock_fromDispatch ready dispatch ctx stack
  have initialWords := (publicKeySHA_finalEnteredFacts caller.final seedData geometry iv).iv
  have initialHash := preparedSHA_initialHash ready dispatch ctx stack initialWords
  exact ⟨block, context, callerSHA_digestAtContext block dispatch msg initialHash⟩

end Crypto.Ed25519.PublicKey.X86_64

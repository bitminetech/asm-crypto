import Proofs.Ed25519PublicKey.X86CallerExpand
import Proofs.Ed25519PublicKey.X86CallerRootPoint

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Block.X86_64

structure RootExpansionResources (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  routine : CallerSHACompressorMemory windows base auth s
  initial : CallerSHAInitialWords windows base auth s
  constants : CallerSHAConstants windows base auth s
  readConstants : FieldReadBytes auth (imageBase windows base .shaBlocks + 1136#64) 640
  readStack : FieldReadBytes auth (rootPointStackFloor s) 1416
  writeStack : FieldWriteBytes auth (rootPointStackFloor s) 1416

theorem rootSHA_padding {windows base auth s} (resources : RootExpansionResources windows base auth s) :
    ∀ j, 32 ≤ j → j < 128 → canonical ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 576#64) + BitVec.ofNat 64 j) := by
  intro j lower upper
  have region : s.regs.get .rsp - 576#64 = rootPointStackFloor s + BitVec.ofNat 64 840 := by
    simp only [rootPointStackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [region, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact resources.writeStack (840 + j) (by omega)

noncomputable def rootSHA_compression {windows base auth s seed}
    (resources : RootExpansionResources windows base auth s)
    (data : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    CallerSHASeedCompression windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed := by
  have schedule := publicKeySHA_scheduleMemory resources.routine data geometry resources.writeStack resources.readStack
  let rounds := publicKeySHA_roundMemory schedule resources.readConstants resources.readStack resources.writeStack
  exact publicKeySHA_seedCompression resources.routine data geometry (rootSHA_padding resources)
    resources.readStack resources.writeStack resources.initial resources.constants rounds

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem rootSHA_returned {windows base auth s seed}
    (resources : RootExpansionResources windows base auth s)
    (data : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (compressed : CallerSHASeedCompression windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed) :
    CallerSHAWrapperResult windows base auth s (expandSHAEntry windows (publicExpandEntry s)) seed := by
  have pad := rootSHA_padding resources
  have before := callerSHAEmitPrefix resources.routine data geometry pad resources.initial compressed
  have emitted := publicKeySHA_emitFromCompression resources.routine data geometry pad resources.readStack resources.writeStack
    resources.initial compressed
  have final := publicKeySHA_finalReturned resources.routine.final data geometry compressed before emitted
  exact publicKeySHA_wrapperReturned resources.routine.final data geometry resources.initial compressed before final resources.readStack

set_option maxRecDepth 8192 in
theorem rootExpand_fromMemory {windows base auth s seed}
    (resources : RootExpansionResources windows base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (seedBytes : ∀ j : Fin 32, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    CallerExpandResult windows base auth s seed := by
  let entry := resources.routine.final.copy.update.init.expand
  have data := publicKeyHash_seedFromCaller entry geometry rights seedBytes
  have completed := rootSHA_returned resources data geometry (rootSHA_compression resources data geometry)
  exact publicKeyExpand_fromSHA entry geometry completed resources.writeStack resources.readStack

private theorem callerSHAFinal_placement {windows base auth s final seed}
    (input : CallerSHASeedCompression windows base auth s final seed)
    (front : SHAFinalCompressorDispatch (imageBase windows base .shaFinal) auth final)
    (emit : SHAEmitMemory (imageBase windows base .shaFinal) auth (finalCompressed final))
    (ret : Nonempty (FinalAccess (imageBase windows base .shaFinal) auth (finalDigestStored final) finalRestoreCode)) :
    Nonempty (SeedFinalPlacement (imageBase windows base .shaFinal) auth final) := by
  have place : OneBlockPlacement (imageBase windows base .shaFinal + 272#64) auth (finalBlockEntry final) :=
    (wrapperOffsets windows base).2.2.2.symm ▸ input.block.placement
  obtain ⟨finish⟩ := ret
  exact ⟨⟨front.prelude, front.call, place, input.block.link.data, input.block.link.word,
    seedSHAEmit_fromMemory emit, finish⟩⟩

set_option maxRecDepth 32768 in
private theorem rootSHA_wrapperPlacement {windows base auth s seed}
    (resources : RootExpansionResources windows base auth s)
    (data : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (finish : Nonempty (SeedFinalPlacement (imageBase windows base .shaFinal) auth
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s)))))
    (returned : CallerSHAWrapperResult windows base auth s (expandSHAEntry windows (publicExpandEntry s)) seed) :
    Nonempty (SeedWrapperPlacement (imageBase windows base .sha512) auth
      (expandSHAEntry windows (publicExpandEntry s))) := by
  let caller := resources.routine.final
  have init := publicKeySHAInit_memory caller.copy.update.init data
  have ip := seedWrapperInit_placement init
  have ref := publicKeySHA_initReferenceRead caller.copy.update.init data geometry
  have target : canonical (imageBase windows base .sha512 + 176#64) = true := by
    simpa using (caller.copy.update.updateCode.code 0 (by decide +kernel)).1
  have u := seedWrapper_updateDispatch init ref target
  have update := publicKeySHA_updatePlacement caller.copy data geometry caller.savedRead
  have last := (publicKeySHA_finalDispatch caller data geometry).place
  obtain ⟨_, entryReplay⟩ := seedWrapperInit_enteredPath init
  have text  := entryReplay.keepsText init.initBytes init.initCode
  obtain ⟨ret⟩ := returned.ret
  obtain ⟨final⟩ := finish
  have final' := (wrapperOffsets windows base).2.2.1.symm ▸ final
  exact ⟨⟨ip.setup, ip.call, ip.initLive, text, ip.initGrants, init.initCode.separate,
    u.prepare, u.call, update, last.prepare, last.call, final', ret⟩⟩

set_option maxRecDepth 32768 in
theorem rootSHA_placement {windows base auth s seed}
    (resources : RootExpansionResources windows base auth s)
    (data : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    Nonempty (SeedWrapperPlacement (imageBase windows base .sha512) auth
      (expandSHAEntry windows (publicExpandEntry s))) := by
  let compressed := rootSHA_compression resources data geometry
  have pad := rootSHA_padding resources
  have before := callerSHAEmitPrefix resources.routine data geometry pad resources.initial compressed
  obtain ⟨emitted, emitMemory⟩ := publicKeySHA_emitFromCompressionWithMemory resources.routine data geometry pad
    resources.readStack resources.writeStack resources.initial compressed
  obtain ⟨final, access⟩ := publicKeySHA_finalReturnedWithAccess resources.routine.final data geometry compressed before emitted
  have placement := callerSHAFinal_placement compressed before.dispatch emitMemory access
  have wrapper := publicKeySHA_wrapperReturned resources.routine.final data geometry resources.initial compressed before final
    resources.readStack
  exact rootSHA_wrapperPlacement resources data geometry placement wrapper

end Crypto.Ed25519.PublicKey.X86_64

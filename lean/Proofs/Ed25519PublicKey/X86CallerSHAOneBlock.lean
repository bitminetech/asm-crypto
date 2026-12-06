import Proofs.Ed25519PublicKey.X86SHACompressorLink

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure CallerSHAOneBlock (windows : Bool) (base : Val) (auth : Authority) (root final : Cpu) where
  placement : OneBlockPlacement (imageBase windows base .shaBlocks) auth (finalBlockEntry final)
  link : SHACompressorLink (finalBlockEntry final)
  out : LinkedPath windows base auth root (blockReturned (finalBlockEntry final))
  returnPC : (blockReturned (finalBlockEntry final)).rip = imageBase windows base .shaFinal + 156#64

set_option maxRecDepth 8192 in
theorem publicKeySHA_preparedHash {windows base auth s seed}
    (caller : CallerSHACompressorMemory windows base auth s) (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (unpacked : CallerSHAUnpack windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s)))) :
    (blockPrepared (finalBlockEntry (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))))).regs.get .rdi =
      s.regs.get .rsp - 648#64 := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let final := wrapperFinalEntry sha
  let block := finalBlockEntry final
  have finalizer := publicKeySHA_finalDispatch caller.final seedData geometry
  have shaStack : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.final.copy.update.init.expand.top).stack, BitVec.sub_sub]
    rfl
  change (blockPrepared block).regs.get .rdi = _
  rw [unpacked.openFrame.ready.hash, unpacked.compressor.dispatch.context,
    show final.regs.get .rdi = _ from finalizer.place.ctx, shaStack, BitVec.sub_sub]
  rfl

private structure CompressorTailAccess (base : Val) (auth : Authority) (block : Cpu) : Prop where
  close : FragmentPlacement base auth (blockCompressed block) blockLoopEndCode
  ret : FragmentPlacement base auth (blockReturning block) blockRestoreCode

set_option maxRecDepth 8192 in
private theorem compressorTailFromCore {base auth block} (code : Crypto.Poly1305.X86_64.CodeAuthority blockImage base auth)
    (text : loaded blockImage base (blockCompressed block))
    (pc : (blockPrepared block).rip = base + 36#64)
    (linked : SHACompressorLink block)
    (countRead : ∀ j < 8, canonical (frameCount (blockCompressed block) + BitVec.ofNat 64 j) = true ∧
      auth.readable (frameCount (blockCompressed block) + BitVec.ofNat 64 j))
    (countWrite : ∀ j < 8, canonical (frameCount (blockCompressed block) + BitVec.ofNat 64 j) = true ∧
      auth.writable (frameCount (blockCompressed block) + BitVec.ofNat 64 j))
    (frameRead : ∀ j < 56, canonical ((blockReturning block).regs.get .rsp + 648#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable ((blockReturning block).regs.get .rsp + 648#64 + BitVec.ofNat 64 j)) :
    CompressorTailAccess base auth block := by
  have inv := linked.data
  have progress : X86CompressorProgress (blockPrepared block) (blockCompressed block) := compressorDigest_progress _ inv.compress
  have donePC : (blockCompressed block).rip = base + 1094#64 := by
    rw [progress.pc, pc, BitVec.add_assoc]
    rfl
  have stop := returningView block inv
  have close : SHACompressorCloseMemory base auth (blockCompressed block) :=
    ⟨donePC, text, code, progress.live, compressedCountOf block inv.count inv.live inv.compress inv.countAway, countRead, countWrite⟩
  obtain ⟨steps, tailText⟩ := seedSHACompressorClose_fromMemory close
  have retPC : (blockReturning block).rip = base + 1112#64 := by
    rw [stop.pc, donePC, BitVec.add_assoc]
    rfl
  exact ⟨steps, seedSHACompressorReturn_fromMemory ⟨retPC, tailText, code, stop.live, inv.returnCanonical, frameRead⟩⟩

private theorem compressorTrace {windows base auth root block}
    (before : LinkedPath windows base auth root block)
    (placement : OneBlockPlacement (imageBase windows base .shaBlocks) auth block) :
    LinkedPath windows base auth root (blockReturned block) := by
  obtain ⟨_, events, steps⟩ := oneBlock_replays _ auth block placement
  exact before.trans ⟨events, LinkedReplay.fromScalar (routine := .shaBlocks) (fun _ => rfl) steps⟩

private structure PreparedCompressorRun (base : Val) (auth : Authority) (block : Cpu) where
  placement : OneBlockPlacement base auth block
  link : SHACompressorLink block

set_option maxRecDepth 8192 in
private noncomputable opaque preparedCompressorRun {base auth block} (info : SHACompressorOpen base auth block)
    (code : Crypto.Poly1305.X86_64.CodeAuthority blockImage base auth)
    (text : loaded blockImage base (blockCompressed block))
    (core : CompressionPlacement base auth (blockPrepared block)) (pc : (blockPrepared block).rip = base + 36#64)
    (inv : SHACompressorLink block)
    (countRead : ∀ j < 8, canonical (frameCount (blockCompressed block) + BitVec.ofNat 64 j) = true ∧
      auth.readable (frameCount (blockCompressed block) + BitVec.ofNat 64 j))
    (countWrite : ∀ j < 8, canonical (frameCount (blockCompressed block) + BitVec.ofNat 64 j) = true ∧
      auth.writable (frameCount (blockCompressed block) + BitVec.ofNat 64 j))
    (frameRead : ∀ j < 56, canonical ((blockReturning block).regs.get .rsp + 648#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable ((blockReturning block).regs.get .rsp + 648#64 + BitVec.ofNat 64 j)) :
    PreparedCompressorRun base auth block := by
  have access := compressorTailFromCore code text pc inv countRead countWrite frameRead
  exact ⟨⟨info.save, info.guard, info.setup, core, access.close, access.ret⟩, inv⟩

private theorem compressorProgress (block : Cpu) (input : CompressionInput (blockPrepared block)) :
    X86CompressorProgress (blockPrepared block) (blockCompressed block) :=
  compressorDigest_progress (blockPrepared block) input

attribute [local irreducible] blockCompressed blockReturning blockReturned

private structure CompressorTailGrants (auth : Authority) (block : Cpu) : Prop where
  countRead : ∀ j < 8, canonical (frameCount (blockCompressed block) + BitVec.ofNat 64 j) = true ∧
    auth.readable (frameCount (blockCompressed block) + BitVec.ofNat 64 j)
  countWrite : ∀ j < 8, canonical (frameCount (blockCompressed block) + BitVec.ofNat 64 j) = true ∧
    auth.writable (frameCount (blockCompressed block) + BitVec.ofNat 64 j)
  frameRead : ∀ j < 56, canonical ((blockReturning block).regs.get .rsp + 648#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable ((blockReturning block).regs.get .rsp + 648#64 + BitVec.ofNat 64 j)

private theorem stackRangeRead {auth : Authority} {frame offset : Val} {off n : Nat}
    (offsetEq : offset = frame + BitVec.ofNat 64 off) (inside : off + n ≤ 1416)
    (read : ∀ j < 1416, canonical (frame + BitVec.ofNat 64 j) = true ∧ auth.readable (frame + BitVec.ofNat 64 j))
    (j : Nat) (fit : j < n) : canonical (offset + BitVec.ofNat 64 j) = true ∧ auth.readable (offset + BitVec.ofNat 64 j) := by
  rw [offsetEq, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact read _ (by omega)

private theorem stackRangeWrite {auth : Authority} {frame offset : Val} {off n : Nat}
    (offsetEq : offset = frame + BitVec.ofNat 64 off) (inside : off + n ≤ 1416)
    (write : ∀ j < 1416, canonical (frame + BitVec.ofNat 64 j) = true ∧ auth.writable (frame + BitVec.ofNat 64 j))
    (j : Nat) (fit : j < n) : canonical (offset + BitVec.ofNat 64 j) = true ∧ auth.writable (offset + BitVec.ofNat 64 j) := by
  rw [offsetEq, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact write _ (by omega)

private theorem compressorTailGrants {auth block frame}
    (resultStack : (blockCompressed block).regs.get .rsp = frame)
    (returnStack : (blockReturning block).regs.get .rsp = frame)
    (stackRead : ∀ j < 1416, canonical (frame + BitVec.ofNat 64 j) = true ∧ auth.readable (frame + BitVec.ofNat 64 j))
    (stackWrite : ∀ j < 1416, canonical (frame + BitVec.ofNat 64 j) = true ∧ auth.writable (frame + BitVec.ofNat 64 j)) :
    CompressorTailGrants auth block :=
  ⟨stackRangeRead (off := 640) (congrArg (· + 640#64) resultStack) (by decide) stackRead,
   stackRangeWrite (off := 640) (congrArg (· + 640#64) resultStack) (by decide) stackWrite,
   stackRangeRead (off := 648) (congrArg (· + 648#64) returnStack) (by decide) stackRead⟩

private theorem compressorTailStack (block : Cpu) (input : CompressionInput (blockPrepared block))
    (linked : SHACompressorLink block) :
    (blockCompressed block).regs.get .rsp = (blockPrepared block).regs.get .rsp ∧
    (blockReturning block).regs.get .rsp = (blockPrepared block).regs.get .rsp := by
  have done := (compressorProgress block input).stack
  exact ⟨done, (returningView block linked.data).stack.trans done⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
noncomputable def publicKeySHA_compressorPlacement {windows base auth s final}
    (placed : CallerSHARounds windows base auth s final)
    (constants : CallerSHAConstants windows base auth s)
    (hash : (blockPrepared (finalBlockEntry final)).regs.get .rdi = s.regs.get .rsp - 648#64)
    (returnSite : canonical (imageBase windows base .shaFinal + 156#64) = true)
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (stackWrite : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    CallerSHAOneBlock windows base auth s final := by
  let block := finalBlockEntry final
  let prepared := blockPrepared block
  let computed := blockCompressed block
  let exit := blockReturning block
  let frame := s.regs.get .rsp - 1416#64
  let start := imageBase windows base .shaBlocks
  have unpacked := placed.schedule.unpack
  have initialCode := unpacked.compressor
  have info := unpacked.openFrame
  have entry := initialCode.dispatch
  have ctx : prepared.regs.get .rdi = frame + 768#64 := by
    rw [show prepared.regs.get .rdi = _ from hash]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have input := publicKeySHA_compressionData unpacked constants ctx
  have hashGap : prepared.regs.get .rdi = block.regs.get .rsp + 72#64 := by
    rw [show prepared.regs.get .rdi = _ from hash, show block.regs.get .rsp = _ from initialCode.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have canonicalWord : canonical (block.mem.readSize .q (block.regs.get .rsp)) = true := by
    rw [show block.mem.readSize .q (block.regs.get .rsp) = _ from entry.link]
    exact returnSite
  have linked := shaCompressorLink_fromMemory block entry.blocks entry.live input hashGap canonicalWord
  have tail := compressorTailStack block input linked
  let grants := compressorTailGrants (tail.1.trans unpacked.stack) (tail.2.trans unpacked.stack) stackRead stackWrite
  let result : PreparedCompressorRun start auth block :=
    preparedCompressorRun info unpacked.input.code placed.text placed.core unpacked.input.origin linked grants.countRead grants.countWrite grants.frameRead
  have pc := (blockReturned_rip block linked.data linked.word).trans entry.link
  exact ⟨result.placement, result.link, compressorTrace initialCode.path result.placement, pc⟩

end Crypto.Ed25519.PublicKey.X86_64

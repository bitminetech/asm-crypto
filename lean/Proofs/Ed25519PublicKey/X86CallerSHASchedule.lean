import Proofs.Ed25519PublicKey.X86SHAScheduleAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure CallerSHASchedule (windows : Bool) (base : Val) (auth : Authority) (s final : Cpu) : Prop where
  unpack : CallerSHAUnpack windows base auth s final
  access : SchedulePlacement (imageBase windows base .shaBlocks) auth 64 (unpackRun (blockPrepared (finalBlockEntry final)) 16)
  text : loaded blockImage (imageBase windows base .shaBlocks) (expandedSchedule (blockPrepared (finalBlockEntry final)))
  pc : (expandedSchedule (blockPrepared (finalBlockEntry final))).rip = imageBase windows base .shaBlocks + 139#64
  live : (expandedSchedule (blockPrepared (finalBlockEntry final))).ms = none
  stack : (expandedSchedule (blockPrepared (finalBlockEntry final))).regs.get .rsp = s.regs.get .rsp - 1416#64
  hash : (expandedSchedule (blockPrepared (finalBlockEntry final))).regs.get .rdi = s.regs.get .rsp - 648#64

private structure SHAScheduleResult (base : Val) (auth : Authority) (source : Cpu) : Prop where
  access : SchedulePlacement base auth 64 (unpackRun source 16)
  text : loaded blockImage base (expandedSchedule source)
  pc : (expandedSchedule source).rip = base + 139#64
  live : (expandedSchedule source).ms = none
  stack : (expandedSchedule source).regs.get .rsp = source.regs.get .rsp
  hash : (expandedSchedule source).regs.get .rdi = source.regs.get .rdi

set_option maxRecDepth 8192 in
private theorem callerSHASchedule_core {base auth source}
    (unpack : SHAUnpackMemory base auth source)
    (read : ∀ j < 640, canonical (source.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      auth.readable (source.regs.get .rsp + BitVec.ofNat 64 j))
    (write : ∀ j < 640, canonical (source.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      auth.writable (source.regs.get .rsp + BitVec.ofNat 64 j)) : SHAScheduleResult base auth source := by
  let prepared := unpackRun source 16
  let expanded := expandedSchedule source
  have loader := unpackRun_effect source unpack.ready 16 (by decide)
  have pc : prepared.rip = base + 56#64 := by
    rw [show prepared.rip = _ from loader.pc, if_pos rfl, unpack.origin, BitVec.add_assoc]
    rfl
  have schedule : SHAScheduleMemory base auth prepared :=
    ⟨pc, unpack_keepsText unpack 16 (by decide), unpack.code, loader.ready,
      by intro j fit; rw [show prepared.regs.get .rsp = _ from loader.stack]; exact read j fit,
      by intro j fit; rw [show prepared.regs.get .rsp = _ from loader.stack]; exact write j fit⟩
  obtain ⟨lane, text⟩ := seedSHASchedule_fromMemory schedule 64 16 (by decide) (by decide) loader.index
  have can : canonical prepared.rip = true := by rw [pc]; exact (schedule.code.code 56 (by decide +kernel)).1
  have effect := extendScheduleRun_effect 64 prepared 16 (by decide) loader.ready can loader.index
  refine ⟨lane, text, ?_, effect.live, effect.stack.trans loader.stack, effect.hash.trans loader.hash⟩
  rw [show expanded.rip = _ from effect.pc, pc, if_pos (by decide : 64 ≠ 0 ∧ 16 + 64 = 80), BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem publicKeySHA_scheduleMemory {windows base auth s seed}
    (caller : CallerSHACompressorMemory windows base auth s) (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (stackWrite : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    CallerSHASchedule windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let final := wrapperFinalEntry sha
  let block := finalBlockEntry final
  let source := blockPrepared block
  let expanded := expandedSchedule source
  have unpack := publicKeySHA_unpackMemory caller seedData geometry stackWrite stackRead
  have span := callerSHASchedule_core unpack.input
    (by intro j fit; rw [show source.regs.get .rsp = _ from unpack.stack]; exact stackRead j (by omega))
    (by intro j fit; rw [show source.regs.get .rsp = _ from unpack.stack]; exact stackWrite j (by omega))
  have finalizer := publicKeySHA_finalDispatch caller.final seedData geometry
  have shaStack : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.final.copy.update.init.expand.top).stack, BitVec.sub_sub]
    rfl
  have hash : expanded.regs.get .rdi = s.regs.get .rsp - 648#64 := by
    rw [show expanded.regs.get .rdi = _ from span.hash,
      show source.regs.get .rdi = _ from unpack.openFrame.ready.hash,
      show block.regs.get .rdi = _ from unpack.compressor.dispatch.context,
      show final.regs.get .rdi = _ from finalizer.place.ctx, shaStack, BitVec.sub_sub]
    rfl
  exact ⟨unpack, span.access, span.text, span.pc, span.live, span.stack.trans unpack.stack, hash⟩

end Crypto.Ed25519.PublicKey.X86_64

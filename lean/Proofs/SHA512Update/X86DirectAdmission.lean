import Proofs.SHA512Update.X86BufferAdmission

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess fullBuffers fullArgs fullCall fullCount fullDecode
  fullBuffers_effect countArgs_effect dynamic_count_prepared storeCount pointCount call_operands
  pathKeepsByte callReadOnly)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)

structure DirectPreparation (base : Val) (rights : Authority) (s : Cpu) : Prop where
  buffers : RepairedUpdateAccess base rights s fullBuffers
  args : RepairedUpdateAccess base rights (directPrepared s) fullArgs
  called : SeedCallPlacement update base rights (fullCall (directPrepared s)) 173 430#64
  target : (directTarget s).rip = base + 608#64
  ret : (directTarget s).mem.readSize .q ((directTarget s).regs.get .rsp) = base + 178#64
  live : (directTarget s).ms = none
  stack : (directTarget s).regs.get .rsp = s.regs.get .rsp - 8#64
  context : (directTarget s).regs.get .rdi = s.regs.get .rbx
  source : (directTarget s).regs.get .rsi = s.regs.get .rbp
  countPointer : (directTarget s).regs.get .rdx = s.regs.get .rsp
  count : (directTarget s).mem.readSize .q ((directTarget s).regs.get .rdx) = s.regs.get .rdx

set_option maxRecDepth 8192 in
theorem CallerMemory.direct_prepare {base rights entry message extent}
    (caller : CallerMemory base rights entry message extent) (s : Cpu)
    (pc : s.rip = base + 150#64) (live : s.ms = none)
    (text : loaded update base s) (stack : s.regs.get .rsp = entry.regs.get .rsp - 56#64) :
    DirectPreparation base rights s := by
  let mid := directPrepared s
  let call := fullCall mid
  let core := directTarget s
  have buf := fullBuffers_effect s live
  have next := countArgs_effect mid buf.2.1
  have count := dynamic_count_prepared mid buf.2.1
  have midPC : mid.rip = base + 166#64 := by rw [show mid.rip = _ from buf.1, pc, BitVec.add_assoc]; rfl
  have midSP : mid.regs.get .rsp = entry.regs.get .rsp - 56#64 := buf.2.2.1.trans stack
  have callSP : call.regs.get .rsp = entry.regs.get .rsp - 56#64 := count.2.2.1.trans midSP
  have op : observedDataGrants rights fullBuffers s := by
    repeat' apply And.intro
    all_goals first | exact ⟨[], rfl, by simp⟩ | trivial
  have args : RepairedUpdateAccess base rights s fullBuffers :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 150 fullBuffers = true by decide +kernel)
      pc text caller.image_authority op buf.2.1
  have ct : loaded update base mid := fragment_keepsOtherText args caller.image_authority text
  have observed : observedDataGrants rights fullArgs mid := by
    refine ⟨⟨[⟨true, mid.regs.get .rsp, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
    · simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        storeCount, Ea.addr, Ea.offset]
    intro a member p byte
    simp only [List.mem_singleton] at member
    subst a
    obtain ⟨j, bound, rfl⟩ := byte
    have align : entry.regs.get .rsp - 56#64 = entry.regs.get .rsp - 768#64 + 712#64 := by bv_omega
    rw [midSP, align]
    exact caller.frame_slot (offset := 712) (by decide) j bound
  have placed : RepairedUpdateAccess base rights mid fullArgs :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 166 fullArgs = true by decide +kernel)
      midPC ct caller.image_authority observed count.2.2.2
  have callPC : call.rip = base + 173#64 := by rw [show call.rip = _ from next.1, midPC, BitVec.add_assoc]; rfl
  have called : SeedCallPlacement update base rights call 173 430#64 := by
    refine ⟨callPC, fragment_keepsOtherText placed caller.image_authority ct, count.2.2.2, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨j, bound, rfl⟩
      have small : j < 5 := bound
      rw [callPC, BitVec.add_assoc, ← show BitVec.ofNat 64 173 = 173#64 from rfl, ← BitVec.ofNat_add]
      apply caller.image_authority.code
      have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
      rw [width]
      omega
    · intro a member p byte
      simp only [seedCallAccess, List.mem_singleton] at member
      subst a
      obtain ⟨j, bound, rfl⟩ := byte
      have align : entry.regs.get .rsp - 56#64 - 8#64 = entry.regs.get .rsp - 768#64 + 704#64 := by bv_omega
      rw [callSP, align]
      exact caller.frame_slot (offset := 704) (by decide) j bound
    · rw [callPC, BitVec.add_assoc, BitVec.add_assoc]
      exact caller.canonicalCode 608 (by decide)
  have decoded := seedCall_replays update base rights call 173 430#64 (by decide) fullDecode.2.2.2 called
  have operands := call_operands call 430#64 called.live called.canonical
  have words := fullCount mid buf.2.1 called.canonical
  refine ⟨args, placed, called, ?_, ?_, decoded.live,
    decoded.stack.trans (congrArg (· - 8#64) (count.2.2.1.trans buf.2.2.1)),
    operands.1.trans (next.2.1.trans buf.2.2.2.1),
    operands.2.1.trans (next.2.2.1.trans buf.2.2.2.2.1),
    words.1.trans buf.2.2.1, words.2.trans buf.2.2.2.2.2.1⟩
  · rw [show core.rip = _ from decoded.pc, callPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [show core.mem.readSize .q (core.regs.get .rsp) = _ from decoded.returnWord, callPC, BitVec.add_assoc]
    rfl


open Crypto.SHA512Blocks.X86_64 (addresses frame returned)

structure DirectAdmission (base : Val) (rights : Authority) (entry s : Cpu) : Prop where
  place : DirectPlacement (base - 176#64) rights s
  entered : DirectPreparation base rights s
  outside : ∀ p, ¬ (contextRegion entry).Contains p → ¬ (frameRegion entry).Contains p →
    (returned (s.regs.get .rdx).toNat (directTarget s)).mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem CallerMemory.direct_admission {base rights entry message extent}
    (caller : CallerMemory base rights entry message extent) (s : Cpu) (offset : Nat)
    (pc : s.rip = base + 150#64) (live : s.ms = none)
    (text : loaded update base s) (stack : s.regs.get .rsp = entry.regs.get .rsp - 56#64)
    (ctx : s.regs.get .rbx = entry.regs.get .rdi)
    (source : s.regs.get .rbp = entry.regs.get .rsi + BitVec.ofNat 64 (message.offset + offset))
    (aligned : (s.regs.get .rbp).toNat % 8 = 0)
    (fits : offset + 128 * (s.regs.get .rdx).toNat ≤ message.bytes.size)
    (image : ∀ p, (codeRegion base).Contains p → s.mem.read p = entry.mem.read p) :
    DirectAdmission base rights entry s := by
  let core := directTarget s
  let n := s.regs.get .rdx
  let c := contextRegion entry
  let w := frameRegion entry
  let d := descriptorRegion entry extent
  have prep := caller.direct_prepare s pc live text stack
  have coreSP : core.regs.get .rsp = entry.regs.get .rsp - 64#64 := by
    rw [prep.stack, stack, BitVec.sub_sub]
    rfl
  have coreCtx : core.regs.get .rdi = entry.regs.get .rdi := prep.context.trans ctx
  have dataAt : (addresses core).dataRegion n = regionSlice d (message.offset + offset) (128 * n.toNat) :=
    congrArg (fun p : Val => Region.mk p (128 * n.toNat)) (prep.source.trans source)
  have stateAt : (addresses core).hashRegion = regionSlice c 0 64 := by
    change (⟨core.regs.get .rdi, 64⟩ : Region) = ⟨entry.regs.get .rdi + 0#64, 64⟩
    rw [coreCtx, BitVec.add_zero]
  have frameAt : frame core = regionSlice w 8 696 := by
    unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
    rw [coreSP]
    change (⟨entry.regs.get .rsp - 64#64 - 48#64 - 648#64, 696⟩ : Region) =
      ⟨entry.regs.get .rsp - 768#64 + 8#64, 696⟩
    congr 1
    bv_omega
  have ff : 8 + 696 ≤ w.bytes := by change 704 ≤ 768; decide
  have df : message.offset + offset + 128 * n.toNat ≤ d.bytes := by
    change message.offset + offset + 128 * n.toNat ≤ extent
    have layout := caller.layout.2.2.2
    have start := caller.layout.2.2.1
    change offset + 128 * n.toNat ≤ message.bytes.size at fits
    have msg := caller.messageFits
    omega
  have hf : 0 + 64 ≤ c.bytes := by change 64 ≤ 200; decide
  have dw p (h : ((addresses core).dataRegion n).Contains p) :=
    regionSlice_inside _ _ _ caller.descriptorValid df p (dataAt ▸ h)
  have kept (p : Val) (unwritable : ¬ rights.writable p) : core.mem.read p = s.mem.read p :=
    (callReadOnly prep.called p unwritable).trans
      (pathKeepsByte ((MachineSeedPath.fragment prep.buffers).trans (MachineSeedPath.fragment prep.args)) p unwritable)
  have handoff : CoreHandoff base entry core n := by
    refine ⟨prep.target, coreSP, coreCtx, prep.countPointer.trans stack, prep.count,
      prep.live, ?_, by rw [prep.source]; exact aligned, dataAt.symm ▸ regionSlice_valid _ _ _ caller.descriptorValid df, ?_⟩
    · rw [prep.ret]
      exact caller.canonicalCode 178 (by decide)
    · intro p h
      exact (kept p (fun write => caller.image_authority.separate p (caller.codeExec p h) write)).trans (image p h)
  obtain ⟨sub, flow⟩ := caller.core_handoff handoff (fun p h => .inl (.inl (dw p h)))
    (fun p h => caller.descriptorRead p (dw p h))
    (fun p ⟨data, hash⟩ => caller.contextDescriptor p ⟨regionSlice_inside _ _ _ caller.contextValid hf p (stateAt ▸ hash), dw p data⟩)
    (fun p ⟨data, f⟩ => caller.frameDescriptor p ⟨regionSlice_inside _ _ _ caller.frameValid ff p (frameAt ▸ f), dw p data⟩)
  refine ⟨⟨?_, live, ?_, ?_, ?_, sub, flow⟩, prep, ?_⟩
  · simpa only [BitVec.sub_add_cancel] using pc
  · simpa only [BitVec.sub_add_cancel] using prep.buffers
  · simpa only [BitVec.sub_add_cancel] using prep.args
  · simpa only [BitVec.sub_add_cancel] using prep.called
  · intro p noContext noFrame
    have outside := sub.result.outside p
      (caller_outside_delta _ sub.entry.geometry.frameValid p
        (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid ff p (frameAt ▸ h))))
      (caller_outside_delta _ sub.entry.geometry.hashValid p
        (fun h => noContext (regionSlice_inside _ _ _ caller.contextValid hf p (stateAt ▸ h))))
    exact outside.trans (kept p (fun h => (caller.scopeRights.write p h).elim noContext noFrame))

end Crypto.SHA512Update.X86_64

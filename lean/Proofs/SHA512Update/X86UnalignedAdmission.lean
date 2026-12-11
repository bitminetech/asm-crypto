import Proofs.SHA512Update.X86AlignedRefillResult

namespace Crypto.SHA512Update.X86_64
attribute [local irreducible] slowReturned unalignedPrefix

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants fragmentDataGrants_fromObservations)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)

theorem CallerMemory.slow_gate_admission {base rights entry message extent}
    (caller : CallerMemory base rights entry message extent) {s : Cpu}
    (pc : s.rip = base + 231#64) (live : s.ms = none) (text : loaded update base s) :
    canonical (s.rip - 53#64) = true ∧ RepairedUpdateAccess base rights s slowGate := by
  have can : canonical (s.rip - 53#64) = true := by
    rw [pc, show base + 231#64 - 53#64 = base + 178#64 by bv_omega]
    exact caller.canonicalCode 178 (by decide)
  have alive : (run slowGate s).ms = none := by rw [slow_gate_effect _ live can]; exact live
  exact ⟨can, fragmentPlacement_fromText (show checkedFragment seedDecode update 231 slowGate = true by decide +kernel)
    pc text caller.image_authority ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ alive⟩

structure SlowRegionSite (base : Val) (entry s : Cpu) (message : Crypto.Reference.ByteList) (offset : Nat) : Prop where
  pc : s.rip = base + 231#64
  live : s.ms = none
  text : loaded update base s
  stack : s.regs.get .rsp = entry.regs.get .rsp - 56#64
  context : s.regs.get .rbx = entry.regs.get .rdi
  source : s.regs.get .rbp = entry.regs.get .rsi + BitVec.ofNat 64 (message.offset + offset)
  image : ∀ p, (codeRegion base).Contains p → s.mem.read p = entry.mem.read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem CallerMemory.slow_round_admission {base rights entry s message extent offset}
    (caller : CallerMemory base rights entry message extent) (site : SlowRegionSite base entry s message offset)
    (enough : 128 ≤ (s.regs.get .r12).toNat) (fits : offset + 128 ≤ message.bytes.size) :
    SlowRound (base - 176#64) rights s := by
  let z := slowStart s
  let dst := bufferRegion entry
  have valid := buffer_region_valid caller
  obtain ⟨tail, gate⟩ := caller.slow_gate_admission site.pc site.live site.text
  have gateRun := slow_gate_effect s site.live tail
  rw [if_neg (Nat.not_lt.mpr enough)] at gateRun
  have gatePC : (run slowGate s).rip = base + 240#64 := by rw [gateRun, site.pc, BitVec.add_assoc]; rfl
  have live : (run slowGate s).ms = none := by rw [gateRun]; exact site.live
  have setup := slow_setup_effect (run slowGate s) live
  have copyPC : z.rip = base + 246#64 := by
    rw [show z.rip = _ from setup.2.2.1, gatePC, BitVec.add_assoc]
    rfl
  have inSrc (j : Nat) (within : j < 128) :
      (descriptorRegion entry extent).Contains (s.regs.get .rbp + BitVec.ofNat 64 j) := by
    rw [site.source, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    exact caller.descriptor_byte _ (by omega)
  have apart : ∀ j < 128, 128 ≤ (s.regs.get .rbp + BitVec.ofNat 64 j - (s.regs.get .rbx + 72#64)).toNat := by
    intro j hj
    rw [site.context]
    exact caller_outside_delta dst valid _ (fun h => caller.contextDescriptor _ ⟨caller.buffer_region_inside h, inSrc j hj⟩)
  have input : SlowCopyInputs s :=
    ⟨site.live, enough, tail, by rw [copyPC]; exact caller.canonicalCode 246 (by decide), apart⟩
  have setupAccess : RepairedUpdateAccess base rights (run slowGate s) slowSetup :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 240 slowSetup = true by decide +kernel)
      gatePC (fragment_keepsOtherText gate caller.image_authority site.text) caller.image_authority
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ setup.2.1
  have zText : loaded update base z :=
    fragment_keepsOtherText setupAccess caller.image_authority (fragment_keepsOtherText gate caller.image_authority site.text)
  have zMem : z.mem = s.mem := by
    change (run slowSetup (run slowGate s)).mem = _
    rw [setup.1, gateRun]
  have ready := slow_ready_from input
  have source : z.regs.get .rbp = s.regs.get .rbp := ready.2.2.2 _ (by decide) (by decide)
  have dest : z.regs.get .rdi = dst.base := by rw [ready.2.2.1, site.context]; rfl
  have pfx (j : Nat) (within : j ≤ 128) :=
    unaligned_prefix_effect z ready.1.index ready.1.live ready.1.back ready.1.disjoint j within
  have keeps (j : Nat) (within : j ≤ 128) (p : Val) (outside : ¬ dst.Contains p) :
      (unalignedPrefix z j).mem.read p = s.mem.read p :=
    ((pfx j within).outside p (by rw [dest]; exact within.trans (caller_outside_delta dst valid p outside))).trans
      (congrArg (fun m : Mem => m.read p) zMem)
  have textAt (j : Nat) (within : j ≤ 128) : loaded update base (unalignedPrefix z j) := by
    intro i fit
    have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
    let p := base + BitVec.ofNat 64 i
    have inside := caller_region_contains_offset _ caller.codeValid i (by change i < 2384; omega)
    have bytes := keeps j within p (fun h => caller.contextCode p ⟨caller.buffer_region_inside h, inside⟩)
    exact (congrArg UInt8.ofBitVec bytes).trans (site.text i fit)
  have copy (j : Nat) (within : j < 128) : RepairedUpdateAccess base rights (unalignedPrefix z j) unalignedByte := by
    let u := unalignedPrefix z j
    have view := pfx j (Nat.le_of_lt within)
    have pc : u.rip = base + 246#64 := by
      rw [show u.rip = _ from view.cursor, if_neg (by omega : j ≠ 128), BitVec.add_zero, copyPC]
    have srcAddr : u.regs.get .rbp + u.regs.get .rcx = s.regs.get .rbp + BitVec.ofNat 64 j := by
      rw [show u.regs.get .rbp = _ from view.preserve .rbp (by decide) (by decide), source, view.index]
    have dstAddr : u.regs.get .rdi + u.regs.get .rcx = dst.base + BitVec.ofNat 64 j := by
      rw [show u.regs.get .rdi = _ from view.preserve .rdi (by decide) (by decide), dest, view.index]
    have grants : observedDataGrants rights unalignedByte u := by
      apply fragmentDataGrants_fromObservations
      · intro i member state
        simp only [unalignedByte, List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl
      · intro e found a member p byte
        have used : a ∈ (blockObservation unalignedByte u).flatMap (fun x => x.2.2) :=
          List.mem_flatMap.mpr ⟨e, found, member⟩
        rw [unaligned_byte_events u view.live] at used
        change a ∈ [⟨false, u.regs.get .rbp + u.regs.get .rcx, 1⟩,
          ⟨true, u.regs.get .rdi + u.regs.get .rcx, 1⟩] at used
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at used
        rcases used with rfl | rfl
        · obtain ⟨i, lt, eq⟩ := byte
          change i < 1 at lt
          rw [show i = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, srcAddr] at eq
          subst p
          exact ⟨caller.canonicalRegion _ (.inl (.inl (inSrc j within))), caller.descriptorRead _ (inSrc j within)⟩
        · obtain ⟨i, lt, eq⟩ := byte
          change i < 1 at lt
          rw [show i = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, dstAddr] at eq
          subst p
          have point := caller.buffer_region_inside (caller_region_contains_offset dst valid j within)
          exact ⟨caller.canonicalRegion _ (.inr (.inl point)), caller.contextWrite _ point⟩
    have alive := (unaligned_byte_effect u view.live (by rw [pc]; exact caller.canonicalCode 246 (by decide))).live
    exact fragmentPlacement_fromText (show checkedFragment seedDecode update 246 unalignedByte = true by decide +kernel)
      pc (textAt j (by omega)) caller.image_authority grants alive
  have last := pfx 128 (by decide)
  have lastPC : (slowCopied s).rip = base + 266#64 := by
    rw [show (slowCopied s).rip = _ from last.cursor, if_pos rfl, copyPC, BitVec.add_assoc]
    rfl
  have summary := slow_copy_effect_from input
  have advance : RepairedUpdateAccess base rights (slowCopied s) slowAdvance :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 266 slowAdvance = true by decide +kernel)
      lastPC (textAt 128 (by decide)) caller.image_authority ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ summary.live
  have preparedText : loaded update base (slowPrepared s) :=
    fragment_keepsOtherText advance caller.image_authority (textAt 128 (by decide))
  have preparedPC : (slowPrepared s).rip = base + 280#64 := by rw [summary.pc, site.pc, BitVec.add_assoc]; rfl
  have advMem : (slowPrepared s).mem = (slowCopied s).mem :=
    (slow_advance_effect (slowCopied s) last.live).1
  have preparedImage (p : Val) (inside : (codeRegion base).Contains p) : (slowPrepared s).mem.read p = entry.mem.read p := by
    rw [advMem]
    exact (keeps 128 (by decide) p (fun h => caller.contextCode p ⟨caller.buffer_region_inside h, inside⟩)).trans (site.image p inside)
  have buffer := caller.buffer_admission .unaligned (slowPrepared s) preparedPC summary.live preparedText
    (summary.stack.trans site.stack) (summary.context.trans site.context) preparedImage
  have res := buffer.placement.core.result
  have retPC : (slowReturned s).rip = base + 303#64 := by simpa only [slowReturned] using res.cursor.trans buffer.entered.ret
  have backCan : canonical ((slowReturned s).rip - 72#64) = true := by
    rw [retPC, show base + 303#64 - 72#64 = base + 231#64 by bv_omega]
    exact caller.canonicalCode 231 (by decide)
  have retText : loaded update base (slowReturned s) := by
    intro i fit
    have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
    let p := base + BitVec.ofNat 64 i
    have inside := caller_region_contains_offset _ caller.codeValid i (by change i < 2384; omega)
    have stable : (slowReturned s).mem.read p = (slowPrepared s).mem.read p := by
      simpa only [slowReturned] using buffer.outside p (fun h => caller.contextCode p ⟨h, inside⟩)
        (fun h => caller.frameCode p ⟨h, inside⟩)
    exact (congrArg UInt8.ofBitVec (stable.trans (preparedImage p inside))).trans (caller.updateCode i fit)
  have back : RepairedUpdateAccess base rights (slowReturned s) [slowBack] :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 303 [slowBack] = true by decide +kernel)
      retPC retText caller.image_authority ⟨⟨[], rfl, by simp⟩, trivial⟩
      (by
        have live : (slowReturned s).ms = none := by simpa only [slowReturned] using res.live
        change (step slowBack (slowReturned s)).ms = none
        rw [slow_back_effect (slowReturned s) live backCan]
        exact live)
  exact ⟨by simpa only [BitVec.sub_add_cancel] using site.pc, site.live, enough, tail, input.canonicalCopy, backCan,
    apart, by simpa only [BitVec.sub_add_cancel] using gate, by simpa only [BitVec.sub_add_cancel] using setupAccess,
    fun j h => by simpa only [BitVec.sub_add_cancel] using copy j h,
    by simpa only [BitVec.sub_add_cancel] using advance, buffer.placement,
    by simpa only [BitVec.sub_add_cancel] using back⟩

end Crypto.SHA512Update.X86_64

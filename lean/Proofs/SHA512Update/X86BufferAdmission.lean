import Proofs.SHA512Update.X86PartialRefill
import Proofs.SHA512Blocks.X86OrdinaryBlockImage

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess shortArgs shortCall storeCount pointCount
  singleton_count_prepared pathKeepsByte callReadOnly)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText
  observedDataGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)

structure BufferPreparation (site : BufferSite) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  args : RepairedUpdateAccess base rights s bufferArgs
  count : RepairedUpdateAccess base rights (buffers s) shortArgs
  call : SeedCallPlacement update base rights (callStart s) (site.offset + 18) site.delta
  entry : BufferEntry site base s (site.enter s)

theorem CallerMemory.frame_slot {base rights entry message extent}
    (caller : CallerMemory base rights entry message extent) {offset : Nat} (fits : offset + 8 ≤ 768)
    (j : Nat) (hj : j < 8) :
    let p := (entry.regs.get .rsp - 768#64) + BitVec.ofNat 64 offset + BitVec.ofNat 64 j
    canonical p = true ∧ rights.writable p := by
  let p := (entry.regs.get .rsp - 768#64) + BitVec.ofNat 64 offset + BitVec.ofNat 64 j
  have within : (frameRegion entry).Contains p := by
    change (frameRegion entry).Contains ((entry.regs.get .rsp - 768#64) + _ + _)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.frameValid _ (by change offset + j < 768; omega)
  exact ⟨caller.canonicalRegion p (.inr (.inr within)), caller.frameWrite p within⟩

set_option maxRecDepth 8192 in
theorem CallerMemory.buffer_prepare {base rights entry message extent}
    (caller : CallerMemory base rights entry message extent) (site : BufferSite) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (text : loaded update base s) (stack : s.regs.get .rsp = entry.regs.get .rsp - 56#64) :
    BufferPreparation site base rights s := by
  have buf := buffers_effect s live
  have count := singleton_count_prepared (buffers s) buf.2.1
  have r := singleton_registers (buffers s) buf.2.1
  have sp : (buffers s).regs.get .rsp = entry.regs.get .rsp - 56#64 := buf.2.2.2.1.trans stack
  have callSP : (callStart s).regs.get .rsp = entry.regs.get .rsp - 56#64 := count.2.2.1.trans sp
  have op : observedDataGrants rights bufferArgs s := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have args : RepairedUpdateAccess base rights s bufferArgs :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update site.offset bufferArgs = true by cases site <;> decide +kernel)
      pc text caller.image_authority op buf.2.1
  have countPC : (buffers s).rip = base + BitVec.ofNat 64 (site.offset + 7) := by
    rw [buf.1, pc, BitVec.add_assoc, BitVec.ofNat_add]
  have ct : loaded update base (buffers s) := fragment_keepsOtherText args caller.image_authority text
  have observed : observedDataGrants rights shortArgs (buffers s) := by
    refine ⟨⟨[⟨true, (buffers s).regs.get .rsp, 8⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
    · simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        storeCount, Ea.addr, Ea.offset]
    intro a member p byte
    simp only [List.mem_singleton] at member
    subst a
    obtain ⟨j, bound, rfl⟩ := byte
    have align : entry.regs.get .rsp - 56#64 = entry.regs.get .rsp - 768#64 + 712#64 := by bv_omega
    rw [sp, align]
    exact caller.frame_slot (offset := 712) (by decide) j bound
  have placed : RepairedUpdateAccess base rights (buffers s) shortArgs :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update (site.offset + 7) shortArgs = true by cases site <;> decide +kernel)
      countPC ct caller.image_authority observed count.2.2.2
  have callPC : (callStart s).rip = base + BitVec.ofNat 64 (site.offset + 18) := by
    unfold callStart
    rw [r.1, countPC, BitVec.add_assoc, ← show BitVec.ofNat 64 11 = 11#64 from rfl, ← BitVec.ofNat_add]
  have called : SeedCallPlacement update base rights (callStart s) (site.offset + 18) site.delta := by
    refine ⟨callPC, fragment_keepsOtherText placed caller.image_authority ct, count.2.2.2, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨j, bound, rfl⟩
      have small : j < 5 := bound
      rw [callPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller.image_authority.code
      have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
      rw [width]
      cases site <;> simp only [BufferSite.offset] <;> omega
    · intro a member p byte
      simp only [seedCallAccess, List.mem_singleton] at member
      subst a
      obtain ⟨j, bound, rfl⟩ := byte
      have align : entry.regs.get .rsp - 56#64 - 8#64 = entry.regs.get .rsp - 768#64 + 704#64 := by bv_omega
      rw [callSP, align]
      exact caller.frame_slot (offset := 704) (by decide) j bound
    · rw [callPC, BitVec.add_assoc, BitVec.add_assoc]
      have target : BitVec.ofNat 64 (site.offset + 18) + (5#64 + site.delta) = 608#64 := by cases site <;> decide
      rw [target]
      exact caller.canonicalCode 608 (by decide)
  exact ⟨args, placed, called, (site.enter_replays pc live args placed called).2.2⟩


open Crypto.SHA512Blocks (Addresses EntryMemory read64_bytes)
open Crypto.SHA512Blocks.X86_64 (addresses frame code constants link owned authority snapshot Subcall returned)
open Crypto.SHA512Blocks.X86_64.Caller (AuthorityFlows)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE)

structure CoreHandoff (base : Val) (entry core : Cpu) (n : Val) : Prop where
  pc : core.rip = base + 608#64
  stack : core.regs.get .rsp = entry.regs.get .rsp - 64#64
  context : core.regs.get .rdi = entry.regs.get .rdi
  countPointer : core.regs.get .rdx = entry.regs.get .rsp - 56#64
  countWord : core.mem.readSize .q (core.regs.get .rdx) = n
  live : core.ms = none
  returnCanonical : canonical (core.mem.readSize .q (core.regs.get .rsp)) = true
  aligned : (core.regs.get .rsi).toNat % 8 = 0
  dataValid : ((addresses core).dataRegion n).Valid
  image : ∀ p, (codeRegion base).Contains p → core.mem.read p = entry.mem.read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem CallerMemory.core_handoff {base rights entry core message extent n}
    (caller : CallerMemory base rights entry message extent) (handoff : CoreHandoff base entry core n)
    (dataScope : ∀ p, ((addresses core).dataRegion n).Contains p → (updateScope base entry extent).protected p)
    (dataRead : ∀ p, ((addresses core).dataRegion n).Contains p → rights.readable p)
    (dataDisjointContext : ((addresses core).dataRegion n).Disjoint ((addresses core).hashRegion))
    (dataDisjointFrame : ((addresses core).dataRegion n).Disjoint (frame core)) :
    Subcall core n ∧ AuthorityFlows (authority core (snapshot core n)) rights := by
  let ctx := contextRegion entry
  let work := frameRegion entry
  let img := codeRegion base
  let a := addresses core
  have hashAt : a.hashRegion = regionSlice ctx 0 64 := by
    change (⟨core.regs.get .rdi, 64⟩ : Region) = ⟨entry.regs.get .rdi + 0#64, 64⟩
    rw [handoff.context, BitVec.add_zero]
  have countAt : a.countRegion = regionSlice work 712 8 := by
    change (⟨core.regs.get .rdx, 8⟩ : Region) = ⟨entry.regs.get .rsp - 768#64 + 712#64, 8⟩
    rw [handoff.countPointer]
    congr 1
    bv_omega
  have frameAt : frame core = regionSlice work 8 696 := by
    unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
    rw [handoff.stack]
    change (⟨entry.regs.get .rsp - 64#64 - 48#64 - 648#64, 696⟩ : Region) =
      ⟨entry.regs.get .rsp - 768#64 + 8#64, 696⟩
    congr 1
    bv_omega
  have linkAt : link core = regionSlice work 704 8 := by
    change (⟨core.regs.get .rsp, 8⟩ : Region) = ⟨entry.regs.get .rsp - 768#64 + 704#64, 8⟩
    rw [handoff.stack]
    congr 1
    bv_omega
  have textAt : code core = regionSlice img 608 1135 :=
    congrArg (fun p : Val => Region.mk p 1135) handoff.pc
  have tableAt : constants core = regionSlice img 1744 640 := by
    unfold constants regionSlice
    rw [handoff.pc, BitVec.add_assoc]
    rfl
  have hf : 0 + 64 ≤ ctx.bytes := by change 64 ≤ 200; decide
  have cf : 712 + 8 ≤ work.bytes := by change 720 ≤ 768; decide
  have ff : 8 + 696 ≤ work.bytes := by change 704 ≤ 768; decide
  have lf : 704 + 8 ≤ work.bytes := by change 712 ≤ 768; decide
  have tf : 608 + 1135 ≤ img.bytes := by change 1743 ≤ 2384; decide
  have kf : 1744 + 640 ≤ img.bytes := by change 2384 ≤ 2384; decide
  have hi p (h : a.hashRegion.Contains p) := regionSlice_inside _ _ _ caller.contextValid hf p (hashAt ▸ h)
  have ci p (h : a.countRegion.Contains p) := regionSlice_inside _ _ _ caller.frameValid cf p (countAt ▸ h)
  have fi p (h : (frame core).Contains p) := regionSlice_inside _ _ _ caller.frameValid ff p (frameAt ▸ h)
  have li p (h : (link core).Contains p) := regionSlice_inside _ _ _ caller.frameValid lf p (linkAt ▸ h)
  have ti p (h : (code core).Contains p) := regionSlice_inside _ _ _ caller.codeValid tf p (textAt ▸ h)
  have ki p (h : (constants core).Contains p) := regionSlice_inside _ _ _ caller.codeValid kf p (tableAt ▸ h)
  have alignment := caller.stackABI
  rw [BitVec.toNat_add] at alignment
  change ((entry.regs.get .rsp).toNat + 8) % 2^64 % 16 = 0 at alignment
  have geometry : EntryMemory a n (frame core) (code core) (constants core) (link core) := by
    refine ⟨⟨?_, handoff.aligned, ?_⟩, hashAt.symm ▸ regionSlice_valid _ _ _ caller.contextValid hf,
      countAt.symm ▸ regionSlice_valid _ _ _ caller.frameValid cf, handoff.dataValid,
      frameAt.symm ▸ regionSlice_valid _ _ _ caller.frameValid ff,
      textAt.symm ▸ regionSlice_valid _ _ _ caller.codeValid tf,
      tableAt.symm ▸ regionSlice_valid _ _ _ caller.codeValid kf,
      linkAt.symm ▸ regionSlice_valid _ _ _ caller.frameValid lf, ?_, ?_⟩
    · change (core.regs.get .rdi).toNat % 8 = 0
      rw [handoff.context]
      exact caller.contextAligned
    · change (core.regs.get .rdx).toNat % 8 = 0
      rw [handoff.countPointer, BitVec.toNat_sub]
      change (2^64 - 56 + (entry.regs.get .rsp).toNat) % 2^64 % 8 = 0
      omega
    · intro p ⟨h, f⟩
      exact caller.contextFrame p ⟨hi p h, fi p f⟩
    · intro p read written
      have offImage (found : img.Contains p) : False := written.elim
        (fun h => caller.contextCode p ⟨hi p h, found⟩) (fun h => caller.frameCode p ⟨fi p h, found⟩)
      rcases read with d | c | i | k | l
      · exact written.elim (fun h => dataDisjointContext p ⟨d, h⟩) (fun h => dataDisjointFrame p ⟨d, h⟩)
      · exact written.elim (fun h => caller.contextFrame p ⟨hi p h, ci p c⟩)
          (fun h => regionSlices_disjoint work 8 696 712 8 caller.frameValid (by decide) cf p ⟨frameAt ▸ h, countAt ▸ c⟩)
      · exact offImage (ti p i)
      · exact offImage (ki p k)
      · exact written.elim (fun h => caller.contextFrame p ⟨hi p h, li p l⟩)
          (fun h => regionSlices_disjoint work 8 696 704 8 caller.frameValid (by decide) lf p ⟨frameAt ▸ h, linkAt ▸ l⟩)
  have whole (p : Val) (inside : (owned core (snapshot core n)).protected p) :
      (updateScope base entry extent).protected p := by
    rcases inside with (d | c | i | k | l) | (h | f)
    · exact dataScope p d
    · exact .inr (.inr (ci p c))
    · exact .inl (.inr (.inr (ti p i)))
    · exact .inl (.inr (.inr (ki p k)))
    · exact .inr (.inr (li p l))
    · exact .inr (.inl (hi p h))
    · exact .inr (.inr (fi p f))
  have loadedCore : loaded blockImage core.rip core := by
    rw [handoff.pc]
    intro i fit
    have width : Crypto.Keccak256.byteLength blockImage = 1135 := by decide +kernel
    have inImage : img.Contains (base + 608#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 608 = 608#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ caller.codeValid _ (by change 608 + i < 2384; omega)
    exact (congrArg UInt8.ofBitVec (handoff.image _ inImage)).trans (caller.blockCode i fit)
  have table (i : Fin 80) : core.mem.readSize .q ((constants core).base + wordOffset i.val) = roundConstant i := by
    have tablePC : (constants core).base = base + 1744#64 := congrArg Region.base tableAt
    rw [tablePC, ← caller.table i]
    apply read_qword
    intro j
    simp only [wordOffset, BitVec.add_assoc]
    rw [← BitVec.ofNat_add, ← show BitVec.ofNat 64 1744 = 1744#64 from rfl, ← BitVec.ofNat_add]
    exact handoff.image _ (caller_region_contains_offset _ caller.codeValid _
      (by change 1744 + (8 * i.val + j.val) < 2384; have := i.isLt; have := j.isLt; omega))
  have alignedStack : (core.regs.get .rsp + 8#64).toNat % 16 = 0 := by
    rw [handoff.stack, BitVec.toNat_add, BitVec.toNat_sub]
    change (((2^64 - 64 + (entry.regs.get .rsp).toNat) % 2^64 + 8) % 2^64) % 16 = 0
    omega
  have stackAvailable : 696 ≤ (core.regs.get .rsp).toNat := by
    rw [handoff.stack, BitVec.toNat_sub]
    have available := caller.stackSpace
    have bounded := (entry.regs.get .rsp).isLt
    change 696 ≤ (2^64 - 64 + (entry.regs.get .rsp).toNat) % 2^64
    omega
  refine ⟨⟨⟨geometry, fun p h => caller.canonicalRegion p (.inl (.inr (.inr (ti p h)))),
    alignedStack, stackAvailable, handoff.live, handoff.returnCanonical, ⟨?_, ?_, ?_⟩, table⟩,
    loadedCore, fun p h => caller.canonicalRegion p (whole p h)⟩, ⟨?_, ?_, fun p h => caller.codeExec p (ti p h)⟩⟩
  · intro i
    change core.mem.read (a.hash + BitVec.ofNat 64 i.val) = (readBytes (byteView core.mem) a.hash 64)[i.val].toBitVec
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
  · intro i
    change core.mem.read (a.data + BitVec.ofNat 64 i.val) = (readBytes (byteView core.mem) a.data (128 * n.toNat))[i.val].toBitVec
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
  · intro i
    have value : (byteView core.mem).read64 a.count = n := by rw [← byteView_read64]; exact handoff.countWord
    have data := read64_bytes (byteView core.mem) a.count
    rw [value] at data
    change core.mem.read (a.count + BitVec.ofNat 64 i.val) = (toLE 8 n.toNat)[i.val].toBitVec
    rw [data]
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
  · intro p access
    rcases access with (d | c | i | k | l) | (h | f)
    · exact dataRead p d
    · exact caller.frameRead p (ci p c)
    · exact caller.imageRead p (ti p i)
    · exact caller.imageRead p (ki p k)
    · exact caller.frameRead p (li p l)
    · exact caller.contextRead p (hi p h)
    · exact caller.frameRead p (fi p f)
  · intro p access
    exact access.elim (fun h => caller.contextWrite p (hi p h)) (fun f => caller.frameWrite p (fi p f))


structure BufferAdmission (site : BufferSite) (base : Val) (rights : Authority) (entry s : Cpu) : Prop where
  placement : BufferPlacement site (base - 176#64) rights s
  entered : BufferEntry site base s (site.enter s)
  coreStack : (site.enter s).regs.get .rsp = entry.regs.get .rsp - 64#64
  outside : ∀ p, ¬ (contextRegion entry).Contains p → ¬ (frameRegion entry).Contains p →
    (returned 1 (site.enter s)).mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem CallerMemory.buffer_admission {base rights entry message extent}
    (caller : CallerMemory base rights entry message extent) (site : BufferSite) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (text : loaded update base s) (stack : s.regs.get .rsp = entry.regs.get .rsp - 56#64)
    (ctx : s.regs.get .rbx = entry.regs.get .rdi)
    (image : ∀ p, (codeRegion base).Contains p → s.mem.read p = entry.mem.read p) :
    BufferAdmission site base rights entry s := by
  let core := site.enter s
  let c := contextRegion entry
  let w := frameRegion entry
  have prep := caller.buffer_prepare site s pc live text stack
  have coreSP : core.regs.get .rsp = entry.regs.get .rsp - 64#64 := by
    rw [prep.entry.stack, stack, BitVec.sub_sub]
    rfl
  have coreCtx : core.regs.get .rdi = entry.regs.get .rdi := prep.entry.context.trans ctx
  have dataAt : (addresses core).dataRegion 1#64 = regionSlice c 72 128 :=
    congrArg (fun p : Val => Region.mk p 128) (prep.entry.data.trans (congrArg (· + 72#64) ctx))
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
  have df : 72 + 128 ≤ c.bytes := by change 200 ≤ 200; decide
  have hf : 0 + 64 ≤ c.bytes := by change 64 ≤ 200; decide
  have dw p (h : ((addresses core).dataRegion 1#64).Contains p) :=
    regionSlice_inside _ _ _ caller.contextValid df p (dataAt ▸ h)
  have kept (p : Val) (unwritable : ¬ rights.writable p) : core.mem.read p = s.mem.read p :=
    (callReadOnly prep.call p unwritable).trans
      (pathKeepsByte ((MachineSeedPath.fragment prep.args).trans (MachineSeedPath.fragment prep.count)) p unwritable)
  have handoff : CoreHandoff base entry core 1#64 := by
    refine ⟨prep.entry.target, coreSP, coreCtx, prep.entry.countPointer.trans stack, prep.entry.count,
      prep.entry.live, ?_, ?_, dataAt.symm ▸ regionSlice_valid _ _ _ caller.contextValid df, ?_⟩
    · rw [prep.entry.ret]
      apply caller.canonicalCode
      cases site <;> decide
    · rw [prep.entry.data, ctx, BitVec.toNat_add]
      have := caller.contextAligned
      change ((entry.regs.get .rdi).toNat + 72) % 2^64 % 8 = 0
      omega
    · intro p h
      exact (kept p (fun write => caller.image_authority.separate p (caller.codeExec p h) write)).trans (image p h)
  obtain ⟨sub, flow⟩ := caller.core_handoff handoff (fun p h => .inr (.inl (dw p h)))
    (fun p h => caller.contextRead p (dw p h))
    (fun p ⟨d, h⟩ => regionSlices_disjoint c 0 64 72 128 caller.contextValid (by decide) df p ⟨stateAt ▸ h, dataAt ▸ d⟩)
    (fun p ⟨d, f⟩ => caller.contextFrame p ⟨dw p d, regionSlice_inside _ _ _ caller.frameValid ff p (frameAt ▸ f)⟩)
  refine ⟨⟨?_, live, ?_, ?_, ?_, sub, flow⟩, prep.entry, coreSP, ?_⟩
  · simpa only [BitVec.sub_add_cancel] using pc
  · simpa only [BitVec.sub_add_cancel] using prep.args
  · simpa only [BitVec.sub_add_cancel] using prep.count
  · simpa only [BitVec.sub_add_cancel] using prep.call
  · intro p noContext noFrame
    have outside := sub.result.outside p
      (caller_outside_delta _ sub.entry.geometry.frameValid p
        (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid ff p (frameAt ▸ h))))
      (caller_outside_delta _ sub.entry.geometry.hashValid p
        (fun h => noContext (regionSlice_inside _ _ _ caller.contextValid hf p (stateAt ▸ h))))
    exact outside.trans (kept p (fun h => (caller.scopeRights.write p h).elim noContext noFrame))


theorem CallerMemory.refill_stage_immutable {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (p : Val) (noContext : ¬ (contextRegion s).Contains p) (noFrame : ¬ (frameRegion s).Contains p) :
    (refillGateDone (afterSkip s) (refillCount s)).mem.read p = s.mem.read p := by
  have g := caller.refill_admission active
  obtain ⟨fx, _⟩ := refill_routed_effect g.copy
  obtain ⟨fit, valid, edge⟩ := caller.refill_context_geometry
  have dest : (afterSkip s).regs.get .rbx + 72#64 + (afterSkip s).regs.get .r13 = refillDestination s := by
    rw [g.entry.context, g.entry.fill, refillDestination]
  have away := caller_outside_delta _ valid p
    (fun hit => noContext (regionSlice_inside _ _ _ caller.contextValid fit p hit))
  have same := fx.outside p (by rw [dest, ← edge]; exact away)
  rw [g.entry.memory] at same
  exact same.trans (described_bytes caller.opening p (caller.save_away p noFrame) (caller.count_away p noContext))

set_option maxRecDepth 8192 in
theorem CallerMemory.full_refill_plan {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (full : 128 ≤ fillCount s + (updateLengthWord s).toNat) :
    FullRefill (base - 176#64) rights (afterSkip s) (refillCount s) := by
  let t := afterSkip s
  let n := refillCount s
  let stage := refillGateDone t n
  let resume := refillResume t n
  have g := caller.refill_admission active
  obtain ⟨fx, position⟩ := refill_routed_effect g.copy
  have fillSmall : fillCount s < 128 := by rw [fillCount_mod]; exact Nat.mod_lt _ (by decide)
  have exactLen : n = 128 - fillCount s := Nat.min_eq_right (by omega)
  have filled : (t.regs.get .r13 + BitVec.ofNat 64 n).toNat = 128 := by
    rw [g.entry.fill, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    change (fillCount s + n) % 2^64 = 128
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have pc : stage.rip = base + 109#64 := by
    have notShort : ¬ (t.regs.get .r13 + BitVec.ofNat 64 n).toNat < 128 := by omega
    rw [if_neg notShort] at position
    simpa only [BitVec.sub_add_cancel] using position
  have image (p : Val) (inside : (codeRegion base).Contains p) : stage.mem.read p = s.mem.read p :=
    caller.refill_stage_immutable active p (fun h => caller.contextCode p ⟨h, inside⟩)
      (fun h => caller.frameCode p ⟨h, inside⟩)
  have buffer := caller.buffer_admission .refill stage pc fx.live g.text (fx.stack.trans g.entry.stack)
    (fx.context.trans g.entry.context) image
  have result := buffer.placement.core.result
  have resumePC : resume.rip = base + 132#64 := result.cursor.trans buffer.entered.ret
  have resumeText : loaded update base resume := by
    intro i fit
    have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
    let p := base + BitVec.ofNat 64 i
    have inside : (codeRegion base).Contains p :=
      caller_region_contains_offset _ caller.codeValid i (by change i < 2384; omega)
    have same := buffer.outside p (fun h => caller.contextCode p ⟨h, inside⟩)
      (fun h => caller.frameCode p ⟨h, inside⟩)
    exact (congrArg UInt8.ofBitVec (same.trans (image p inside))).trans (caller.updateCode i fit)
  have grants : observedDataGrants rights alignmentGate resume :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have can : canonical (base + 231#64) = true := caller.canonicalCode 231 (by decide)
  have align := alignment_gate_effect resume result.live (by rw [resumePC, BitVec.add_assoc]; exact can)
  have route : RepairedUpdateAccess base rights resume alignmentGate :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 132 alignmentGate = true by decide +kernel)
      resumePC resumeText caller.image_authority grants align.2.2.2
  exact ⟨g.copy, by change 128 ≤ (t.regs.get .r13 + BitVec.ofNat 64 n).toNat; rw [filled], buffer.placement, by simpa only [BitVec.sub_add_cancel] using route,
    by simpa only [BitVec.sub_add_cancel] using can⟩

end Crypto.SHA512Update.X86_64

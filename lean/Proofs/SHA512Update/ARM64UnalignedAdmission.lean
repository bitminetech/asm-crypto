import Proofs.SHA512Update.ARM64AlignedRefillCore

namespace Crypto.SHA512Update.ARM64

open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta codeLoaded_of_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

structure SlowSite (base : Word) (entry s : Arm64.State) (message : ByteList) (offset : Nat) : Prop where
  path : LinkedPath entry s
  pc : s.pc = base + 240#64
  live : s.status = .Running
  stack : s.sp = entry.sp - 112#64
  context : s.readReg64 .x19 = entry.readReg64 .x0
  data : s.readReg64 .x20 = messageStart entry + BitVec.ofNat 64 offset
  remaining : (s.readReg64 .x21).toNat = message.bytes.size - offset

set_option maxRecDepth 4096 in
theorem refill_slow_site {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (unaligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 ≠ 0#64) :
    SlowSite base entry (refillSlowStart entry (refillCount entry)) message (refillCount entry) := by
  let k := refillCount entry
  let t := refillAlignedState entry k
  let s := refillSlowStart entry k
  have place := full_refill_place_from_regions caller.opening caller.descriptor caller.updateMemory caller.updateImage
    active complete
  have front := described_replays caller.opening caller.descriptor
  obtain ⟨replay, _, pc, live, image, stack, context, source, residual⟩ := full_refill_resume place
  obtain ⟨path, cursor⟩ := routeAligned pc live image
  rw [if_neg unaligned] at cursor
  have effect := alignment_effect t
  have unchanged (reg : Arm64.Reg) : s.readReg64 reg = t.readReg64 reg := by
    unfold Arm64.State.readReg64
    rw [show s.regs = t.regs from effect.2.1, show s.sp = t.sp from effect.2.2.1]
  have fits : k ≤ (messageCount entry).toNat := refillCount_fits entry
  have width : k < 2^64 := lt_of_le_of_lt fits (messageCount entry).isLt
  refine ⟨front.path.trans (replay.trans path), cursor, effect.2.2.2.2.trans live,
    effect.2.2.1.trans (stack.trans front.stack), (unchanged .x19).trans (context.trans front.context), ?_, ?_⟩
  · rw [unchanged, source, front.source]
  · rw [unchanged, residual, front.remaining, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
      exact fits), BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, caller.payload_count]

theorem SlowSite.payload_outside {base : Word} {entry s : Arm64.State} {message : ByteList}
    {extent offset : Nat} (caller : CallerMemory base entry message extent)
    (site : SlowSite base entry s message offset) (i : Nat) (fit : offset + i < message.bytes.size) :
    OutsideUnaligned s (s.readReg64 .x20 + BitVec.ofNat 64 i) := by
  let p := s.readReg64 .x20 + BitVec.ofNat 64 i
  let frame := regionSlice (initialFrame entry) 0 640
  let hash := regionSlice (initialContext entry) 0 64
  let buffer := regionSlice (initialContext entry) 72 128
  have insidePayload : (payloadRegion entry).Contains p := by
    change (payloadRegion entry).Contains (s.readReg64 .x20 + _)
    rw [site.data, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.updateMemory.payloadValid _
      (by change offset + i < (messageCount entry).toNat; rwa [caller.payload_count])
  have span : message.offset + message.bytes.size ≤ extent := by
    have := caller.layout.2.2.2
    have := caller.messageFits
    omega
  have inDescriptor := regionSlice_inside _ _ _ caller.descriptorValid span p (caller.payload_slice ▸ insidePayload)
  have awayFrame : ¬ (initialFrame entry).Contains p := fun h => caller.frameDescriptor p ⟨h, inDescriptor⟩
  have awayContext : ¬ (initialContext entry).Contains p := fun h => caller.contextDescriptor p ⟨h, inDescriptor⟩
  have ff : 0 + 640 ≤ (initialFrame entry).bytes := by change 640 ≤ 752; decide
  have hf : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
  have bf : 72 + 128 ≤ (initialContext entry).bytes := by change 200 ≤ 200; decide
  have fb : s.sp - 640#64 = frame.base := by
    change _ = entry.sp - 752#64 + 0#64
    rw [site.stack, BitVec.sub_sub, BitVec.add_zero]
    rfl
  have hb : s.readReg64 .x19 = hash.base := by
    change _ = entry.readReg64 .x0 + 0#64
    rw [site.context, BitVec.add_zero]
  have bb : s.readReg64 .x19 + 72#64 = buffer.base := by rw [site.context]; rfl
  constructor
  · rw [fb]
    exact caller_outside_delta frame (regionSlice_valid _ _ _ caller.frameValid ff) p
      (fun h => awayFrame (regionSlice_inside _ _ _ caller.frameValid ff p h))
  · rw [hb]
    exact caller_outside_delta hash (regionSlice_valid _ _ _ caller.contextValid hf) p
      (fun h => awayContext (regionSlice_inside _ _ _ caller.contextValid hf p h))
  · rw [bb]
    exact caller_outside_delta buffer (regionSlice_valid _ _ _ caller.contextValid bf) p
      (fun h => awayContext (regionSlice_inside _ _ _ caller.contextValid bf p h))

attribute [local irreducible] unalignedPrefix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem SlowSite.step_grants {base : Word} {entry s : Arm64.State} {message : ByteList} {extent offset : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (site : SlowSite base entry s message offset) (remaining : 128 ≤ (s.readReg64 .x21).toNat) :
    UnalignedStepGrants base s := by
  let check := runDecoded unalignedCheck s
  let u := copyStart s
  let copied := unalignedPrefix u 128
  let v := callStart s
  let dst := regionSlice (initialContext entry) 72 128
  let frame := regionSlice (initialFrame entry) 0 640
  obtain ⟨_, reached⟩ := site.path
  have gate := unalignedCheck_effect s
  have setup := unalignedSetup_effect check
  have unchanged (r : Arm64.Reg) : check.readReg64 r = s.readReg64 r := by
    unfold Arm64.State.readReg64
    rw [gate.2.2.1, gate.2.2.2.1]
  have source : u.readReg64 .x20 = s.readReg64 .x20 := setup.2.2.2.2.1.trans (unchanged .x20)
  have target : u.readReg64 .x11 = dst.base := by
    rw [show u.readReg64 .x11 = check.readReg64 .x19 + 72#64 from setup.2.2.1, unchanged, site.context]
    rfl
  have context : u.readReg64 .x19 = entry.readReg64 .x0 :=
    setup.2.2.2.1.trans ((unchanged .x19).trans site.context)
  have stack : u.sp = entry.sp - 112#64 := setup.2.2.2.2.2.2.1.trans (gate.2.2.2.1.trans site.stack)
  have memory : u.mem = s.mem := setup.2.2.2.2.2.2.2.1.trans gate.2.1
  have ff : 0 + 640 ≤ (initialFrame entry).bytes := by change 640 ≤ 752; decide
  have df : 72 + 128 ≤ (initialContext entry).bytes := by change 200 ≤ 200; decide
  have startGrant : UnalignedCopyGrants u := by
    refine ⟨setup.2.1, ?_, ?_, ?_⟩
    · intro i
      rw [memory, source]
      apply reached.keepsReadable
      have fit : offset + i.val < message.bytes.size := by rw [site.remaining] at remaining; have := i.isLt; omega
      have point : (payloadRegion entry).Contains (s.readReg64 .x20 + BitVec.ofNat 64 i.val) := by
        rw [site.data, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ caller.updateMemory.payloadValid _
          (by change offset + i.val < (messageCount entry).toNat; rwa [caller.payload_count])
      exact caller.updateMemory.inputRead _ point
    · intro i
      rw [memory, target]
      apply reached.keepsWritable
      apply caller.contextWrite
      exact regionSlice_inside _ _ _ caller.contextValid df _
        (caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid df) _ i.isLt)
    · intro i
      rw [source, target, ← show s.readReg64 .x19 + 72#64 = dst.base by rw [site.context]; rfl]
      exact (site.payload_outside caller i.val (by rw [site.remaining] at remaining; have := i.isLt; omega)).buffer
  have after := (unaligned_prefix_effect u startGrant 128 (by decide)).body
  have consume := unalignedConsume_effect copied
  have vContext : contextRegion v = initialContext entry := by
    have eq : v.readReg64 .x19 = entry.readReg64 .x0 := consume.2.2.1.trans (after.context.trans context)
    unfold contextRegion initialContext
    rw [eq]
  have vStack : frameRegion v = frame := by
    have eq : v.sp = entry.sp - 112#64 := consume.2.2.2.2.1.trans (after.stack.trans stack)
    unfold frameRegion
    change (⟨v.sp - 640#64, 640⟩ : Region) = ⟨entry.sp - 752#64 + 0#64, 640⟩
    rw [eq, BitVec.sub_sub, BitVec.add_zero]
    rfl
  have fIn (p : Word) (h : (frameRegion v).Contains p) : (initialFrame entry).Contains p :=
    regionSlice_inside _ _ _ caller.frameValid ff p (show frame.Contains p from vStack ▸ h)
  have vMemory : v.mem = copied.mem := consume.2.2.2.2.2.1
  have canRead (p : Word) (h : entry.mem.canRead p 1 = true) : v.mem.canRead p 1 = true := by
    rw [vMemory]
    exact after.read p 1 (memory ▸ reached.keepsReadable p 1 h)
  have canWrite (p : Word) (h : entry.mem.canWrite p 1 = true) : v.mem.canWrite p 1 = true := by
    rw [vMemory, show copied.mem.canWrite p 1 = u.mem.canWrite p 1 from after.write p 1, memory]
    exact reached.keepsWritable p 1 h
  have codeCell (p : Word) (inCode : (codeRegion base).Contains p) : v.mem.cells p = entry.mem.cells p := by
    have noCtx : ¬ (initialContext entry).Contains p := fun h => caller.contextImage p ⟨h, inCode⟩
    have noStack : ¬ (initialFrame entry).Contains p := fun h => caller.frameImage p ⟨h, inCode⟩
    have gap : 128 ≤ (p - u.readReg64 .x11).toNat := by
      rw [target]
      exact caller_outside_delta dst (regionSlice_valid _ _ _ caller.contextValid df) p
        (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid df p h))
    rw [vMemory]
    have framed := after.outside p gap
    change copied.mem.cells p = u.mem.cells p at framed
    rw [memory] at framed
    exact framed.trans (reached.frame_outside_exclusive permissions p (fun h => h.elim noCtx noStack))
  have codeWord (off : Nat) (fit : off + 8 ≤ 2192) :
      v.mem.read64 (base + BitVec.ofNat 64 off) = entry.mem.read64 (base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    apply codeCell
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.imageValid _ (by change off + j.val < 2192; have := j.isLt; omega)
  have blockText : (blockProgram (base + 544#64)).CodeLoaded v.mem := by
    apply codeLoaded_of_cells caller.blockCode
    intro i bound
    apply codeCell
    change (codeRegion base).Contains (base + 544#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 544 = 544#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.imageValid _
      (by change 544 + i < 2192; change i < 932 at bound; omega)
  refine ⟨site.pc, site.live, reached.keepsCode caller.updateCode, remaining, startGrant, ?_⟩
  refine ⟨vContext ▸ caller.contextValid, vStack ▸ regionSlice_valid _ _ _ caller.frameValid ff,
    caller.imageValid, vContext ▸ caller.contextImage, ?_, ?_, ?_, ?_, ?_, ?_, ?_, blockText, ?_, ?_⟩
  · exact fun p h => caller.frameImage p ⟨fIn p h.1, h.2⟩
  · exact fun p h => caller.contextFrame p ⟨vContext ▸ h.1, fIn p h.2⟩
  · exact fun p h => canRead p (caller.contextRead p (vContext ▸ h))
  · exact fun p h => canWrite p (caller.contextWrite p (vContext ▸ h))
  · exact fun p h => canRead p (caller.frameRead p (fIn p h))
  · exact fun p h => canWrite p (caller.frameWrite p (fIn p h))
  · exact fun p h => canRead p (caller.imageRead p h)
  · exact (codeWord 2184 (by decide)).trans caller.single
  · intro i
    have offset : base + 1480#64 + wordOffset i.val = base + BitVec.ofNat 64 (1480 + 8 * i.val) := by
      unfold wordOffset
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    have held := codeWord (1480 + 8 * i.val) (by have := i.isLt; omega)
    rw [← offset] at held
    exact held.trans (caller.table i)

private theorem finishes_running {s t : Arm64.State} {events}
    (path : LinkedReplay s events t) : t.status = .Running := by
  induction path with
  | nil _ atStart => exact atStart
  | step _ _ _ _ _ ih => exact ih

set_option maxRecDepth 4096 in
theorem SlowSite.next {base : Word} {entry s : Arm64.State} {message : ByteList} {offset : Nat}
    (site : SlowSite base entry s message offset) (step : UnalignedStepGrants base s) :
    SlowSite base entry (unalignedNext s) message (offset + 128) := by
  obtain ⟨events, ran, _, _⟩ := unaligned_step_matched step step ⟨rfl, rfl, rfl, rfl⟩
  have view := unaligned_step_result step
  refine ⟨site.path.trans ⟨events, ran⟩, view.pc, finishes_running ran, view.stack.trans site.stack,
    view.context.trans site.context, ?_, ?_⟩
  · rw [view.source, site.data, BitVec.add_assoc, ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add]
  · rw [view.remainingNat, site.remaining, Nat.sub_sub]

set_option maxRecDepth 4096 in
theorem SlowSite.rounds {base : Word} {entry s : Arm64.State} {message : ByteList} {extent offset : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (site : SlowSite base entry s message offset) (n : Nat)
    (fits : n ≤ (s.readReg64 .x21).toNat / 128) :
    SlowSite base entry (unalignedRounds s n) message (offset + 128 * n) := by
  induction n with
  | zero => simpa only [unalignedRounds, Nat.mul_zero, Nat.add_zero] using site
  | succ i ih =>
    let mid := unalignedRounds s i
    have before := ih (by omega)
    have enough : 128 ≤ (mid.readReg64 .x21).toNat := by
      rw [show (mid.readReg64 .x21).toNat = _ from before.remaining]
      have all := site.remaining
      omega
    have after := before.next (before.step_grants caller permissions enough)
    simpa only [unalignedRounds, Nat.mul_succ, Nat.add_assoc] using after

theorem SlowSite.rounds_grants {base : Word} {entry s : Arm64.State} {message : ByteList} {extent offset : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (site : SlowSite base entry s message offset) :
    ∀ i < (s.readReg64 .x21).toNat / 128, UnalignedStepGrants base (unalignedRounds s i) := by
  intro i within
  have reached := site.rounds caller permissions i (by omega)
  apply reached.step_grants caller permissions
  rw [reached.remaining]
  have all := site.remaining
  omega

theorem SlowSite.rounds_payload {base : Word} {entry s : Arm64.State} {message : ByteList} {extent offset : Nat}
    (caller : CallerMemory base entry message extent)
    (site : SlowSite base entry s message offset) :
    ∀ i < (s.readReg64 .x21).toNat / 128, ∀ j : Fin 128,
      OutsideUnaligned s (s.readReg64 .x20 + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j.val) := by
  intro i hi j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply site.payload_outside caller
  have all := site.remaining
  have := j.isLt
  omega

end Crypto.SHA512Update.ARM64

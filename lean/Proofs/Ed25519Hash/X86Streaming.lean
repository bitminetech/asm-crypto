import Proofs.Ed25519Hash.X86StreamingEntry

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Update (updateByteList)
open Crypto.Reference.SHA512Final (Input)
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_valid)

structure MessageMemory (s : Cpu) (rights : Authority) (message : ByteList) (extent : Nat) : Prop where
  valid : (⟨s.regs.get .rdx, extent⟩ : Region).Valid
  separate : (openingFrame s).Disjoint ⟨s.regs.get .rdx, extent⟩
  aligned : (s.regs.get .rdx).toNat % 8 = 0
  layout : message.WellFormed
  extentFits : extent < 2^64
  fits : message.size ≤ extent
  encoded : EncodedByteList (byteView s.mem) (s.regs.get .rdx) message
  readable : ∀ p, (⟨s.regs.get .rdx, extent⟩ : Region).Contains p → canonical p = true ∧ rights.readable p

theorem prefixDescRange (s : Cpu) :
    (⟨descriptorAddress s, 88⟩ : Region) = regionSlice (openingFrame s) 984 88 := by
  apply congrArg (fun p => (⟨p, 88⟩ : Region))
  change s.regs.get .rsp - 328#64 + 208#64 = s.regs.get .rsp - 1104#64 + 984#64
  bv_omega

theorem Initialized.updateDescriptor {profile base rights s words events}
    (h : Initialized profile base rights s words events)
    (c : StreamingMemory profile base rights s words) (prefixBytes : ByteArray)
    (size : prefixBytes.size = 8 * words)
    (bytes : ∀ i : Fin prefixBytes.size,
      s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = prefixBytes[i.val]!.toBitVec) :
    UpdateDescriptor s (initialized profile s words) (descriptorAddress s) (prefixDescriptor prefixBytes) 88 := by
  have frame := stackRegion_valid _ _ c.stackSpace
  have space := c.stackSpace
  have alignment := c.initLink.stackAlign
  have sizeWays : prefixBytes.size = 32 ∨ prefixBytes.size = 64 := by
    rcases c.wordsFit with h | h <;> simp [size, h]
  refine ⟨?_, ?_, prefixDescriptor_layout _ sizeWays, by decide, by change 88 ≤ 88; decide, h.descriptor _ size bytes, ?_, ?_, ?_⟩
  · rw [prefixDescRange]
    exact regionSlice_valid _ 984 88 frame (by decide : 984 + 88 ≤ 1104)
  · unfold descriptorAddress
    rw [show s.regs.get .rsp - 328#64 + 208#64 = s.regs.get .rsp - 120#64 by bv_omega,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 120 ≤ _; omega)]
    change ((s.regs.get .rsp).toNat - 120) % 8 = 0
    omega
  · rw [prefixDescRange]
    exact regionSlices_disjoint _ 0 768 984 88 frame (by decide) (by decide : 984 + 88 ≤ 1104)
  · rw [prefixDescRange]
    exact regionSlices_disjoint _ 768 8 984 88 frame (by decide) (by decide : 984 + 88 ≤ 1104)
  · rw [prefixDescRange]
    exact regionSlices_disjoint _ 776 200 984 88 frame (by decide) (by decide : 984 + 88 ≤ 1104)

theorem MessageMemory.updateDescriptor {s rights message extent profile base site stage value}
    (m : MessageMemory s rights message extent) (h : StreamStage profile base s site stage value)
    (valid : (openingFrame s).Valid) :
    UpdateDescriptor s stage (s.regs.get .rdx) message extent := by
  have apart (o n : Nat) (fits : o + n ≤ 1104) :
      (regionSlice (openingFrame s) o n).Disjoint ⟨s.regs.get .rdx, extent⟩ := by
    intro p hit
    exact m.separate p ⟨regionSlice_inside _ o n valid fits p hit.1, hit.2⟩
  refine ⟨m.valid, m.aligned, m.layout, m.extentFits, m.fits, ?_,
    apart 0 768 (by decide), apart 768 8 (by decide), apart 776 200 (by decide)⟩
  exact m.encoded.preserved m.layout m.fits m.valid
    (fun p hit => congrArg (fun b => some (none, b)) (h.outside p (fun inside => m.separate p ⟨inside, hit⟩)))

theorem messageSite {profile base s stage value}
    (h : StreamStage profile base s .message stage value) :
    UpdateSite s stage .message (s.regs.get .rdx) :=
  ⟨.inr rfl, h.stack, h.live, h.messagePtr⟩

theorem UpdateReturned.nextStage {profile base rights s stage site message fit events out value next}
    (r : UpdateReturned profile base rights s stage site message fit events out)
    (h : StreamStage profile base s site stage value)
    (valid : (openingFrame s).Valid)
    (nextPC : site.offset + 5 = next.argumentOffset) :
    StreamStage profile base s next out
      (updateByteList (Crypto.SHA512Update.ARM64.readInput (byteView (site.entry profile stage).mem)
        ((site.entry profile stage).regs.get .rdi)) message fit).2 := by
  refine ⟨r.stack.trans h.stack, ?_, r.live, ?_, (r.saved ⟨0, by decide⟩).trans h.outputPtr,
    (r.saved ⟨1, by decide⟩).trans h.messagePtr, ?_, fun i untouched => (r.saved i).trans (h.unspilled i untouched), ?_⟩
  · rw [r.pc, nextPC]
  · rw [r.stack]
    exact input_eq_of_components _ _ r.state.chain r.state.count r.state.tail
  · intro p outside
    have miss (o n : Nat) (fits : o + n ≤ 1104) (hit : (regionSlice (openingFrame s) o n).Contains p) :=
      outside (regionSlice_inside _ o n valid fits p hit)
    exact (r.frame p (miss 0 768 (by decide)) (miss 768 8 (by decide)) (miss 776 200 (by decide))).trans
      (h.outside p outside)
  · intro p saved
    have apart (o n : Nat) (ordered : o + n ≤ 1088) (hit : (regionSlice (openingFrame s) o n).Contains p) :=
      regionSlices_disjoint _ o n 1088 16 valid ordered (by decide : 1088 + 16 ≤ 1104) p ⟨hit, saved⟩
    exact (r.frame p (apart 0 768 (by decide)) (apart 768 8 (by decide)) (apart 776 200 (by decide))).trans
      (h.saved p saved)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem streamPair {profile base a b s t stageS stageT site av bv descS descT m n ex ey words next}
    (left : StreamingMemory profile base a s words) (right : StreamingMemory profile base b t words)
    (ha : StreamStage profile base s site stageS av) (hb : StreamStage profile base t site stageT bv)
    (ps : UpdateSite s stageS site descS) (pt : UpdateSite t stageT site descT)
    (ds : UpdateDescriptor s stageS descS m ex) (dt : UpdateDescriptor t stageT descT n ey)
    (ra : ∀ p, (⟨descS, ex⟩ : Region).Contains p → canonical p = true ∧ a.readable p)
    (rb : ∀ p, (⟨descT, ey⟩ : Region).Contains p → canonical p = true ∧ b.readable p)
    (sameSP : s.regs.get .rsp = t.regs.get .rsp) (sameDesc : descS = descT)
    (sameOffset : m.offset = n.offset) (sameSize : m.bytes.size = n.bytes.size)
    (sameCount : av.count = bv.count)
    (fitA : av.count.toNat + m.bytes.size < 2^64)
    (fitB : bv.count.toNat + n.bytes.size < 2^64)
    (nextPC : site.offset + 5 = next.argumentOffset) :
    ∃ ev outS outT, Replay profile base a stageS ev outS ∧ Replay profile base b stageT ev outT ∧
      StreamStage profile base s next outS (updateByteList av m fitA).2 ∧
      StreamStage profile base t next outT (updateByteList bv n fitB).2 ∧
      ev.length ≤ 13000 * m.bytes.size + 15003 := by
  have la := ha.callReady left ps
  have lb := hb.callReady right pt
  have va := ha.childInput la
  have vb := hb.childInput lb
  have childFitA : (Crypto.SHA512Update.ARM64.readInput (byteView (site.entry profile stageS).mem)
      ((site.entry profile stageS).regs.get .rdi)).count.toNat + m.bytes.size < 2^64 :=
    (congrArg (fun x : Input => x.count.toNat + m.bytes.size < 2^64) va).mpr fitA
  have childFitB : (Crypto.SHA512Update.ARM64.readInput (byteView (site.entry profile stageT).mem)
      ((site.entry profile stageT).regs.get .rdi)).count.toNat + n.bytes.size < 2^64 :=
    (congrArg (fun x : Input => x.count.toNat + n.bytes.size < 2^64) vb).mpr fitB
  obtain ⟨ev, outS, outT, ls, lt, cost⟩ := updateChild_matched la lb ps pt
    (left.updateData la ds ra) (right.updateData lb dt rb)
    (left.updateCode la ha) (right.updateCode lb hb)
    (ha.stack.trans ((congrArg (· - 328#64) sameSP).trans hb.stack.symm))
    sameDesc sameOffset sameSize ((congrArg Input.count va).trans (sameCount.trans (congrArg Input.count vb).symm)) childFitA childFitB
  have asShape := ls.nextStage ha la.frame nextPC
  have bsShape := lt.nextStage hb lb.frame nextPC
  have rewriteInput (x y : Crypto.Reference.SHA512Final.Input) (same : x = y) (value : ByteList)
      (xf : x.count.toNat + value.bytes.size < 2^64) (yf : y.count.toNat + value.bytes.size < 2^64) :
      (updateByteList x value xf).2 = (updateByteList y value yf).2 := by subst y; rfl
  exact ⟨ev, outS, outT, ls.trace, lt.trace,
    rewriteInput _ _ va _ childFitA fitA ▸ asShape, rewriteInput _ _ vb _ childFitB fitB ▸ bsShape, cost⟩

private theorem prefixReadable {profile base rights s words}
    (c : StreamingMemory profile base rights s words) :
    ∀ p, (⟨descriptorAddress s, 88⟩ : Region).Contains p → canonical p = true ∧ rights.readable p := by
  intro p hit
  exact c.stackRead _ (regionSlice_inside _ 984 88 (stackRegion_valid _ _ c.stackSpace)
    (by decide : 984 + 88 ≤ 1104) _ (prefixDescRange s ▸ hit))

theorem prefixFit {bytes : ByteArray} {words : Nat} (size : bytes.size = 8 * words)
    (bound : words = 4 ∨ words = 8) :
    initial.count.toNat + (prefixDescriptor bytes).bytes.size < 2^64 := by
  change 0 + bytes.size < 2^64
  omega

theorem prefixedCount {bytes : ByteArray}
    (fit : initial.count.toNat + (prefixDescriptor bytes).bytes.size < 2^64) :
    (updateByteList initial (prefixDescriptor bytes) fit).2.count.toNat = bytes.size :=
  prefix_update_count bytes.data fit

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem throughUpdates_matched {profile base a b s t words prefixS prefixT m n ex ey}
    (left : StreamingMemory profile base a s words) (right : StreamingMemory profile base b t words)
    (messageS : MessageMemory s a m ex) (messageT : MessageMemory t b n ey)
    (sizeS : (prefixS : ByteArray).size = 8 * words) (sizeT : (prefixT : ByteArray).size = 8 * words)
    (bytesS : ∀ i : Fin prefixS.size, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = prefixS[i.val]!.toBitVec)
    (bytesT : ∀ i : Fin prefixT.size, t.mem.read (t.regs.get .rdi + BitVec.ofNat 64 i.val) = prefixT[i.val]!.toBitVec)
    (totalS : prefixS.size + m.bytes.size < 2^64) (totalT : prefixT.size + n.bytes.size < 2^64)
    (canonicalLink : canonical (base + 79#64) = true)
    (wxS : ∀ p, a.executable p → ¬a.writable p) (wxT : ∀ p, b.executable p → ¬b.writable p)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (prefixPtr : s.regs.get .rdi = t.regs.get .rdi)
    (lengthPtr : s.regs.get .rsi = t.regs.get .rsi) (messagePtr : s.regs.get .rdx = t.regs.get .rdx)
    (offsets : m.offset = n.offset) (lengths : m.bytes.size = n.bytes.size) :
    let fa := prefixFit sizeS left.wordsFit
    let fb := prefixFit sizeT right.wordsFit
    let pa := (updateByteList initial (prefixDescriptor prefixS) fa).2
    let pb := (updateByteList initial (prefixDescriptor prefixT) fb).2
    let ma : pa.count.toNat + m.bytes.size < 2^64 := (prefixedCount fa).symm ▸ totalS
    let mb : pb.count.toNat + n.bytes.size < 2^64 := (prefixedCount fb).symm ▸ totalT
    ∃ ev outS outT, Replay profile base a s ev outS ∧ Replay profile base b t ev outT ∧
      StreamStage profile base s .final outS (updateByteList pa m ma).2 ∧
      StreamStage profile base t .final outT (updateByteList pb n mb).2 ∧
      ev.length ≤ 13000 * m.bytes.size + 900000 := by
  intro fa fb pa pb ma mb
  obtain ⟨opening, sa, sb⟩ := openingThroughInit_matched left.toOpeningMemory right.toOpeningMemory
    left.initLink right.initLink canonicalLink wxS wxT sp prefixPtr lengthPtr
  obtain ⟨first, midS, midT, ls, lt, hs, ht, firstCost⟩ := streamPair left right sa.stage sb.stage
    (initialized_prefix_site sa) (initialized_prefix_site sb)
    (sa.updateDescriptor left prefixS sizeS bytesS) (sb.updateDescriptor right prefixT sizeT bytesT)
    (prefixReadable left) (prefixReadable right) sp
    (by unfold descriptorAddress; rw [sp]) rfl (sizeS.trans sizeT.symm) rfl fa fb (next := .message) (by decide)
  have frameS := stackRegion_valid _ _ left.stackSpace
  have frameT := stackRegion_valid _ _ right.stackSpace
  have sameCount : pa.count = pb.count := BitVec.eq_of_toNat_eq
    ((prefixedCount fa).trans ((sizeS.trans sizeT.symm).trans (prefixedCount fb).symm))
  obtain ⟨second, outS, outT, ms, mt, doneS, doneT, secondCost⟩ :=
    streamPair left right hs ht (messageSite hs) (messageSite ht)
      (messageS.updateDescriptor hs frameS) (messageT.updateDescriptor ht frameT)
      messageS.readable messageT.readable sp messagePtr offsets lengths sameCount ma mb (next := .final) (by decide)
  have size : (prefixDescriptor prefixS).bytes.size = 8 * words := sizeS
  have limit : words ≤ 8 := by have := left.wordsFit; omega
  have front := sa.work
  refine ⟨(opening ++ first) ++ second, outS, outT, (sa.trace.append ls).append ms,
    (sb.trace.append lt).append mt, doneS, doneT, ?_⟩
  simp only [List.length_append]
  omega

end Crypto.Ed25519.Hash.X86_64

import Proofs.Ed25519PointDecode.ARM64Memory

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open PointEncode (Encoding)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (heldField slice slice_inside disjointSlices slice_valid alignedOffset)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X25519.Add (fieldRegion)
open Crypto.X25519.Add.ARM64 (readWords)
open EthLib.Base.ByteOrder (toLE)

def resultArea (s : State) : Region := ⟨s.readReg64 .x19, 128⟩
def resultField (s : State) (offset : Nat) : Region := slice (resultArea s) offset 32

structure ResultPlacement (base : BitVec 64) (s : State) : Prop where
  fits : (resultArea s).Valid
  aligned : (resultArea s).base.toNat % 8 = 0
  locals : (resultArea s).Disjoint (localSlots s)
  code : (resultArea s).Disjoint (Crypto.Ed25519.FeMul.ARM64.imageRegion (childBase base .mul))
  stack : (mulScratch s).Disjoint (resultArea s)
  writes : ∀ p, (resultArea s).Contains p → s.mem.canWrite p 1 = true

theorem ResultPlacement.transport {base : BitVec 64} {s start out : State} {events : List InstructionObservation}
    (g : ResultPlacement base s) (run : LinkedExecution (imageAt base) start events out)
    (oldMemory : start.mem = s.mem) (sp : out.sp = s.sp) (dst : out.readReg64 .x19 = s.readReg64 .x19) :
    ResultPlacement base out := by
  have area : resultArea out = resultArea s := by simp only [resultArea, dst]
  have locals : localSlots out = localSlots s := by simp only [localSlots, sp]
  have scratch : mulScratch out = mulScratch s := by simp only [mulScratch, sp]
  refine ⟨area.symm ▸ g.fits, area.symm ▸ g.aligned, ?_, area.symm ▸ g.code, ?_, ?_⟩
  · rw [area, locals]
    exact g.locals
  · rw [area, scratch]
    exact g.stack
  · intro p h
    have write := g.writes p (area ▸ h)
    rw [← oldMemory] at write
    unfold Arm64.Memory.canWrite at *
    simp only [Crypto.ARM64.Imported.allPerm_true_iff] at *
    exact fun j hj => (run.keeps_permissions (p + BitVec.ofNat 64 j)) ▸ write j hj

theorem ResultPlacement.follow {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (g : ResultPlacement base s) (run : LinkedExecution (imageAt base) s events out)
    (sp : out.sp = s.sp) (dst : out.readReg64 .x19 = s.readReg64 .x19) :
    ResultPlacement base out :=
  g.transport run rfl sp dst

theorem ResultPlacement.fieldFits {base : BitVec 64} {s : State} (g : ResultPlacement base s)
    (off : Nat) (fits : off + 32 ≤ 128) : (resultField s off).Valid :=
  slice_valid g.fits fits (by decide)

theorem ResultPlacement.fieldInside {base : BitVec 64} {s : State} (g : ResultPlacement base s)
    {off : Nat} (fits : off + 32 ≤ 128) (p : BitVec 64)
    (hit : (resultField s off).Contains p) : (resultArea s).Contains p :=
  slice_inside g.fits fits (by decide) p hit

theorem ResultPlacement.fieldsApart {base : BitVec 64} {s : State} (g : ResultPlacement base s)
    {lo hi : Nat} (fits : hi + 32 ≤ 128) (apart : lo + 32 ≤ hi) :
    (resultField s lo).Disjoint (resultField s hi) :=
  disjointSlices g.fits (by change lo + 32 ≤ 128; omega) fits (by decide) (by decide) apart

theorem ResultPlacement.writeCoords {base : BitVec 64} {s : State} (g : ResultPlacement base s) :
    outputWritable s := by
  intro i j
  apply writeSpan
  intro k fk
  rw [BitVec.add_assoc (_ + _), ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact g.writes _ (regionMember (resultArea s) g.fits _ (by
    change 32 * i.val + (8 * j.val + k) < 128
    have hi := i.isLt
    have hj := j.isLt
    omega))

theorem ResultPlacement.product {base : BitVec 64} {s : State} (g : ResultPlacement base s) :
    OutputPlacement base s := by
  have inside := g.fieldInside (off := 96) (by decide)
  refine ⟨g.fieldFits 96 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · exact alignedOffset _ _ g.aligned (by decide)
  · exact fun p both => g.locals p ⟨inside p both.1, both.2⟩
  · exact fun p both => g.code p ⟨inside p both.1, both.2⟩
  · exact fun p both => g.stack p ⟨both.1, inside p both.2⟩
  · exact fun p hit => g.writes p (inside p hit)

set_option maxHeartbeats 2000000 in
theorem outputMemory_frame {base : BitVec 64} {s : State} (g : ResultPlacement base s)
    (p : BitVec 64) (outside : ¬(resultArea s).Contains p) :
    (outputMemory s).cells p = s.mem.cells p := by
  unfold outputMemory copyMemory
  exact (writeFieldFrame _ _ _ (g.fieldFits 64 (by decide)) p
    (fun hit => outside (g.fieldInside (off := 64) (by decide) p hit))).trans
    ((writeFieldFrame _ _ _ (g.fieldFits 32 (by decide)) p
    (fun hit => outside (g.fieldInside (off := 32) (by decide) p hit))).trans
    (writeFieldFrame _ _ _ (by simpa [resultField, slice, resultArea] using g.fieldFits 0 (by decide)) p
    (fun hit => outside (g.fieldInside (off := 0) (by decide) p (by simpa [resultField, slice, resultArea] using hit)))))

set_option maxHeartbeats 2000000 in
theorem outputMemory_values {base : BitVec 64} {s : State} (g : ResultPlacement base s)
    (locals : PrefixPlacement base s) :
    (readWords (outputMemory s) (s.readReg64 .x19)).bytes = fieldAt s (localField s 96).base ∧
    (readWords (outputMemory s) (s.readReg64 .x19 + 32#64)).bytes = fieldAt s (localField s 0).base ∧
    (readWords (outputMemory s) (s.readReg64 .x19 + 64#64)).bytes = PointDecode.one := by
  let dst := s.readReg64 .x19
  let xx := copyMemory s.mem (s.sp + 96#64) dst
  let yy := copyMemory xx s.sp (dst + 32#64)
  have xFit : (fieldRegion dst).Valid := by
    simpa [dst, resultField, slice, resultArea] using g.fieldFits 0 (by decide)
  have yFit : (fieldRegion (dst + 32#64)).Valid := g.fieldFits 32 (by decide)
  have zFit : (fieldRegion (dst + 64#64)).Valid := g.fieldFits 64 (by decide)
  have xBefore (off : Nat) (sep : 32 ≤ off) (fit : off + 32 ≤ 128) :
      (fieldRegion (dst + BitVec.ofNat 64 off)).Disjoint (fieldRegion dst) := by
    have apart := g.fieldsApart (lo := 0) (hi := off) fit (by omega)
    intro p h
    apply apart p
    exact ⟨by simpa [dst, resultField, slice, resultArea] using h.2, h.1⟩
  have yBefore : (fieldRegion (dst + 64#64)).Disjoint (fieldRegion (dst + 32#64)) :=
    fun p h => g.fieldsApart (lo := 32) (hi := 64) (by decide) (by decide) p ⟨h.2, h.1⟩
  have ys : (readWords xx s.sp).bytes = (readWords s.mem s.sp).bytes := by
    apply writtenThenHeld xFit (by simpa [localField, fieldRegion, slice, localSlots] using (locals.localRegion 0 (by decide) (by decide)).1)
    intro p h
    exact g.locals p ⟨g.fieldInside (off := 0) (by decide) p (by simpa [dst, resultField, slice, resultArea] using h.1),
      (locals.localRegion 0 (by decide) (by decide)).2.2 p (by simpa [localField, slice, localSlots, fieldRegion] using h.2) |>.1⟩
  have atY : (readWords yy dst).bytes = (readWords xx dst).bytes := writtenThenHeld yFit xFit (xBefore 32 (by decide) (by decide))
  constructor
  · change (readWords (writeWords yy (dst + 64#64) (constantWords 1) 4) dst).bytes = _
    rw [writtenThenHeld zFit xFit (xBefore 64 (by decide) (by decide)), atY, copyCoordinate_bytes]
    rfl
  · constructor
    · change (readWords (writeWords yy (dst + 64#64) (constantWords 1) 4) (dst + 32#64)).bytes = _
      rw [writtenThenHeld zFit yFit yBefore, copyCoordinate_bytes, ys]
      change (readWords s.mem s.sp).bytes = (readWords s.mem (s.sp + 0#64)).bytes
      rw [BitVec.add_zero]
    · change (readWords (writeWords yy (dst + 64#64) (constantWords 1) 4) (dst + 64#64)).bytes = _
      rw [readWrittenWords]
      decide +kernel


def writeSegments (dst : BitVec 64) : List Segment :=
  [.control .write dst 0, .field outputStage dst 0]

structure PointWrite (base : BitVec 64) (s out : FramedCPU) (events : List InstructionObservation)
    (x y : Encoding) : Prop where
  count : events.length ≤ childInstructionBound + 8 + 17
  native : LinkedExecution (imageAt base) s.cpu events out.cpu
  observed : ObservationFlow base s.cpu.sp (writeSegments (s.cpu.readReg64 .x19)) events
  fpcr : out.fpcr = s.fpcr
  pc : out.cpu.pc = base + 704#64
  live : out.cpu.status = .Running
  stack : out.cpu.sp = s.cpu.sp
  output : out.cpu.readReg64 .x19 = s.cpu.readReg64 .x19
  xValue : fieldAt out.cpu (s.cpu.readReg64 .x19) = x
  yValue : fieldAt out.cpu (s.cpu.readReg64 .x19 + 32#64) = y
  zValue : fieldAt out.cpu (s.cpu.readReg64 .x19 + 64#64) = PointDecode.one
  tValue : fieldAt out.cpu (s.cpu.readReg64 .x19 + 96#64) = PointDecode.mul x y
  keeps : ∀ p, ¬(resultArea s.cpu).Contains p → ¬(mulScratch s.cpu).Contains p →
    out.cpu.mem.cells p = s.cpu.mem.cells p

set_option maxHeartbeats 3000000 in
theorem writePoint {base : BitVec 64} {s : FramedCPU} {x y : Encoding}
    (c : PrefixContext base s.cpu) (geometry : ResultPlacement base s.cpu)
    (pc : s.cpu.pc = base + 620#64) (live : s.cpu.status = .Running)
    (xr : fieldAt s.cpu (localField s.cpu 96).base = x)
    (yr : fieldAt s.cpu (localField s.cpu 0).base = y) :
    ∃ out events, PointWrite base s out events x y := by
  let stored : FramedCPU := ⟨runDecoded outputCoordinates s.cpu, s.fpcr⟩
  have readsX := c.slots.readField 96 (by decide)
  have readsY := c.slots.readField 0 (by decide)
  obtain ⟨front, path⟩ := outputCoordinates_framed base s pc live c.wrapper readsX readsY geometry.writeCoords
  obtain ⟨writePC, writeMem, writeSP, writeLive, writeDst⟩ :=
    outputCoordinates_effect s.cpu readsX readsY geometry.writeCoords
  have pathNative := path.toLinked (images := imageAt base) (tag := .decoder)
  have current := c.follow pathNative writeSP
  have place := geometry.follow pathNative writeSP writeDst
  have storedPC : stored.cpu.pc = base + BitVec.ofNat 64 (stageAt outputStage).startPC := by
    rw [show stored.cpu.pc = _ from writePC, pc, BitVec.add_assoc]
    exact congrArg (fun n => base + n) (by decide +kernel : 620#64 + 68#64 = BitVec.ofNat 64 (stageAt outputStage).startPC)
  obtain ⟨out, product, tResult⟩ := current.outputProduct (writeLive.trans live) storedPC place.product
  have memory : stored.cpu.mem = outputMemory s.cpu := writeMem
  have coords := outputMemory_values geometry c.slots
  have keepLocal (off : Nat) (align : off % 32 = 0) (fits : off + 32 ≤ 352) :
      fieldAt stored.cpu (localField stored.cpu off).base = fieldAt s.cpu (localField s.cpu off).base := by
    rw [show (localField stored.cpu off).base = (localField s.cpu off).base by simp only [localField, show stored.cpu.sp = _ from writeSP]]
    apply heldField (region := localField s.cpu off) (c.slots.localRegion off align fits).1 rfl
    intro p hit
    have localHit := (c.slots.localRegion off align fits).2.2 p hit |>.1
    rw [show stored.cpu.mem.cells p = _ from congrArg (·.cells p) memory]
    exact outputMemory_frame geometry p (fun written => geometry.locals p ⟨written, localHit⟩)
  have keepCoordinate (off : Nat) (fits : off + 32 ≤ 96) :
      fieldAt out.cpu (resultField s.cpu off).base = fieldAt stored.cpu (resultField s.cpu off).base := by
    apply heldField (region := resultField s.cpu off) (geometry.fieldFits off (by omega)) rfl
    intro p hit
    have inside := geometry.fieldInside (off := off) (by omega) p hit
    apply product.keeps p
    · intro changeByte
      change (fieldRegion (stored.cpu.readReg64 .x19 + 96#64)).Contains p at changeByte
      rw [show stored.cpu.readReg64 .x19 = _ from writeDst] at changeByte
      exact geometry.fieldsApart (lo := off) (hi := 96) (by decide) fits p ⟨hit, changeByte⟩
    · intro scratch
      rcases scratch with ⟨_, mul⟩ | ⟨h, _⟩
      · apply geometry.stack p ⟨?_, inside⟩
        change (⟨(runDecoded outputCoordinates s.cpu).sp - 64#64, 64⟩ : Region).Contains p at mul
        rw [writeSP] at mul
        exact mul
      · cases h
  have observed : ObservationFlow base s.cpu.sp (writeSegments (s.cpu.readReg64 .x19)) (front ++ product.events) :=
    (ObservationFlow.single (writeTrace path pc rfl rfl)).append
      (.single (productTrace product.observed writeSP writeDst))
  refine ⟨out, _, ?_, pathNative.append product.native, observed, product.fpcr.trans path.frames, product.abi.returns,
    product.abi.running, product.abi.stack.trans writeSP, product.abi.output.trans writeDst, ?_, ?_, ?_, ?_, ?_⟩
  · have n := product.count
    have k : front.length = 17 := path.count
    rw [List.length_append, k]
    omega
  · have xKeep := keepCoordinate 0 (by decide)
    change fieldAt out.cpu (s.cpu.readReg64 .x19 + 0#64) =
      fieldAt stored.cpu (s.cpu.readReg64 .x19 + 0#64) at xKeep
    simp only [BitVec.add_zero] at xKeep
    rw [xKeep, fieldAt, memory, coords.1]
    exact xr
  · change fieldAt out.cpu (resultField s.cpu 32).base = y
    rw [keepCoordinate 32 (by decide), fieldAt, memory]
    exact coords.2.1.trans yr
  · change fieldAt out.cpu (resultField s.cpu 64).base = PointDecode.one
    rw [keepCoordinate 64 (by decide), fieldAt, memory]
    exact coords.2.2
  · rw [product.abi.output, show stored.cpu.readReg64 .x19 = _ from writeDst] at tResult
    rw [tResult, keepLocal 96 (by decide) (by decide), keepLocal 0 (by decide) (by decide), xr, yr]
  · intro p result scratch
    have kept := product.keeps p
      (by
        intro h
        change (fieldRegion (stored.cpu.readReg64 .x19 + 96#64)).Contains p at h
        rw [show stored.cpu.readReg64 .x19 = _ from writeDst] at h
        exact result (geometry.fieldInside (off := 96) (by decide) p h))
      (by
        intro h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · apply scratch
          change (⟨(runDecoded outputCoordinates s.cpu).sp - 64#64, 64⟩ : Region).Contains p at h
          rw [writeSP] at h
          exact h
        · cases h)
    exact kept.trans ((congrArg (·.cells p) memory).trans (outputMemory_frame geometry p result))

end Crypto.Ed25519.PointDecode.ARM64

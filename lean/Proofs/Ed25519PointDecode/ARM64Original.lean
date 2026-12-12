import Proofs.Ed25519PointDecode.ARM64EntryTrace
import Proofs.Ed25519PointDecode.ARM64WritePoint

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open PointEncode (Encoding)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (heldField slice slice_inside disjointSlices slice_valid)
open Crypto.Poly1305.ARM64 (reserveLocals enter_caller callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (frameMem enteredState savedRegister writeWords writeWords_word read64_eq_of_cells)
open Crypto.X25519.Add (fieldRegion Words ofLE_words B)
open Crypto.X25519.Add.ARM64 (readWords)
open EthLib.Base.ByteOrder (ofLE toLE)

def rawEncoding (s : State) : Encoding :=
  fieldAt s (s.readReg64 .x0)

theorem rawEncoding_value (s : State) : ofLE (rawEncoding s) = canonicalInteger s := by
  change ofLE (readWords s.mem (s.readReg64 .x0)).bytes = _
  rw [ofLE_words]
  rfl

def originalOrdinate (s : State) : Encoding := toLE 32 (canonicalInteger s % 2^255)
def originalSign (s : State) : Nat := canonicalInteger s / 2^255

theorem originalSign_binary (s : State) : originalSign s ≤ 1 := by
  unfold originalSign canonicalInteger
  rw [(split_top _ _ _ _).1, BitVec.toNat_ushiftRight]
  have fit := (s.mem.read64 (s.readReg64 .x0 + 24#64)).isLt
  omega

def readyState (s : State) : State := runRange (preparedInput (savedFrame s))

private theorem straightInput {s : State} (g : RangeInvocation s) :
    let a := savedFrame s
    let b := runDecoded readInput a
    b.pc = a.pc + 20#64 ∧ b.mem = a.mem ∧ b.sp = a.sp ∧ b.status = a.status ∧
    b.readReg64 .x19 = a.readReg64 .x1 ∧ b.readReg64 .x9 = a.mem.read64 (a.readReg64 .x0) ∧
    b.readReg64 .x10 = a.mem.read64 (a.readReg64 .x0 + 8#64) ∧
    b.readReg64 .x11 = a.mem.read64 (a.readReg64 .x0 + 16#64) ∧
    b.readReg64 .x12 = ((a.mem.read64 (a.readReg64 .x0 + 24#64) <<< 1) >>> 1) := by
  have rd := readInput_effect (savedFrame s)
    (by simpa using savedFrame_inputRead s g 0) (savedFrame_inputRead s g 1)
    (savedFrame_inputRead s g 2) (savedFrame_inputRead s g 3)
  exact ⟨rd.1, rd.2.1, rd.2.2.1, rd.2.2.2.1, rd.2.2.2.2.1, rd.2.2.2.2.2.1, rd.2.2.2.2.2.2.1,
    rd.2.2.2.2.2.2.2.1, rd.2.2.2.2.2.2.2.2.1⟩

private theorem writtenInput {s : State} (g : RangeInvocation s) :
    let b := runDecoded readInput (savedFrame s)
    let c := preparedInput (savedFrame s)
    c.pc = b.pc + 8#64 ∧ c.regs = b.regs ∧ c.sp = b.sp ∧ c.status = b.status := by
  let b := runDecoded readInput (savedFrame s)
  have h := straightInput g
  have start := savedFrame_shape s g
  have wr := writeOrdinate_effect b
    (by simpa only [State.spAligned, show b.sp = _ from h.2.2.1, start.2.1, frameArea] using g.localsAligned)
    (by simpa [show b.sp = _ from h.2.2.1, show b.mem = _ from h.2.1] using savedFrame_ordinateWrite s g 0)
    (by simpa only [show b.sp = _ from h.2.2.1, show b.mem = _ from h.2.1] using savedFrame_ordinateWrite s g 1)
    (by simpa only [show b.sp = _ from h.2.2.1, show b.mem = _ from h.2.1] using savedFrame_ordinateWrite s g 2)
    (by simpa only [show b.sp = _ from h.2.2.1, show b.mem = _ from h.2.1] using savedFrame_ordinateWrite s g 3)
  exact ⟨wr.1, wr.2.1, wr.2.2.1, wr.2.2.2.1⟩

theorem savedFrame_output {s : State} (g : RangeInvocation s) :
    (savedFrame s).readReg64 .x1 = s.readReg64 .x1 := by
  rw [show savedFrame s = reserveLocals (enteredState s 96#64) 352#12 from
    enter_caller s 352#12 g.aligned g.frameAligned g.saveWrite]
  rfl

theorem preparedInput_output {s : State} (g : RangeInvocation s) :
    (preparedInput (savedFrame s)).readReg64 .x19 = s.readReg64 .x1 := by
  have rd := straightInput g
  have wr := writtenInput g
  have reg : (preparedInput (savedFrame s)).readReg64 .x19 =
      (runDecoded readInput (savedFrame s)).readReg64 .x19 := by
    change (preparedInput (savedFrame s)).regs.read 19#5 =
      (runDecoded readInput (savedFrame s)).regs.read 19#5
    rw [wr.2.1]
  exact reg.trans (rd.2.2.2.2.1.trans (savedFrame_output g))

private theorem rangeWords_keeps (s : State) :
    (runDecoded rangeWords s).readReg64 .x19 = s.readReg64 .x19 ∧
    (runDecoded rangeWords s).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [rangeWords, runDecoded, execInstWithSvc, execLogicalShift,
    execAddSubImm, execAddSubShift, execMoveWide, evalAddSub, evalLogical, State.setPState, State.setPC,
    State.advancePC, State.readReg64, State.writeReg64, State.readReg, State.writeReg, RegFile.read,
    RegFile.write, Reg.x19, Reg.x20]
  split <;> simp (config := {decide := true})

private theorem rangeTop_keeps (s : State) :
    (runDecoded rangeTop s).readReg64 .x19 = s.readReg64 .x19 ∧
    (runDecoded rangeTop s).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [rangeTop, runDecoded, execInstWithSvc, execLogicalShift,
    execAddSubImm, execAddSubShift, execMoveWide, evalAddSub, evalLogical, State.setPState, State.setPC,
    State.advancePC, State.readReg64, State.writeReg64, State.readReg, State.writeReg, RegFile.read,
    RegFile.write, Reg.x19, Reg.x20]
  split <;> simp (config := {decide := true})

private theorem rangeLow_keeps (s : State) :
    (runDecoded rangeLow s).readReg64 .x19 = s.readReg64 .x19 ∧
    (runDecoded rangeLow s).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [rangeLow, runDecoded, execInstWithSvc, execLogicalShift,
    execAddSubImm, execAddSubShift, execMoveWide, evalAddSub, evalLogical, State.setPState, State.setPC,
    State.advancePC, State.readReg64, State.writeReg64, State.readReg, State.writeReg, RegFile.read,
    RegFile.write, Reg.x19, Reg.x20]
  split <;> simp (config := {decide := true})

theorem runRange_keeps (s : State) :
    (runRange s).readReg64 .x19 = s.readReg64 .x19 ∧
    (runRange s).readReg64 .x20 = s.readReg64 .x20 := by
  unfold runRange
  dsimp only
  have w := rangeWords_keeps s
  have t := rangeTop_keeps (runDecoded rangeWords s)
  have l := rangeLow_keeps (runDecoded rangeTop (runDecoded rangeWords s))
  split
  · split
    · exact ⟨l.1.trans (t.1.trans w.1), l.2.trans (t.2.trans w.2)⟩
    · exact ⟨t.1.trans w.1, t.2.trans w.2⟩
  · exact w

theorem preparedInput_ordinate {s : State} (g : RangeInvocation s) :
    fieldAt (preparedInput (savedFrame s)) (frameArea s).base = originalOrdinate s := by
  let a := savedFrame s
  let b := runDecoded readInput a
  have h := straightInput g
  have words : readWords (preparedInput a).mem (frameArea s).base =
    ⟨a.mem.read64 (a.readReg64 .x0), a.mem.read64 (a.readReg64 .x0 + 8#64),
      a.mem.read64 (a.readReg64 .x0 + 16#64), (a.mem.read64 (a.readReg64 .x0 + 24#64) <<< 1) >>> 1⟩ := by
    rw [preparedInput_memory s g, readWrittenWords]
    exact Words.mk.injEq .. |>.mpr ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
  apply RISCV64.exactFieldBytes
  rw [fieldAt, words, ofLE_words, originalOrdinate, ofLE_bytes _ (by omega)]
  rw [← savedFrame_integer s g]
  exact (split_top _ _ _ _).2.symm

private theorem guardWordsValue {s : State} (g : RangeInvocation s) :
    (rangeRegisters (preparedInput (savedFrame s))).value = canonicalInteger s % 2^255 := by
  have rd := straightInput g
  have wr := writtenInput g
  have keep (r : BitVec 5) : (preparedInput (savedFrame s)).readReg64 (.gpr r) =
      (runDecoded readInput (savedFrame s)).readReg64 (.gpr r) := by
    simp only [State.readReg64, wr.2.1]
  change assemble ((preparedInput (savedFrame s)).readReg64 (.gpr 9#5)).toNat
    ((preparedInput (savedFrame s)).readReg64 (.gpr 10#5)).toNat
    ((preparedInput (savedFrame s)).readReg64 (.gpr 11#5)).toNat
    ((preparedInput (savedFrame s)).readReg64 (.gpr 12#5)).toNat = _
  simp only [Reg.x9, Reg.x10, Reg.x11, Reg.x12] at rd
  rw [keep 9#5, keep 10#5, keep 11#5, keep 12#5, rd.2.2.2.2.2.1, rd.2.2.2.2.2.2.1,
    rd.2.2.2.2.2.2.2.1, rd.2.2.2.2.2.2.2.2, ← (split_top _ _ _ _).2]
  rw [← savedFrame_integer s g]
  rfl

theorem rangePublic {s t : State} (g : RangeInvocation s) (h : RangeInvocation t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (input : canonicalInteger s = canonicalInteger t) :
    RangePublic (preparedInput (savedFrame s)) (preparedInput (savedFrame t)) := by
  have a := savedFrame_shape s g
  have b := savedFrame_shape t h
  have rd := straightInput g
  have rd' := straightInput h
  have wr := writtenInput g
  have wr' := writtenInput h
  refine ⟨?_, ?_, RISCV64.words_injective _ _ ?_⟩
  · rw [wr.1, wr'.1, rd.1, rd'.1, a.1, b.1, pc]
  · rw [wr.2.2.1, wr'.2.2.1, rd.2.2.1, rd'.2.2.1, a.2.1, b.2.1, frameArea, frameArea, sp]
  · rw [guardWordsValue g, guardWordsValue h, input]

theorem readyState_replay {base : BitVec 64} {s : FramedCPU} (g : RangeInvocation s.cpu)
    (pc : s.cpu.pc = base) (live : s.cpu.status = .Running) (loaded : (program base).CodeLoaded s.cpu.mem) :
    ∃ events, LinkedExecution (imageAt base) s.cpu events (readyState s.cpu) ∧ events.length ≤ 23 ∧ EntryTrace base s events := by
  obtain ⟨a, enterPath⟩ := savedFrame_framed base s pc live loaded g
  have enterNative := enterPath.toLinked (images := imageAt base) (tag := .decoder)
  obtain ⟨b, inputPath⟩ := preparedInput_framed base s pc live (enterNative.keeps_code loaded) g
  have inputNative := inputPath.toLinked (images := imageAt base) (tag := .decoder)
  have beforeGuard : (preparedInput (savedFrame s.cpu)).pc = base + 60#64 := by
    rw [(writtenInput g).1, (straightInput g).1, (savedFrame_shape s.cpu g).1, pc]
    bv_omega
  have liveGuard := (writtenInput g).2.2.2.trans
    ((straightInput g).2.2.2.1.trans ((savedFrame_shape s.cpu g).2.2.1.trans live))
  obtain ⟨c, rangePath, rangeCount, witnessed⟩ := runRange_framed base ⟨preparedInput (savedFrame s.cpu), s.fpcr⟩
    beforeGuard liveGuard (inputNative.keeps_code (enterNative.keeps_code loaded))
  have rangeNative := rangePath.toLinked (images := imageAt base) (tag := .decoder)
  refine ⟨a ++ b ++ c, (enterNative.append inputNative).append rangeNative, ?_,
    ⟨a, b, c, enterPath, inputPath, witnessed, rfl⟩⟩
  rw [← rangePath.count] at rangeCount
  have enterCount : a.length = 8 := enterPath.count
  have inputCount : b.length = 7 := inputPath.count
  simp only [List.length_append, enterCount, inputCount]
  omega


def storageArea (s : State) : Region := ⟨s.sp - 704#64, 704⟩

def addressState (s : State) : State :=
  (s.writeReg64 .sp (frameArea s).base).writeReg64 .x19 (s.readReg64 .x1)

theorem addressState_mem (s : State) : (addressState s).mem = s.mem := rfl
theorem addressState_sp (s : State) : (addressState s).sp = (frameArea s).base := rfl
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem addressState_output (s : State) : (addressState s).readReg64 .x19 = s.readReg64 .x1 := by
  simp (config := {decide := true}) [addressState, State.writeReg64, State.writeReg, State.readReg64,
    State.readReg, RegFile.write, RegFile.read, Reg.x19]

theorem frameSlice (s : State) : frameArea s = slice (storageArea s) 256 448 := by
  unfold frameArea storageArea slice
  congr 1
  bv_omega

theorem saveSlice (s : State) : savedArea s = slice (storageArea s) 608 96 := by
  change (⟨s.sp - 96#64, 96⟩ : Region) = ⟨s.sp - 704#64 + 608#64, 96⟩
  have same : s.sp - 96#64 = s.sp - 704#64 + 608#64 := by bv_omega
  rw [same]

theorem localsSlice {s state : State} (sp : state.sp = (frameArea s).base) :
    localSlots state = slice (storageArea s) 256 352 := by
  change (⟨state.sp, 352⟩ : Region) = _
  rw [sp, frameSlice]
  rfl

theorem powerSlice {s state : State} (sp : state.sp = (frameArea s).base) :
    Crypto.Ed25519.FePow.ARM64.stackArea state = slice (storageArea s) 0 256 := by
  unfold Crypto.Ed25519.FePow.ARM64.stackArea Crypto.Ed25519.FePow.ARM64.stackBound storageArea slice
  rw [sp]
  unfold frameArea
  congr 1
  bv_omega

theorem mulSlice {s state : State} (sp : state.sp = (frameArea s).base) :
    mulScratch state = slice (storageArea s) 192 64 := by
  unfold mulScratch storageArea slice
  rw [sp]
  unfold frameArea
  congr 1
  bv_omega

theorem frameInside {s : State} (valid : (storageArea s).Valid) (p : BitVec 64)
    (hit : (frameArea s).Contains p) : (storageArea s).Contains p := by
  rw [frameSlice] at hit
  exact slice_inside valid (by decide : 256 + 448 ≤ 704) (by decide) p hit

theorem saveInside {s : State} (valid : (storageArea s).Valid) (p : BitVec 64)
    (hit : (savedArea s).Contains p) : (storageArea s).Contains p := by
  rw [saveSlice] at hit
  exact slice_inside valid (by decide : 608 + 96 ≤ 704) (by decide) p hit

theorem nestedInside {s state : State} (valid : (storageArea s).Valid)
    (sp : state.sp = (frameArea s).base) (p : BitVec 64) (hit : nestedStack state p) :
    (storageArea s).Contains p := by
  rcases hit with locals | mul | power
  · rw [localsSlice sp] at locals
    exact slice_inside valid (by decide : 256 + 352 ≤ 704) (by decide) p locals
  · rw [mulSlice sp] at mul
    exact slice_inside valid (by decide : 192 + 64 ≤ 704) (by decide) p mul
  · rw [powerSlice sp] at power
    exact slice_inside valid (by decide : 0 + 256 ≤ 704) (by decide) p power

theorem savedOutsideNested {s state : State} (valid : (storageArea s).Valid)
    (sp : state.sp = (frameArea s).base) (p : BitVec 64) (saved : (savedArea s).Contains p) :
    ¬nestedStack state p := by
  rw [saveSlice] at saved
  intro hit
  rcases hit with locals | mul | power
  · rw [localsSlice sp] at locals
    exact disjointSlices valid (by decide : 256 + 352 ≤ 704) (by decide : 608 + 96 ≤ 704)
      (by decide) (by decide) (by decide : 256 + 352 ≤ 608) p ⟨locals, saved⟩
  · rw [mulSlice sp] at mul
    exact disjointSlices valid (by decide : 192 + 64 ≤ 704) (by decide : 608 + 96 ≤ 704)
      (by decide) (by decide) (by decide : 192 + 64 ≤ 608) p ⟨mul, saved⟩
  · rw [powerSlice sp] at power
    exact disjointSlices valid (by decide : 0 + 256 ≤ 704) (by decide : 608 + 96 ≤ 704)
      (by decide) (by decide) (by decide : 0 + 256 ≤ 608) p ⟨power, saved⟩

def callerOutput (s : State) : Region := ⟨s.readReg64 .x1, 128⟩

structure CallerGeometry (base : BitVec 64) (s : State) : Prop where
  range : RangeInvocation s
  storage : (storageArea s).Valid
  outputSeparate : (storageArea s).Disjoint (callerOutput s)
  fields : PrefixContext base (addressState s)
  result : ResultPlacement base (addressState s)
  literalSeparate : ∀ off, LiteralSlot off → (storageArea s).Disjoint (literalField base off)
  literals : ∀ off, LiteralSlot off → fieldAt s (literalField base off).base = literalEncoding off

theorem readyStack {s : State} (g : RangeInvocation s) : (readyState s).sp = (frameArea s).base :=
  (rangeFromEntry_effect s g).2.2.2.1

theorem readyState_sign {s : State} (g : RangeInvocation s) :
    ((readyState s).readReg64 .x20).toNat = originalSign s :=
  (congrArg BitVec.toNat (runRange_keeps (preparedInput (savedFrame s))).2).trans (rangeFromEntry_effect s g).1

theorem readyState_output {s : State} (g : RangeInvocation s) :
    (readyState s).readReg64 .x19 = s.readReg64 .x1 :=
  (runRange_keeps (preparedInput (savedFrame s))).1.trans (preparedInput_output g)

theorem readyState_ordinate {s : State} (g : RangeInvocation s) :
    fieldAt (readyState s) (localField (readyState s) 0).base = originalOrdinate s := by
  have mem : (readyState s).mem = (preparedInput (savedFrame s)).mem := (rangeFromEntry_effect s g).2.2.1
  rw [show (localField (readyState s) 0).base = (frameArea s).base by
    simp only [localField, readyStack g, BitVec.add_zero, fieldRegion], fieldAt_memory mem]
  exact preparedInput_ordinate g

theorem readyState_keeps {s : State} (g : RangeInvocation s) {p : BitVec 64}
    (saved : ¬(savedArea s).Contains p) (ordinate : ¬(fieldRegion (frameArea s).base).Contains p) :
    (readyState s).mem.cells p = s.mem.cells p := by
  have memory : (readyState s).mem = (preparedInput (savedFrame s)).mem := (rangeFromEntry_effect s g).2.2.1
  rw [memory, preparedInput_memory s g]
  have fits := slice_valid g.frameFits (by decide : 0 + 32 ≤ 448) (by decide)
  have valid : (fieldRegion (frameArea s).base).Valid := by
    simpa only [slice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using fits
  exact (writeFieldFrame _ _ _ valid p ordinate).trans (savedFrame_frame s g p saved)

theorem readyState_saved {s : State} (g : RangeInvocation s) (p : BitVec 64) (saved : (savedArea s).Contains p) :
    (readyState s).mem.cells p = (savedFrame s).mem.cells p := by
  have memory : (readyState s).mem = (preparedInput (savedFrame s)).mem := (rangeFromEntry_effect s g).2.2.1
  rw [memory, preparedInput_memory s g, savedArea_slice] at *
  have fits := slice_valid g.frameFits (by decide : 0 + 32 ≤ 448) (by decide)
  have valid : (fieldRegion (frameArea s).base).Valid := by
    simpa only [slice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using fits
  apply writeFieldFrame _ _ _ valid
  intro ordinate
  apply disjointSlices g.frameFits (by decide : 0 + 32 ≤ 448) (by decide : 352 + 96 ≤ 448)
    (by decide) (by decide) (by decide : 0 + 32 ≤ 352) p
  exact ⟨by simpa only [slice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using ordinate, saved⟩


theorem ordinateInFrame {s : State} (g : RangeInvocation s) (p : BitVec 64)
    (atY : (fieldRegion (frameArea s).base).Contains p) : (frameArea s).Contains p := by
  apply slice_inside (off := 0) (count := 32) g.frameFits (by decide : 0 + 32 ≤ 448) (by decide)
  simpa only [slice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using atY

theorem CallerGeometry.readyLiterals {base : BitVec 64} {s : State} (g : CallerGeometry base s)
    (off : Nat) (valid : LiteralSlot off) : fieldAt (readyState s) (literalField base off).base = literalEncoding off := by
  refine (heldField (region := literalField base off) (g.fields.slots.literalFits off valid) rfl ?_).trans (g.literals off valid)
  intro p hit
  have outside : ¬(storageArea s).Contains p := fun inside => g.literalSeparate off valid p ⟨inside, hit⟩
  apply readyState_keeps g.range
  · exact fun h => outside (saveInside g.storage p h)
  · exact fun h => outside (frameInside g.storage p (ordinateInFrame g.range p h))

structure Initialized (base : BitVec 64) (s out : FramedCPU) (events : List InstructionObservation)
    (y : Encoding) : Prop where
  count : events.length = 9
  observed : (control .initialize).Trace base s.cpu.sp events
  step : DecoderStep base s out events
  firstPC : out.cpu.pc = base + BitVec.ofNat 64 (prefixPC 0)
  context : PrefixContext base out.cpu
  zero : fieldAt out.cpu (localField out.cpu 288).base = PointDecode.zero
  one : fieldAt out.cpu (localField out.cpu 320).base = PointDecode.one
  yBytes : fieldAt out.cpu (localField out.cpu 0).base = y

set_option maxHeartbeats 3000000 in
theorem initializeRun {base : BitVec 64} {s : FramedCPU} {y : Encoding}
    (c : PrefixContext base s.cpu) (pc : s.cpu.pc = base + 92#64) (live : s.cpu.status = .Running)
    (ordinate : fieldAt s.cpu (localField s.cpu 0).base = y) :
    ∃ out events, Initialized base s out events y := by
  let out : FramedCPU := ⟨runDecoded initializeConstants s.cpu, s.fpcr⟩
  have zero := c.slots.writeField 288 (by decide)
  have one := c.slots.writeField 320 (by decide)
  obtain ⟨events, path⟩ := initializeConstants_framed base s pc live c.wrapper zero one
  obtain ⟨newPC, memory, sp, running, output, sign⟩ := initializeConstants_effect s.cpu zero one
  have native := path.toLinked (images := imageAt base) (tag := .decoder)
  have saved (p : BitVec 64) (outside : ¬nestedStack s.cpu p) :
      out.cpu.mem.cells p = s.cpu.mem.cells p := by
    refine (congrArg (·.cells p) memory).trans (initializedMemory_frame c.slots p ?_ ?_)
    · exact fun h => outside (.inl ((c.slots.localRegion 288 (by decide) (by decide)).2.2 p h).1)
    · exact fun h => outside (.inl ((c.slots.localRegion 320 (by decide) (by decide)).2.2 p h).1)
  have step : DecoderStep base s out events := ⟨native, path.frames, running.trans live, sp, output, sign, saved⟩
  have firstPC : out.cpu.pc = base + BitVec.ofNat 64 (prefixPC 0) := by
    rw [show out.cpu.pc = _ from newPC, pc, BitVec.add_assoc]
    exact congrArg (fun n => base + n) (by decide +kernel : 92#64 + 36#64 = BitVec.ofNat 64 (prefixPC 0))
  have constants := initializedConstants_bytes c.slots
  have z : fieldAt out.cpu (localField out.cpu 288).base = PointDecode.zero := by
    change (readWords out.cpu.mem (out.cpu.sp + 288#64)).bytes = _
    rw [show out.cpu.sp = _ from sp, show out.cpu.mem = _ from memory]
    exact constants.1
  have o : fieldAt out.cpu (localField out.cpu 320).base = PointDecode.one := by
    change (readWords out.cpu.mem (out.cpu.sp + 320#64)).bytes = _
    rw [show out.cpu.sp = _ from sp, show out.cpu.mem = _ from memory]
    exact constants.2
  have yBytes : fieldAt out.cpu (localField out.cpu 0).base = y := by
    refine Eq.trans ?_ ordinate
    rw [show (localField out.cpu 0).base = (localField s.cpu 0).base by simp only [localField, show out.cpu.sp = _ from sp]]
    apply heldField (region := localField s.cpu 0) (c.slots.localRegion 0 (by decide) (by decide)).1 rfl
    intro p hit
    refine (congrArg (·.cells p) memory).trans (initializedMemory_frame c.slots p ?_ ?_)
    · exact fun h => c.slots.localsDisjoint 0 288 (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, h⟩
    · exact fun h => c.slots.localsDisjoint 0 320 (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, h⟩
  exact ⟨out, events, path.count, controlTrace .initialize rfl rfl path pc rfl, step, firstPC, c.follow native sp, z, o, yBytes⟩

theorem CallerGeometry.keptLiterals {base : BitVec 64} {original : State} {s out : FramedCPU}
    (g : CallerGeometry base original) {events : List InstructionObservation}
    (path : DecoderStep base s out events) (sp : s.cpu.sp = (frameArea original).base)
    (literal : ∀ off, LiteralSlot off → fieldAt s.cpu (literalField base off).base = literalEncoding off)
    (off : Nat) (valid : LiteralSlot off) :
    fieldAt out.cpu (literalField base off).base = literalEncoding off := by
  refine (heldField (region := literalField base off) (g.fields.slots.literalFits off valid) rfl ?_).trans (literal off valid)
  intro p hit
  exact path.keeps p (fun h => g.literalSeparate off valid p ⟨nestedInside g.storage sp p h, hit⟩)

theorem PrefixRun.step {base : BitVec 64} {s out : FramedCPU} {initial : RISCV64.Fields Encoding}
    {n : Nat} {events : List InstructionObservation} (run : PrefixRun base s out initial n events) :
    DecoderStep base s out events :=
  ⟨run.native, run.fpcr, run.live, run.sp, run.output, run.sign,
    fun p h => run.keeps p (fun h₁ => h (.inl h₁)) (fun h₂ => h (.inr (.inl h₂))) (fun h₃ => h (.inr (.inr h₃)))⟩

end Crypto.Ed25519.PointDecode.ARM64

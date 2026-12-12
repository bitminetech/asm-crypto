import Proofs.Ed25519PointDecode.X86Return

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.X25519.Add (Words fieldRegion)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open PointEncode (Encoding)

theorem copyWords_eq {m : Mem} {source dest : Region} (n : Nat) (sourceValid : source.Valid)
    (destValid : dest.Valid) (srcFit : 8 * n ≤ source.bytes) (dstFit : 8 * n ≤ dest.bytes)
    (apart : source.Disjoint dest) :
    copyWords source.base dest.base 0 0 m n =
      writeWords m dest.base (fun i => m.readSize .q (source.base + BitVec.ofNat 64 (8 * i))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyWords, copyWord, BitVec.add_zero, writeWords]
    rw [ih (by omega) (by omega)]
    let words := fun i => m.readSize .q (source.base + BitVec.ofNat 64 (8 * i))
    have same : (writeWords m dest.base words n).readSize .q (source.base + BitVec.ofNat 64 (8 * n)) =
        m.readSize .q (source.base + BitVec.ofNat 64 (8 * n)) :=
      readWord_frame sourceValid _ (by omega) (fun p atSource =>
        writeWords_frame m dest words n destValid (by omega) p (fun atDst => apart p ⟨atSource, atDst⟩))
    simp only [show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    rw [same]

theorem copyWords_addresses (sp dst source destination : Val) (m : Mem) (n : Nat) :
    copyWords sp dst source destination m n = copyWords (sp + source) (dst + destination) 0 0 m n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copyWords, ih, BitVec.add_zero, BitVec.ofNat_eq_ofNat]

def outputRange {base : Val} (c : Caller base) (n : Nat) : Region := slice (callerOutput c.cpu) n 32

theorem outputRange_base {base : Val} (c : Caller base) (n : Nat) :
    (outputRange c n).base = c.cpu.regs.get .rsi + BitVec.ofNat 64 n := rfl

theorem outputRange_valid {base : Val} (c : Caller base) (n : Nat) (size : n + 32 ≤ 128) :
    (outputRange c n).Valid :=
  slice_valid c.outputValid size (by decide)

theorem outputRange_inside {base : Val} (c : Caller base) {n : Nat} (size : n + 32 ≤ 128)
    (p : Val) (hit : (outputRange c n).Contains p) : (callerOutput c.cpu).Contains p :=
  slice_inside c.outputValid size (by decide) p hit

theorem outputRange_localDisjoint {base : Val} (c : Caller base) {off n : Nat} (ls : (Slot.local off).Valid)
    (size : n + 32 ≤ 128) : ((Slot.local off).area c).Disjoint (outputRange c n) :=
  fun p found => c.stackOutput p ⟨Slot.contains c _ ls found.1,
    slice_inside c.outputValid size (by decide) p found.2⟩

theorem outputRange_apart {base : Val} (c : Caller base) (first second : Nat)
    (fits : second + 32 ≤ 128) (ordered : first + 32 ≤ second) :
    (outputRange c first).Disjoint (outputRange c second) :=
  disjointSlices c.outputValid (by omega : first + 32 ≤ 128) fits (by decide) (by decide) ordered

private theorem outputFrameWord {base : Val} (c : Caller base) (m : Mem) (off : Nat)
    (size : off + 32 ≤ 128) (values : Nat → Val) {p : Val} (aside : ¬(callerOutput c.cpu).Contains p) :
    (writeWords m (outputRange c off).base values 4).read p = m.read p := by
  exact writeWords_frame _ _ _ _ (outputRange_valid c off size) (by change 32 ≤ 32; decide) p
    (fun h => aside (slice_inside c.outputValid size (by decide) p h))

private theorem outputHoldField {base : Val} (c : Caller base) (s : Cpu) (src dst : Region)
    (fit : src.Valid) (dstFit : dst.Valid) (n : Nat) (bound : 8 * n ≤ dst.bytes)
    (src32 : src.bytes = 32) (apart : src.Disjoint dst) (values : Nat → Val) :
    fieldAt {s with mem := writeWords s.mem dst.base values n} src.base = fieldAt s src.base := by
  unfold fieldAt
  apply congrArg Words.bytes
  have shape : fieldRegion src.base = src := by cases src; simp_all only [fieldRegion]
  exact memoryWordsAgrees _ _ _ (shape.symm ▸ fit)
    (fun p hit => writeWords_frame _ _ _ _ dstFit bound _ (fun h => apart p ⟨shape ▸ hit, h⟩))

structure Coordinates {base : Val} (c : Caller base) (s out : Cpu) (events : List Event)
    (x y : Encoding) : Prop where
  path : NativePath base c.clipped s events out
  observed : PublicTrace c [.control .output] events
  count : events.length = 20
  place : Placement base c out
  pc : out.rip = base + 1009#64
  xBytes : fieldAt out (c.cpu.regs.get .rsi) = x
  yBytes : fieldAt out (c.cpu.regs.get .rsi + 32#64) = y
  zBytes : fieldAt out (c.cpu.regs.get .rsi + 64#64) = PointDecode.one
  xLocal : slotValue c out (.local 96) = x
  yLocal : slotValue c out (.local 0) = y
  bounded : EthLib.Base.ByteOrder.ofLE (slotValue c out (.literal exponentOffset)) < 2^255
  frame : ∀ p, ¬(callerOutput c.cpu).Contains p → out.mem.read p = s.mem.read p

attribute [local irreducible] Mem.readSize writeWords
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem writeCoordinates {base : Val} {c : Caller base} {s : Cpu} {x y : Encoding}
    (place : Placement base c s) (pc : s.rip = base + 907#64)
    (xBytes : slotValue c s (.local 96) = x) (yBytes : slotValue c s (.local 0) = y)
    (bounded : EthLib.Base.ByteOrder.ofLE (slotValue c s (.literal exponentOffset)) < 2^255) :
    ∃ out events, Coordinates c s out events x y := by
  let sourceX := (Slot.local 96).area c
  let sourceY := (Slot.local 0).area c
  let dstX := outputRange c 0
  let dstY := outputRange c 32
  let dstZ := outputRange c 64
  let xWords := fun i => s.mem.readSize .q (sourceX.base + BitVec.ofNat 64 (8 * i))
  let pushedX := writeWords s.mem dstX.base xWords 4
  let yWords := fun i => pushedX.readSize .q (sourceY.base + BitVec.ofNat 64 (8 * i))
  let pushedY := writeWords pushedX dstY.base yWords 4
  let final := writeWords pushedY dstZ.base (constants 1) 4
  have sizeX : sourceX.bytes = 32 := rfl
  have sizeY : sourceY.bytes = 32 := rfl
  have validX := Slot.extent c (.local 96) (by decide)
  have validY := Slot.extent c (.local 0) (by decide)
  have wX : (dstX : Region).Valid := outputRange_valid c 0 (by decide)
  have wY : (dstY : Region).Valid := outputRange_valid c 32 (by decide)
  have wZ : (dstZ : Region).Valid := outputRange_valid c 64 (by decide)
  have bytesX : copyWords (s.regs.get .rsp) (s.regs.get .rbx) 96 0 s.mem 4 = pushedX := by
    rw [copyWords_addresses]
    have source : s.regs.get .rsp + 96#64 = sourceX.base := (localAddress_eq place 96).symm
    have dest : s.regs.get .rbx + 0#64 = dstX.base := congrArg (· + 0#64) place.output
    change copyWords (s.regs.get .rsp + 96#64) (s.regs.get .rbx + 0#64) 0 0 s.mem 4 = pushedX
    rw [source, dest]
    exact copyWords_eq 4 validX wX (by change 32 ≤ 32; decide) (by change 32 ≤ 32; decide) (outputRange_localDisjoint c (by decide) (by decide))
  have bytesY : copyWords (s.regs.get .rsp) (s.regs.get .rbx) 0 32 pushedX 4 = pushedY := by
    rw [copyWords_addresses]
    have source : s.regs.get .rsp + 0#64 = sourceY.base := (localAddress_eq place 0).symm
    have dest : s.regs.get .rbx + 32#64 = dstY.base := congrArg (· + 32#64) place.output
    change copyWords (s.regs.get .rsp + 0#64) (s.regs.get .rbx + 32#64) 0 0 pushedX 4 = pushedY
    rw [source, dest]
    exact copyWords_eq 4 validY wY (by change 32 ≤ 32; decide) (by change 32 ≤ 32; decide) (outputRange_localDisjoint c (by decide) (by decide))
  obtain ⟨nextPC, mem, live, stack, output, _, _⟩ := outputCoordinates_effect s place.live
  let out := run outputCoordinates s
  have frameMem : out.mem = final := by
    rw [show out.mem = _ from mem, outputMemory, bytesX, bytesY, place.output]
    rfl
  obtain ⟨seen, ran, count, observed⟩ := ControlFragment.runBody .output (by decide) place pc live
  have finishPC : out.rip = base + 1009#64 := by rw [show out.rip = _ from nextPC, pc, BitVec.add_assoc]; rfl
  have same (p : Val) (outside : ¬(callerOutput c.cpu).Contains p) : out.mem.read p = s.mem.read p := by
    rw [frameMem]
    exact (outputFrameWord c pushedY 64 (by decide) _ outside).trans
      ((outputFrameWord c pushedX 32 (by decide) _ outside).trans (outputFrameWord c s.mem 0 (by decide) _ outside))
  have holdSlot (slot : Slot) (valid : slot.Valid) (read : slot.Readable = true) :
      slotValue c out slot = slotValue c s slot := by
    unfold slotValue fieldAt
    apply congrArg Words.bytes
    apply memoryWordsAgrees _ _ _ ((slot.field c).symm ▸ slot.extent c valid)
    intro p hit
    apply same p
    intro dst
    have there := slot.contains c valid (slot.field c ▸ hit)
    cases slot with
    | «local» off => exact c.stackOutput p ⟨there, dst⟩
    | literal off => exact c.outputSeparate p dst (.inl there)
    | result => exact Bool.noConfusion read
  have coordsX :
      fieldAt {s with mem := pushedX} dstX.base = x := by
    have w := writeWords_field s.mem dstX xWords wX rfl s
    unfold fieldAt at *
    rw [w]
    have bytes : (⟨xWords 0, xWords 1, xWords 2, xWords 3⟩ : Words) = memoryWords s sourceX.base := by
      simp only [xWords, memoryWords, Nat.mul_zero, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    rw [bytes]
    exact xBytes
  have coordsY : fieldAt {s with mem := pushedY} dstY.base = y := by
    have w := writeWords_field pushedX dstY yWords wY rfl s
    unfold fieldAt
    rw [w]
    have hold := outputHoldField c s sourceY dstX validY wX 4 (by change 32 ≤ 32; decide) sizeY
      (outputRange_localDisjoint c (by decide) (by decide)) xWords
    have bytes : (⟨yWords 0, yWords 1, yWords 2, yWords 3⟩ : Words) =
        memoryWords {s with mem := pushedX} sourceY.base := by
      simp only [yWords, memoryWords, Nat.mul_zero, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    rw [bytes]
    exact hold.trans yBytes
  have coordsZ : fieldAt {s with mem := final} dstZ.base = PointDecode.one := by
    have w := writeWords_field pushedY dstZ (constants 1) wZ rfl s
    unfold fieldAt
    rw [w]
    decide +kernel
  have xStay := (outputHoldField c {s with mem := pushedY} dstX dstZ wX wZ 4 (by change 32 ≤ 32; decide) rfl
      (outputRange_apart c 0 64 (by decide) (by decide)) (constants 1)).trans
    ((outputHoldField c {s with mem := pushedX} dstX dstY wX wY 4 (by change 32 ≤ 32; decide) rfl
      (outputRange_apart c 0 32 (by decide) (by decide)) yWords).trans coordsX)
  have yStay := (outputHoldField c {s with mem := pushedY} dstY dstZ wY wZ 4 (by change 32 ≤ 32; decide) rfl
      (outputRange_apart c 32 64 (by decide) (by decide)) (constants 1)).trans coordsY
  have transfer (p : Val) : fieldAt out p = fieldAt {s with mem := final} p := by
    unfold fieldAt memoryWords
    rw [frameMem]
  refine ⟨out, seen, ⟨ran, .single (.controlObserved .output place pc live observed), count, place.follow ran stack output live, finishPC, ?_, ?_, ?_,
    (holdSlot (.local 96) (by decide) rfl).trans xBytes,
    (holdSlot (.local 0) (by decide) rfl).trans yBytes, ?_, same⟩⟩
  · rw [transfer, ← show dstX.base = c.cpu.regs.get .rsi by simp [dstX, outputRange_base]]
    exact xStay
  · exact (transfer _).trans yStay
  · exact (transfer _).trans coordsZ
  · exact Eq.mpr (congrArg (fun e => EthLib.Base.ByteOrder.ofLE e < 2^255)
      (holdSlot (.literal exponentOffset) (by decide) rfl)) bounded

end Crypto.Ed25519.PointDecode.X86_64

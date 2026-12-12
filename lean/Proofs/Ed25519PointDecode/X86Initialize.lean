import Proofs.Ed25519PointDecode.X86Original

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open Crypto.Ed25519.Freeze (clearTop)
open Crypto.X25519.Add (ofLE_words)
open EthLib.Base.ByteOrder (ofLE toLE)
open PointEncode (Encoding)

def inputWords (s : Cpu) (i : Nat) : Val :=
  let p := s.regs.get .rdi
  if i = 0 then s.mem.readSize .q p
  else if i = 1 then s.mem.readSize .q (p + 8#64)
  else if i = 2 then s.mem.readSize .q (p + 16#64)
  else clearTop (s.mem.readSize .q (p + 24#64))

attribute [local irreducible] X86.run Mem.writeSize in
private theorem writeOrdinate_words (s : Cpu) (live : s.ms = none) :
    (run writeOrdinate s).mem = writeWords s.mem (s.regs.get .rsp)
      (fun i => if i = 0 then s.regs.get .r8 else if i = 1 then s.regs.get .r9
        else if i = 2 then s.regs.get .r10 else s.regs.get .r11) 4 :=
  by
    rw [(writeOrdinate_effect s live).2.2.2]
    simp only [writeWords, Nat.reduceMul, BitVec.ofNat_eq_ofNat, Nat.reduceEqDiff, BitVec.add_zero, if_true, if_false]

attribute [local irreducible] X86.run Mem.readSize writeWords in
private theorem preparedWords (s : Cpu) (live : s.ms = none) :
    (preparedInput s).mem = writeWords s.mem (s.regs.get .rsp) (inputWords s) 4 := by
  obtain ⟨_, spRead, _, aRead, bRead, kRead, dRead, memRead, readLive⟩ := readInput_effect s live
  obtain ⟨_, spSign, _, aSign, bSign, kSign, dSign, _, memSign, signLive⟩ := separateSign_effect _ readLive
  let u := run separateSign (run readInput s)
  have shape := writeOrdinate_words u signLive
  unfold preparedInput
  change (run writeOrdinate u).mem = _
  rw [shape, show u.mem = _ from memSign.trans memRead, show u.regs.get .rsp = _ from spSign.trans spRead]
  have readA : u.regs.get .r8 = _ := aSign.trans aRead
  have readB : u.regs.get .r9 = _ := bSign.trans bRead
  have readK : u.regs.get .r10 = _ := kSign.trans kRead
  have readD : u.regs.get .r11 = _ := dSign.trans (congrArg clearTop dRead)
  rw [readA, readB, readK, readD]
  rfl

attribute [local irreducible] X86.run Mem.readSize writeWords in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem readyOrdinate {base : Val} (c : Caller base) :
    slotValue c (readyState c.cpu) (.local 0) = originalOrdinate c.cpu := by
  let s := savedFrame c.cpu
  let a := s.mem.readSize .q (s.regs.get .rdi)
  let b := s.mem.readSize .q (s.regs.get .rdi + 8#64)
  let k := s.mem.readSize .q (s.regs.get .rdi + 16#64)
  let d := s.mem.readSize .q (s.regs.get .rdi + 24#64)
  let word := inputWords s
  let r := Slot.area c (.local 0)
  have slive := (savedFrame_shape c.cpu c.live).2.1
  have sSP : s.regs.get .rsp = r.base := by
    rw [(savedFrame_shape c.cpu c.live).2.2.1, Regs.get_set_same]
    obtain ⟨_, pre⟩ := c.ready
    have equal := localAddress_eq pre.placement 0
    simpa only [pre.placement.stack, frameBase_isFrame, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using equal.symm
  have actual : (readyState c.cpu).mem = writeWords s.mem r.base word 4 := by
    rw [show (readyState c.cpu).mem = (preparedInput s).mem from c.rangeEffect.2.2.1,
      preparedWords s slive, sSP]
  have value := writeWords_field s.mem r word (Slot.extent c (.local 0) (by decide)) rfl (readyState c.cpu)
  apply RISCV64.exactFieldBytes
  have raw := savedFrame_integer c.cpu c.live c.frameValid c.inputValid c.frameInput
  have masked : clearTop d = (d <<< 1) >>> 1 := by unfold clearTop; bv_kernel
  have low := (split_top a b k d).2
  change ofLE (fieldAt (readyState c.cpu) r.base) = _
  have same : Crypto.X25519.Add.X86_64.memoryWords (readyState c.cpu) r.base =
      Crypto.X25519.Add.X86_64.memoryWords {readyState c.cpu with mem := writeWords s.mem r.base word 4} r.base :=
    congrArg (fun m => Crypto.X25519.Add.X86_64.memoryWords {readyState c.cpu with mem := m} r.base) actual
  have bytes := congrArg Crypto.X25519.Add.Words.bytes (same.trans value)
  rw [show fieldAt (readyState c.cpu) r.base = _ from bytes, ofLE_words]
  change assemble a.toNat b.toNat k.toNat (clearTop d).toNat = ofLE (toLE 32 (canonicalInteger c.cpu % 2^255))
  rw [masked, ← low]
  change canonicalInteger s % 2^255 = _
  rw [raw]
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt (canonicalInteger c.cpu) (by decide : 0 < 2^255); omega)).symm



def initState (s : Cpu) : Cpu := run initializeConstants s

structure Initialized {base : Val} (c : Caller base) (s : Cpu) (events : List Event) : Prop where
  path : NativePath base c.clipped s events (initState s)
  observed : PublicTrace c [.control .init] events
  count : events.length = 8
  state : PrefixState c (initState s) (slotValue c (initState s)) 0
  values : InitialValues (slotValue c (initState s)) (originalOrdinate c.cpu)
  regs : (initState s).regs = s.regs
  frame : ∀ p, ¬(storage c.cpu).Contains p → (initState s).mem.read p = s.mem.read p
  kept : ∀ p, ¬(workSlice c 0 592).Contains p → (initState s).mem.read p = s.mem.read p

open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)

attribute [local irreducible] Mem.readSize writeWords in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3600000 in
theorem Caller.initialize {base : Val} (c : Caller base) {front : List Event}
    (pre : Ready c front) (pc : (readyState c.cpu).rip = base + 96#64)
    (literal : ∀ off, (Slot.literal off).Valid → slotValue c c.cpu (.literal off) = literalValue off) :
    ∃ events, Initialized c (readyState c.cpu) events := by
  let s := readyState c.cpu
  let t := initState s
  let zr := Slot.area c (.local 288)
  let on := Slot.area c (.local 320)
  let m0 := writeWords s.mem zr.base (constants 0) 4
  let m1 := writeWords m0 on.base (constants 1) 4
  have zvalid := Slot.extent c (.local 288) (by decide)
  have ovalid := Slot.extent c (.local 320) (by decide)
  obtain ⟨atPC, stored, regs, live⟩ := initializeConstants_effect s pre.placement.live
  have finish : t.rip = base + BitVec.ofNat 64 (prefixPC 0) := by
    rw [show t.rip = _ from atPC, show s.rip = _ from pc, BitVec.add_assoc]; rfl
  have shape : t.mem = m1 := by
    rw [show t.mem = _ from stored, initializedMemory]
    change writeWords (writeWords s.mem (s.regs.get .rsp + 288#64) (constants 0) 4)
      (s.regs.get .rsp + 320#64) (constants 1) 4 = _
    rw [← localAddress_eq pre.placement 288, ← localAddress_eq pre.placement 320]
  obtain ⟨events, path, count, observed⟩ := ControlFragment.runBody .init (by decide) pre.placement pc live
  have preserve (p : Val) (z : ¬zr.Contains p) (o : ¬on.Contains p) : t.mem.read p = s.mem.read p := by
    rw [shape]
    exact (writeWords_frame m0 on _ 4 ovalid (by change 32 ≤ 32; decide) p o).trans
      (writeWords_frame s.mem zr _ 4 zvalid (by change 32 ≤ 32; decide) p z)
  have keepStorage (p : Val) (h : ¬(storage c.cpu).Contains p) :
      t.mem.read p = s.mem.read p :=
    preserve p (fun h' => h (Slot.contains c (.local 288) (by decide) h'))
      (fun h' => h (Slot.contains c (.local 320) (by decide) h'))
  have keepWork (p : Val) (h : ¬(workSlice c 0 592).Contains p) :
      t.mem.read p = s.mem.read p := by
    have work := slice_valid c.storageValid (by decide : 0 + 592 ≤ 648) (by decide : 0 < 592)
    exact preserve p
      (fun hit => h (slice_inside work (by decide : 528 + 32 ≤ 592) (by decide) p (by simpa [zr, Slot.area, workSlice, slice] using hit)))
      (fun hit => h (slice_inside work (by decide : 560 + 32 ≤ 592) (by decide) p (by simpa [on, Slot.area, workSlice, slice] using hit)))
  have preserveSlot (slot : Slot) (fit : slot.Valid) (read : slot.Readable = true)
      (z : .local 288 ≠ slot) (o : .local 320 ≠ slot) : slotValue c t slot = slotValue c s slot := by
    unfold slotValue fieldAt
    apply congrArg Words.bytes
    apply memoryWordsAgrees _ _ _ ((slot.field c).symm ▸ slot.extent c fit)
    intro p hit
    exact preserve p (fun h => Slot.apart c (by decide) fit rfl read z p ⟨h, slot.field c ▸ hit⟩)
      (fun h => Slot.apart c (by decide) fit rfl read o p ⟨h, slot.field c ▸ hit⟩)
  have values : InitialValues (slotValue c t) (originalOrdinate c.cpu) := by
    constructor
    intro x known
    cases known with
    | ordinate => exact (preserveSlot _ (by decide) rfl (by decide) (by decide)).trans (readyOrdinate c)
    | zero =>
      have w := writeWords_field s.mem zr (constants 0) zvalid rfl s
      have keep : memoryWords t zr.base = memoryWords {s with mem := m0} zr.base := by
        apply memoryWordsAgrees _ _ _ (((Slot.local 288).field c).symm ▸ zvalid)
        intro p hit
        rw [shape]
        exact writeWords_frame m0 on _ 4 ovalid (by change 32 ≤ 32; decide) p (fun h =>
          Slot.apart c (by decide) (by decide) rfl rfl
            (show Slot.local 320 ≠ .local 288 by decide) p ⟨h, (Slot.local 288).field c ▸ hit⟩)
      unfold slotValue fieldAt
      change (memoryWords t zr.base).bytes = _
      rw [keep, w]
      change (⟨constants 0 0, constants 0 1, constants 0 2, constants 0 3⟩ : Words).bytes = PointDecode.zero
      decide +kernel
    | one =>
      have w := writeWords_field m0 on (constants 1) ovalid rfl s
      unfold slotValue fieldAt
      change (memoryWords t on.base).bytes = _
      have keep : memoryWords t on.base = memoryWords {s with mem := m1} on.base := by
        unfold memoryWords
        rw [shape]
      rw [keep, w]
      change (⟨constants 1 0, constants 1 1, constants 1 2, constants 1 3⟩ : Words).bytes = PointDecode.one
      decide +kernel
    | literal off valid =>
      refine (preserveSlot _ valid rfl (by intro eq; cases eq) (by intro eq; cases eq)).trans ((?_: slotValue c s (.literal off) = _).trans (literal off valid))
      unfold slotValue fieldAt
      apply congrArg Words.bytes
      apply memoryWordsAgrees _ _ _ (((Slot.literal off).field c).symm ▸ Slot.extent c (.literal off) valid)
      intro p hit
      apply pre.memory
      intro stack
      have held := Slot.contains c (.literal off) valid ((Slot.literal off).field c ▸ hit)
      exact c.stackSeparate p stack (.inl held)
  have placed : Placement base c t := pre.placement.follow path
    (congrArg (·.get .rsp) regs)
    (congrArg (·.get .rbx) regs) live
  exact ⟨events, ⟨path, .single (.controlObserved .init pre.placement pc live observed), count, ⟨placed, finish, fun _ _ _ => rfl⟩, values, regs, keepStorage, keepWork⟩⟩

end Crypto.Ed25519.PointDecode.X86_64

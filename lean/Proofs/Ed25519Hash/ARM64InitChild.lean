import Proofs.Ed25519Hash.ARM64Descriptor
import Proofs.Ed25519Hash.ARM64OpeningTiming
import Proofs.Ed25519Hash.ReferenceBridge
import Proofs.SHA512.ARM64InitEqual
import Proofs.SHA512Update.ARM64StreamState

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.SHA512.ARM64 (Invocation initImage buffer pool outputWord Operands armRun arm_effect arm_frame)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)
open Crypto.HMACSHA256 (EncodedByteList stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (fragment_replay)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)

private theorem init_operands {base : Address} (c : Invocation base) : Operands c.cpu := by
  let written := Crypto.SHA512.ARM64.writtenRegion c.cpu
  have writtenBase : written.base = buffer c.cpu := by
    simp [written, Crypto.SHA512.ARM64.writtenRegion, Crypto.SHA512.ARM64.stateRegion, Crypto.HMACSHA256.regionSlice]
  have valid : written.Valid := regionSlice_valid _ 0 72 c.stateExtent (by change 0 + 72 ≤ 200; decide)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact caller_region_read _ _ c.ivExtent c.ivReadable _ _ (by change 8 * i + 8 ≤ 64; omega)
  · intro i hi
    simpa only [writtenBase] using caller_region_write _ written valid c.writable (8 * i) 8
      (by change 8 * i + 8 ≤ 72; omega)
  · intro i hi j
    let p := pool c.cpu + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
    have iv : (Crypto.SHA512.ARM64.ivRegion c.cpu).Contains p := by
      unfold p
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.ivExtent _ (by change 8 * i + j.val < 64; have := j.isLt; omega)
    change written.bytes ≤ (p - buffer c.cpu).toNat
    rw [← writtenBase]
    apply caller_outside_delta written valid p
    intro hit
    apply c.stateIV p ⟨?_, iv⟩
    exact Crypto.HMACSHA256.regionSlice_inside _ _ _ c.stateExtent (by decide : 0 + 72 ≤ 200) p hit

private def ivBytes : Vector UInt8 64 := Vector.ofFn fun i => Crypto.SHA512.ARM64IV[i.val]!

private theorem initial_decoded : Crypto.Reference.SHA512Blocks.readState ivBytes =
    Crypto.Reference.SHA512Block.initial := by decide +kernel

private theorem init_state {base : Address} (c : Invocation base) :
    StateMatches (armRun c.cpu).mem (buffer c.cpu) initial := by
  have effect := arm_effect c.cpu (init_operands c)
  have count : (armRun c.cpu).mem.read64 (buffer c.cpu + 64#64) = 0#64 := by
    rw [effect.1]
    exact writeWords_word _ _ _ 9 8 (by decide) (by decide)
  have bytes : Crypto.ChaCha20.readBytes (armRun c.cpu).mem (buffer c.cpu) 64 = ivBytes := by
    apply Vector.ext
    intro i hi
    let index : Fin 8 := ⟨i / 8, by omega⟩
    let byte : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
    have place : 8 * index.val + byte.val = i := Nat.div_add_mod _ _
    have bounded : 8 * index.val + byte.val < 64 := place.symm ▸ hi
    have address : buffer c.cpu + BitVec.ofNat 64 i =
        buffer c.cpu + BitVec.ofNat 64 (8 * index.val) + BitVec.ofNat 64 byte.val := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, place]
    simp only [Crypto.ChaCha20.readBytes, ivBytes, Vector.getElem_ofFn]
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_ofBitVec, address, effect.1, writeWords_byte _ _ _ _ _ byte (by have := index.isLt; omega) (by decide)]
    have iv := Crypto.SHA512.read_iv _ _ c.ivBytes index
    change (outputWord c.cpu index.val).extractLsb' (8 * byte.val) 8 = _
    simp only [outputWord, if_pos index.isLt]
    change (c.cpu.mem.read64 (pool c.cpu + BitVec.ofNat 64 (8 * index.val))).extractLsb' _ _ = _
    rw [iv, ← (Crypto.SHA512.pools_ethlib index).1, Crypto.SHA512.iv_words, Crypto.SHA512.iv_word_bytes, place]
  refine ⟨?_, count, ?_⟩
  · change Crypto.Reference.SHA512Blocks.readState (Crypto.ChaCha20.readBytes (armRun c.cpu).mem (buffer c.cpu) 64) = _
    rw [bytes, initial_decoded]
    rfl
  · unfold readInput
    simp [count, initial]

theorem initChild {base : Address} (c : Invocation base) :
    ∃ events, LinkedReplay c.cpu events (armRun c.cpu) ∧ events.length = 12 ∧
      StateMatches (armRun c.cpu).mem (buffer c.cpu) initial ∧
      (armRun c.cpu).pc = c.cpu.readReg64 .lr ∧
      (armRun c.cpu).sp = c.cpu.sp ∧
      (armRun c.cpu).status = .Running ∧
      (armRun c.cpu).readReg64 .x19 = c.cpu.readReg64 .x19 ∧
      (armRun c.cpu).readReg64 .x20 = c.cpu.readReg64 .x20 ∧ Unspilled c.cpu (armRun c.cpu) := by
  have effect := arm_effect c.cpu (init_operands c)
  have check := Crypto.SHA512.arm64_decode
  obtain ⟨events, replay⟩ := fragment_replay check (by simpa using c.pc) c.code (effect.2.2.2.2.trans c.live)
  have forms : Crypto.SHA512.ARM64Ops.all linkedInstruction = true := by decide +kernel
  have regs := arm_frame c.cpu
  exact ⟨events, LinkedReplay.from replay forms, replay.event_count.trans rfl, init_state c,
    effect.2.2.1, effect.2.2.2.1, effect.2.2.2.2.trans c.live,
    regs.regs _ (by decide +kernel), regs.regs _ (by decide +kernel), nativeFrame_unspilled regs⟩

abbrev initBase (profile : LinkProfile) (base : Address) := base + shaBaseOffset profile + 112#64
def shaRegion (profile : LinkProfile) (base : Address) : Region := ⟨base + shaBaseOffset profile, 2352⟩

structure InitLinkMemory (profile : LinkProfile) (base : Address) (s : State) : Prop where
  valid : (shaRegion profile base).Valid
  separate : (openingFrame s).Disjoint (shaRegion profile base)
  baseAligned : base.toNat % 4 = 0
  readIV : ∀ p, (regionSlice (shaRegion profile base) 2280 64).Contains p → s.mem.canRead p 1 = true
  ivBytes : ∀ i : Fin 64, s.mem.read8 ((shaRegion profile base).base + 2280#64 + BitVec.ofNat 64 i.val) =
    Crypto.SHA512.ARM64IV[i.val]!.toBitVec
  initCode : (initImage (initBase profile base)).CodeLoaded s.mem

private theorem init_valid_slice {profile : LinkProfile} {base : Address} {s : State} (h : InitLinkMemory profile base s)
    (off len : Nat) (fit : off + len ≤ 2352) : (regionSlice (shaRegion profile base) off len).Valid :=
  regionSlice_valid _ _ _ h.valid fit

private theorem masked_aligned (p : BitVec 64) (h : p &&& 15#64 = 0#64) : p.toNat % 8 = 0 := by
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at eq
  change p.toNat % 16 = 0 at eq
  omega

private theorem linkAligned (base : Address) (h : base.toNat % 4 = 0) : (base + 72#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]
  change ((base.toNat + 72) % 2 ^ 64) % 4 = 0
  rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, h]

set_option maxRecDepth 8000 in
noncomputable def admitInit (profile : LinkProfile) (base : Address) (s : State) (words : Nat)
    (m : OpeningMemory s words) (sha : InitLinkMemory profile base s)
    {events : List Crypto.ARM64.Imported.InstructionObservation}
    (path : LinkedReplay s events (initEntry profile s words))
    (view : InitEntryView profile base s (initEntry profile s words)) : Invocation (initBase profile base) := by
  let child := initEntry profile s words
  let frame := openingFrame s
  let image := shaRegion profile base
  have frameValid : frame.Valid := stackRegion_valid _ _ m.space
  have ctx : Crypto.SHA512.ARM64.stateRegion child = regionSlice frame 752 200 := by
    change (⟨child.readReg64 .x0, 200⟩ : Region) = _
    rw [view.context, view.sp]
    exact (Crypto.HMACSHA256.stackRegion_slice s.sp 1088 752 200 (by decide)).symm
  have written : Crypto.SHA512.ARM64.writtenRegion child = regionSlice frame 752 72 := by
    rw [Crypto.SHA512.ARM64.writtenRegion, ctx]
    change (⟨(frame.base + 752#64) + 0#64, 72⟩ : Region) = ⟨frame.base + 752#64, 72⟩
    rw [BitVec.add_zero]
  have iv : Crypto.SHA512.ARM64.ivRegion child = regionSlice image 2280 64 := by
    change (⟨child.pc + 0x878#64, 64⟩ : Region) = _
    rw [view.pc]
    change (⟨base + shaBaseOffset profile + 112#64 + 0x878#64, 64⟩ : Region) =
      ⟨base + shaBaseOffset profile + 2280#64, 64⟩
    rw [BitVec.add_assoc]
    rfl
  have text : Crypto.SHA512.ARM64.imageRegion (initBase profile base) = regionSlice image 112 48 := rfl
  have aligned : child.sp &&& 15#64 = 0#64 := by
    rw [view.sp]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 336 (by have := m.space; omega) (by decide) m.aligned
  refine ⟨child, view.pc, path.keepsCode sha.initCode, view.live, beq_iff_eq.mpr aligned,
    by change (child.readReg64 .x0).toNat % 8 = 0; rw [view.context]; exact masked_aligned _ aligned,
    by rw [view.lr]; exact linkAligned _ sha.baseAligned,
    ctx.symm ▸ regionSlice_valid _ _ _ frameValid (by decide : 752 + 200 ≤ 1088),
    text.symm ▸ init_valid_slice sha 112 48 (by decide), iv.symm ▸ init_valid_slice sha 2280 64 (by decide),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p both
    exact sha.separate p
      ⟨regionSlice_inside _ _ _ frameValid (by decide : 752 + 200 ≤ 1088) p (ctx ▸ both.1),
        regionSlice_inside _ _ _ sha.valid (by decide : 112 + 48 ≤ 2352) p (text ▸ both.2)⟩
  · intro p both
    exact sha.separate p
      ⟨regionSlice_inside _ _ _ frameValid (by decide : 752 + 200 ≤ 1088) p (ctx ▸ both.1),
        regionSlice_inside _ _ _ sha.valid (by decide : 2280 + 64 ≤ 2352) p (iv ▸ both.2)⟩
  · intro p hit
    exact path.keepsWritable p 1 (m.frameWrite p
      (regionSlice_inside _ _ _ frameValid (by decide : 752 + 72 ≤ 1088) p (written ▸ hit)))
  · intro p hit
    exact path.keepsReadable p 1 (sha.readIV p (iv ▸ hit))
  · intro i
    let p := image.base + 2280#64 + BitVec.ofNat 64 i.val
    have present : image.Contains p := by
      change image.Contains (image.base + 2280#64 + BitVec.ofNat 64 i.val)
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2280 = 2280#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ sha.valid _ (by change 2280 + i.val < 2352; have := i.isLt; omega)
    have same := copied_outside s words m p (fun hit => sha.separate p ⟨hit, present⟩)
    have poolAddress : pool child = image.base + 2280#64 := congrArg Region.base iv
    rw [poolAddress]
    change child.mem.read8 p = _
    rw [show child.mem = (copied s words).mem from initEntryMem profile s words]
    exact (Crypto.ARM64.Imported.read8_of_cell p same).trans (sha.ivBytes i)

theorem initFrame {base : Address} (c : Invocation base) (p : Address)
    (outside : ¬(Crypto.SHA512.ARM64.writtenRegion c.cpu).Contains p) :
    (armRun c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(arm_effect c.cpu (init_operands c)).1]
  apply writeWords_outside
  have bounded := regionSlice_valid _ 0 72 c.stateExtent (by change 0 + 72 ≤ 200; decide)
  have apart := caller_outside_delta (Crypto.SHA512.ARM64.writtenRegion c.cpu) bounded p outside
  simpa [Crypto.SHA512.ARM64.writtenRegion, Crypto.SHA512.ARM64.stateRegion, regionSlice] using apart

theorem openingThroughInit (profile : LinkProfile) (base : Address) (s : State) (words : Nat)
    (m : OpeningMemory s words) (sha : InitLinkMemory profile base s)
    (pc : s.pc = base) (loaded : (linkedProgram profile base).CodeLoaded s.mem) (live : s.status = .Running) :
    let child := initEntry profile s words
    let out := armRun child
    ∃ events, LinkedReplay s events out ∧ events.length = 26 + 4 * words ∧
      StateMatches out.mem out.sp initial ∧ out.pc = base + 72#64 ∧ out.sp = s.sp - 336#64 ∧
      out.readReg64 .x19 = s.readReg64 .x3 ∧ out.readReg64 .x20 = s.readReg64 .x2 ∧ out.status = .Running ∧ Unspilled s out ∧
      (∀ p, ¬(openingFrame s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      (∀ p, (savedExtent s).Contains p → out.mem.cells p = (savedMemory s).cells p) ∧
      (∀ bytes : ByteArray, bytes.size = 8 * words →
        (∀ i : Fin bytes.size, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = bytes[i.val]!.toBitVec) →
        EncodedByteList out.mem (descriptorAddress s) (prefixDescriptor bytes)) := by
  obtain ⟨openingEvents, ready, view, count⟩ := opening profile base s words (m.grants s words) pc loaded live
  let c := admitInit profile base s words m sha ready view
  obtain ⟨events, run, elapsed, state, back, sp, running, x19, x20, regs⟩ := initChild c
  change StateMatches (armRun (initEntry profile s words)).mem (buffer (initEntry profile s words)) initial at state
  rw [show buffer (initEntry profile s words) = (initEntry profile s words).sp from view.context,
      ← show (armRun (initEntry profile s words)).sp = (initEntry profile s words).sp from sp] at state
  have valid := stackRegion_valid _ _ m.space
  have written : Crypto.SHA512.ARM64.writtenRegion c.cpu = regionSlice (openingFrame s) 752 72 := by
    change (⟨(initEntry profile s words).readReg64 .x0 + 0#64, 72⟩ : Region) = _
    rw [view.context, view.sp, BitVec.add_zero]
    exact (Crypto.HMACSHA256.stackRegion_slice s.sp 1088 752 72 (by decide)).symm
  refine ⟨openingEvents ++ events, ready.append run,
    by rw [List.length_append, count, elapsed]; omega,
    state, back.trans view.lr, sp.trans view.sp, x19.trans view.digest, x20.trans view.message, running, view.unspilled.trans regs, ?_, ?_, ?_⟩
  · intro p outside
    have same := initFrame c p (fun hit => outside
      (regionSlice_inside _ _ _ valid (by decide : 752 + 72 ≤ 1088) p (written ▸ hit)))
    change _ = (initEntry profile s words).mem.cells p at same
    rw [initEntryMem] at same
    exact same.trans (copied_outside s words m p outside)
  · intro p saved
    have same := initFrame c p (fun hit =>
      regionSlices_disjoint _ 752 72 1056 32 valid (by decide) (by decide : 1056 + 32 ≤ 1088) p ⟨written ▸ hit, saved⟩)
    change _ = (initEntry profile s words).mem.cells p at same
    rw [initEntryMem] at same
    exact same.trans (copied_saved s words m p saved)
  · intro bytes width payload
    have encoded := copied_descriptor s words m bytes width payload
    have dr : (⟨descriptorAddress s, 88⟩ : Region) = regionSlice (openingFrame s) 960 88 := by
      change (⟨s.sp - 336#64 + 208#64, 88⟩ : Region) = ⟨s.sp - 1088#64 + 960#64, 88⟩
      exact congrArg (fun a => (⟨a, 88⟩ : Region)) (by bv_omega)
    have dValid : (⟨descriptorAddress s, 88⟩ : Region).Valid :=
      dr.symm ▸ regionSlice_valid _ _ _ valid (by decide : 960 + 88 ≤ 1088)
    have layout : (prefixDescriptor bytes).WellFormed := by
      apply prefixDescriptor_layout
      rcases m.length with h | h
      · exact .inl (width.trans (by rw [h]))
      · exact .inr (width.trans (by rw [h]))
    apply encoded.preserved layout (extent := 88) (by change 88 ≤ 88; decide) dValid
    intro p hit
    have same := initFrame c p (fun write =>
      regionSlices_disjoint _ 752 72 960 88 valid (by decide) (by decide : 960 + 88 ≤ 1088) p ⟨written ▸ write, dr ▸ hit⟩)
    change _ = (initEntry profile s words).mem.cells p at same
    rwa [initEntryMem] at same

open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public_after_transfer)
open Crypto.ARM64.Imported (InstructionObservation)

theorem initChild_matched {base : Address} (a b : Invocation base)
    (same : PublicRegisters [0#5, 30#5] a.cpu b.cpu) :
    ∃ events, LinkedReplay a.cpu events (armRun a.cpu) ∧ LinkedReplay b.cpu events (armRun b.cpu) ∧
      events.length = 12 := by
  have fa := arm_effect a.cpu (init_operands a)
  have fb := arm_effect b.cpu (init_operands b)
  obtain ⟨events, x⟩ := fragment_replay Crypto.SHA512.arm64_decode (by simpa using a.pc) a.code
    (fa.2.2.2.2.trans a.live)
  obtain ⟨_, y⟩ := fragment_replay Crypto.SHA512.arm64_decode (by simpa using b.pc) b.code
    (fb.2.2.2.2.trans b.live)
  have count := x.event_count.trans (show Crypto.SHA512.ARM64Ops.length = 12 from rfl)
  have forms : Crypto.SHA512.ARM64Ops.all linkedInstruction = true := by decide +kernel
  have linkedX := LinkedReplay.from x forms
  have linkedY := LinkedReplay.from y forms
  have shape : Crypto.SHA512.ARM64Ops = (.adr false .x9 0x878#64) :: Crypto.SHA512.ARM64Ops.drop 1 := by
    unfold Crypto.SHA512.ARM64Ops
    rfl
  rw [shape] at x y
  have agree := (replay_public_after_transfer (outputs := [0#5, 9#5, 30#5])
    x y same (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  exact ⟨events, linkedX, agree.symm ▸ linkedY, count⟩

theorem openingThroughInit_matched {profile base s t words}
    (a : OpeningMemory s words) (b : OpeningMemory t words)
    (shaA : InitLinkMemory profile base s) (shaB : InitLinkMemory profile base t)
    (pcA : s.pc = base) (pcB : t.pc = base)
    (codeA : (linkedProgram profile base).CodeLoaded s.mem) (codeB : (linkedProgram profile base).CodeLoaded t.mem)
    (liveA : s.status = .Running) (liveB : t.status = .Running)
    (stack : s.sp = t.sp) (prefixPtr : s.readReg64 .x0 = t.readReg64 .x0)
    (lengthPtr : s.readReg64 .x1 = t.readReg64 .x1) :
    ∃ events, LinkedReplay s events (armRun (initEntry profile s words)) ∧
      LinkedReplay t events (armRun (initEntry profile t words)) ∧ events.length = 26 + 4 * words := by
  obtain ⟨front, x, y, frontCost⟩ := opening_matched (a.grants s words) (b.grants t words)
    pcA pcB codeA codeB liveA liveB stack prefixPtr lengthPtr
  obtain ⟨_, _, vx, _⟩ := opening profile base s words (a.grants s words) pcA codeA liveA
  obtain ⟨_, _, vy, _⟩ := opening profile base t words (b.grants t words) pcB codeB liveB
  let ca := admitInit profile base s words a shaA x vx
  let cb := admitInit profile base t words b shaB y vy
  have stackChild := vx.sp.trans ((congrArg (· - 336#64) stack).trans vy.sp.symm)
  have args : PublicRegisters [0#5, 30#5] ca.cpu cb.cpu := by
    refine ⟨vx.pc.trans vy.pc.symm, stackChild, ?_⟩
    intro r member
    simp at member
    rcases member with rfl | rfl
    · exact vx.context.trans (stackChild.trans vy.context.symm)
    · exact vx.lr.trans vy.lr.symm
  obtain ⟨events, fx, fy, cost⟩ := initChild_matched ca cb args
  exact ⟨front ++ events, x.append fx, y.append fy, by rw [List.length_append, frontCost, cost]; omega⟩

end Crypto.Ed25519.Hash.ARM64

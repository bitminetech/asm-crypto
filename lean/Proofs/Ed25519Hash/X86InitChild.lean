import Proofs.Ed25519Hash.X86Descriptor
import Proofs.Ed25519Hash.ReferenceBridge
import Proofs.SHA512.X86InitEqual
import Proofs.SHA512Blocks.MemoryEncoding
import Proofs.SHA512Update.ARM64StreamState

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid stackRegion_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.SHA512 (X86Code X86IV)
open Crypto.SHA512.X86_64 (Invocation buffer linkPtr pool x86Run)
open Crypto.SHA512Blocks.X86_64.Caller (Routine LinkedReplay)
open Crypto.SHA512Update.ARM64 (StateMatches readInput)
open Crypto.Reference.SHA512Block (initial)

abbrev shaBase (profile : LinkProfile) (base : Val) : Val := base + shaBaseOffset profile
abbrev initBase (profile : LinkProfile) (base : Val) : Val := shaBase profile base + 80#64

def shaRegion (profile : LinkProfile) (base : Val) : Region := ⟨shaBase profile base, 2624⟩

structure InitLinkMemory (profile : LinkProfile) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  imageValid : (shaRegion profile base).Valid
  stackCode : (openingFrame s).Disjoint (shaRegion profile base)
  stackAlign : (s.regs.get .rsp).toNat % 16 = 8
  code : loaded X86Code (initBase profile base) s
  exec : ∀ p, (regionSlice (shaRegion profile base) 80 83).Contains p → canonical p = true ∧ rights.executable p
  readable : ∀ p, (regionSlice (shaRegion profile base) 2560 64).Contains p → canonical p = true ∧ rights.readable p
  ivBytes : ∀ i : Fin 64, s.mem.read (shaBase profile base + 2560#64 + BitVec.ofNat 64 i.val) = X86IV[i.val]!.toBitVec
  linkRead : ∀ p, (regionSlice (openingFrame s) 768 8).Contains p → canonical p = true ∧ rights.readable p

abbrev initTarget (profile : LinkProfile) (s : Cpu) (words : Nat) :=
  HashCall.init.entry profile (copied s words)

private theorem init_effect {profile base rights s words} (m : OpeningMemory profile base rights s words) :
    (initTarget profile s words).mem =
      (copied s words).mem.writeSize .q (s.regs.get .rsp - 336#64) (base + 79#64) ∧
    (initTarget profile s words).regs.get .rdi = s.regs.get .rsp - 328#64 ∧
    (initTarget profile s words).regs.get .rbx = s.regs.get .rcx ∧
    (initTarget profile s words).regs.get .rbp = s.regs.get .rdx := by
  have copiedView := prefix_effect (described s) words m.placement.copy words le_rfl
  have head := headerView m
  have h := HashCall.init.child_effect (copied s words) copiedView.live m.placement.initCall
  have stack := copiedView.stackReg.trans head.stack
  refine ⟨?_, h.2.1.trans stack, (h.2.2.2 _ (by decide) (by decide) (by decide)).trans
    (copiedView.outputReg.trans head.digest), (h.2.2.2 _ (by decide) (by decide) (by decide)).trans
      (copiedView.messageReg.trans head.message)⟩
  rw [h.1, show (copied s words).regs.get .rsp = _ from stack, BitVec.sub_sub]
  rfl

private theorem stack_call_slot (s : Cpu) :
    (regionSlice (openingFrame s) 768 8).base = s.regs.get .rsp - 336#64 := by
  change s.regs.get .rsp - 1104#64 + 768#64 = _
  bv_omega

private theorem initSlotUnchanged {profile base rights s words} (c : OpeningMemory profile base rights s words)
    (p : Val) (away : ¬(regionSlice (openingFrame s) 768 8).Contains p) :
    (initTarget profile s words).mem.read p = (copied s words).mem.read p := by
  have slot := regionSlice_valid _ _ _ (stackRegion_valid _ _ c.stackSpace) (by decide : 768 + 8 ≤ 1104)
  rw [(init_effect c).1]
  exact store64_outside _ _ _ _ (stack_call_slot s ▸ caller_outside_delta _ slot p away)

private theorem beforeInitOutside {profile base rights s words} (c : OpeningMemory profile base rights s words) (p : Val)
    (away : ¬(openingFrame s).Contains p) : (initTarget profile s words).mem.read p = s.mem.read p := by
  have valid := stackRegion_valid _ _ c.stackSpace
  exact (initSlotUnchanged c p (fun hit => away (regionSlice_inside _ _ _ valid (by decide : 768 + 8 ≤ 1104) p hit))).trans
    (read8_of_cell p (copied_outside c p away))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
def admitInit {profile base rights s words} (m : OpeningMemory profile base rights s words)
    (link : InitLinkMemory profile base rights s)
    (called : Called profile base .init (copied s words) (initTarget profile s words))
    (canonicalLink : canonical (base + 79#64) = true) :
    Invocation (initBase profile base) := by
  let child := initTarget profile s words
  let frame := openingFrame s
  have valid : frame.Valid := stackRegion_valid _ _ m.stackSpace
  have copiedView := prefix_effect (described s) words m.placement.copy words le_rfl
  have stack := copiedView.stackReg.trans (headerView m).stack
  have slot : linkPtr child = s.regs.get .rsp - 336#64 := by
    change child.regs.get .rsp = _
    rw [called.stack, show (copied s words).regs.get .rsp = _ from stack, BitVec.sub_sub]
    rfl
  have t := init_effect m
  have ctx : Crypto.SHA512.X86_64.stateRegion child = regionSlice frame 776 200 := by
    change (⟨child.regs.get .rdi, 200⟩ : Region) = _
    rw [t.2.1]
    exact (Crypto.HMACSHA256.stackRegion_slice _ 1104 776 200 (by decide)).symm
  have ctxWrite : Crypto.SHA512.X86_64.writtenRegion child = regionSlice frame 776 72 := by
    unfold Crypto.SHA512.X86_64.writtenRegion
    rw [ctx]
    simp [regionSlice]
  have code : Crypto.SHA512.X86_64.imageRegion (initBase profile base) = regionSlice (shaRegion profile base) 80 83 := rfl
  have iv : Crypto.SHA512.X86_64.ivRegion child = regionSlice (shaRegion profile base) 2560 64 := by
    unfold Crypto.SHA512.X86_64.ivRegion pool
    rw [called.pc]
    change (⟨shaBase profile base + 80#64 + 0x9b0#64, 64⟩ : Region) = _
    rw [BitVec.add_assoc]
    rfl
  have ret : Crypto.SHA512.X86_64.linkRegion child = regionSlice frame 768 8 := by
    unfold Crypto.SHA512.X86_64.linkRegion
    rw [slot, ← stack_call_slot s]
    rfl
  have imageFit : 80 + 83 ≤ 2624 := by decide
  have ivFit : 2560 + 64 ≤ 2624 := by decide
  have ctxFit : 776 + 200 ≤ 1104 := by decide
  have linkFit : 768 + 8 ≤ 1104 := by decide
  have spNat : (linkPtr child).toNat = (s.regs.get .rsp).toNat - 336 := by
    rw [slot, BitVec.toNat_sub_of_le]
    · rfl
    · change 336 ≤ (s.regs.get .rsp).toNat
      have := m.stackSpace
      omega
  have imageInside (p : Val) (h : (Crypto.SHA512.X86_64.imageRegion (initBase profile base)).Contains p) :
      (shaRegion profile base).Contains p := regionSlice_inside _ _ _ link.imageValid imageFit p (code ▸ h)
  have ivInside (p : Val) (h : (Crypto.SHA512.X86_64.ivRegion child).Contains p) :
      (shaRegion profile base).Contains p := regionSlice_inside _ _ _ link.imageValid ivFit p (iv ▸ h)
  have frameOutside (p : Val) (h : (shaRegion profile base).Contains p) :
      ¬(openingFrame s).Contains p := fun hit => link.stackCode p ⟨hit, h⟩
  refine ⟨child, rights, called.pc, ?_, called.live, ?_, ?_, ?_,
    ctx.symm ▸ regionSlice_valid _ _ _ valid ctxFit, code.symm ▸ regionSlice_valid _ _ _ link.imageValid imageFit,
    iv.symm ▸ regionSlice_valid _ _ _ link.imageValid ivFit, ret.symm ▸ regionSlice_valid _ _ _ valid linkFit,
    ?_, ?_, ?_, fun p h => link.exec p (code ▸ h), fun p h => link.readable p (iv ▸ h),
    fun p h => link.linkRead p (ret ▸ h), ?_, ?_⟩
  · intro i hi
    have h : i < 83 := by
      have length : Crypto.Keccak256.byteLength X86Code = 83 := by decide +kernel
      rwa [length] at hi
    have image := caller_region_contains_offset _ (code.symm ▸ regionSlice_valid _ _ _ link.imageValid imageFit) i h
    change UInt8.ofBitVec (child.mem.read (initBase profile base + BitVec.ofNat 64 i)) = _
    change (Crypto.SHA512.X86_64.imageRegion (initBase profile base)).Contains
      (initBase profile base + BitVec.ofNat 64 i) at image
    rw [beforeInitOutside m (initBase profile base + BitVec.ofNat 64 i) (frameOutside _ (imageInside _ image))]
    exact link.code i hi
  · rw [spNat]
    have top := link.stackAlign
    have space := m.stackSpace
    omega
  · rw [show buffer child = s.regs.get .rsp - 328#64 from t.2.1, BitVec.toNat_sub_of_le]
    · change ((s.regs.get .rsp).toNat - 328) % 8 = 0
      have top := link.stackAlign
      have space := m.stackSpace
      omega
    · change 328 ≤ (s.regs.get .rsp).toNat
      have := m.stackSpace
      omega
  · rw [show child.mem.readSize .q (linkPtr child) = base + 79#64 from called.returnWord]
    exact canonicalLink
  · intro p hit
    exact frameOutside p (imageInside p hit.2) (regionSlice_inside _ _ _ valid ctxFit p (ctx ▸ hit.1))
  · intro p hit
    exact frameOutside p (ivInside p hit.2) (regionSlice_inside _ _ _ valid ctxFit p (ctx ▸ hit.1))
  · intro p hit
    exact regionSlices_disjoint _ 768 8 776 200 valid (by decide) ctxFit p ⟨ret ▸ hit.2, ctx ▸ hit.1⟩
  · intro p hit
    exact m.stackWrite p (regionSlice_inside _ _ _ valid (by decide : 776 + 72 ≤ 1104) p (ctxWrite ▸ hit))
  · intro i
    have poolAddr : pool child = shaBase profile base + 2560#64 := by
      unfold pool
      rw [called.pc, BitVec.add_assoc]
      rfl
    have poolHit := caller_region_contains_offset (Crypto.SHA512.X86_64.ivRegion child)
      (iv.symm ▸ regionSlice_valid _ _ _ link.imageValid ivFit) i.val i.isLt
    change (Crypto.SHA512.X86_64.ivRegion child).Contains (pool child + BitVec.ofNat 64 i.val) at poolHit
    have h := beforeInitOutside m (pool child + BitVec.ofNat 64 i.val) (frameOutside _ (ivInside _ poolHit))
    rw [h, poolAddr]
    exact link.ivBytes i


private theorem stateWords_injective {a b : Crypto.Reference.SHA512Block.State} (h : a.words = b.words) : a = b := by
  cases a
  cases b
  have h0 := congrArg (fun w : Vector (BitVec 64) 8 => w[0]) h
  have h1 := congrArg (fun w : Vector (BitVec 64) 8 => w[1]) h
  have h2 := congrArg (fun w : Vector (BitVec 64) 8 => w[2]) h
  have h3 := congrArg (fun w : Vector (BitVec 64) 8 => w[3]) h
  have h4 := congrArg (fun w : Vector (BitVec 64) 8 => w[4]) h
  have h5 := congrArg (fun w : Vector (BitVec 64) 8 => w[5]) h
  have h6 := congrArg (fun w : Vector (BitVec 64) 8 => w[6]) h
  have h7 := congrArg (fun w : Vector (BitVec 64) 8 => w[7]) h
  simpa using (Crypto.Reference.SHA512Block.State.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

attribute [local irreducible] x86Run

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem serialInitial {base : Val} (c : Invocation base) :
    StateMatches (byteView (x86Run c.cpu).mem) (buffer c.cpu) Crypto.Ed25519.Hash.initial := by
  have r := c.serialResult.1
  let mem := byteView (x86Run c.cpu).mem
  have cnt : mem.read64 (buffer c.cpu + 64#64) = 0#64 := by
    change (byteView (x86Run c.cpu).mem).read64 (buffer c.cpu + 64#64) = 0#64
    rw [← byteView_read64]
    exact r.count
  refine ⟨?_, cnt, ?_⟩
  · apply stateWords_injective
    apply Vector.ext
    intro i hi
    let vec := Crypto.ChaCha20.readBytes mem (buffer c.cpu) 64
    have word := Crypto.SHA512Blocks.state_read64 mem (buffer c.cpu) vec
      (fun j => by simp [vec, Crypto.ChaCha20.readBytes]) ⟨i, hi⟩
    change (Crypto.Reference.SHA512Blocks.readState vec).words.get ⟨i, hi⟩ =
      Crypto.Reference.SHA512Block.initial.words.get ⟨i, hi⟩
    rw [word, ← byteView_read64]
    have iv : ∀ j : Fin 8, (EthLib.Cryptography.Hash.Sha512.IV.get j).toBitVec =
        Crypto.Reference.SHA512Block.initial.words.get j := by decide +kernel
    exact (r.words ⟨i, hi⟩).trans (iv ⟨i, hi⟩)
  · unfold readInput
    rw [show (byteView (x86Run c.cpu).mem).read64 (buffer c.cpu + 64#64) = 0#64 from cnt]
    rfl

private theorem initImagesAgree : Routine.init.image = X86Code := by decide +kernel

private theorem callerFetch_init (base : Val) (s : Cpu) :
    Crypto.Poly1305.X86_64.fetch X86Code (base + 80#64) s =
      Crypto.SHA512Blocks.X86_64.Caller.routineFetch base .init s := by
  unfold Crypto.SHA512Blocks.X86_64.Caller.routineFetch
  rw [initImagesAgree]
  rfl

abbrev initialized (profile : LinkProfile) (s : Cpu) (words : Nat) := x86Run (initTarget profile s words)

open Crypto.X86_64 (savedReg)

set_option maxHeartbeats 1500000 in
private theorem headerUnspilled (s : Cpu) (live : s.ms = none) (i : Fin 6) (unspilled : 2 ≤ i.val) :
    (run wrapperHeader s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have b : .rbx ≠ savedReg i := by revert i; decide +kernel
  have p : .rbp ≠ savedReg i := by revert i; decide +kernel
  have d : .rdx ≠ savedReg i := by revert i; decide +kernel
  have c : .rcx ≠ savedReg i := by revert i; decide +kernel
  simp (config := {decide := true}) [wrapperHeader, step, Cpu.stopped, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, b, p, d, c,
    Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Cpu.setFlags]

set_option maxHeartbeats 1500000 in
private theorem copyUnspilled (s : Cpu) (words n : Nat) (ready : PrefixPlacement s words) (limit : n ≤ words)
    (i : Fin 6) : (copyPrefix s n).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have a : .rax ≠ savedReg i := by revert i; decide +kernel
  have c : .rcx ≠ savedReg i := by revert i; decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    let mid := copyPrefix s n
    let before := run [copyLoad, copyStore, copyAdvance, copyCompare] mid
    have view := prefix_effect s words ready n (by omega)
    have midLive : mid.ms = none := view.live
    have effect := word_stored mid midLive
    have pc : before.rip + 2#64 - 19#64 = mid.rip := by
      rw [show before.rip = _ from effect.2.1]
      bv_omega
    have canonical : canonical mid.rip = true := by
      rw [show mid.rip = _ from view.pc, if_pos (by omega : n < words)]
      exact ready.canonicalPC
    change (step copyBranch before).regs.get (savedReg i) = _
    rw [copyBranch_effect before effect.2.2.1 (pc ▸ canonical)]
    refine Eq.trans ?_ (ih (by omega))
    change before.regs.get (savedReg i) = mid.regs.get (savedReg i)
    simp (config := {decide := true}) [before, copyLoad, copyStore, copyAdvance, copyCompare,
      step, Cpu.stopped, midLive, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
      Cpu.getReg, Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView,
      Regs.get_set_same, Regs.get_set_ne, a, c]

structure Initialized (profile : LinkProfile) (base : Val) (rights : Authority) (s : Cpu) (words : Nat)
    (events : List Event) : Prop where
  trace : Replay profile base rights s events (initialized profile s words)
  work : events.length ≤ 32 + 5 * words
  stack : (initialized profile s words).regs.get .rsp = s.regs.get .rsp - 328#64
  pc : (initialized profile s words).rip = base + 79#64
  live : (initialized profile s words).ms = none
  output : (initialized profile s words).regs.get .rbx = s.regs.get .rcx
  message : (initialized profile s words).regs.get .rbp = s.regs.get .rdx
  unspilled : ∀ i : Fin 6, 2 ≤ i.val → (initialized profile s words).regs.get (savedReg i) = s.regs.get (savedReg i)
  context : StateMatches (byteView (initialized profile s words).mem) (s.regs.get .rsp - 328#64) Crypto.Ed25519.Hash.initial
  outside : ∀ p, ¬(openingFrame s).Contains p → (initialized profile s words).mem.read p = s.mem.read p
  saved : ∀ p, (savedExtent s).Contains p →
    (initialized profile s words).mem.read p = (savedMemory s).read p
  descriptor : ∀ bytes : ByteArray, bytes.size = 8 * words →
    (∀ i : Fin bytes.size, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = bytes[i.val]!.toBitVec) →
    EncodedByteList (byteView (initialized profile s words).mem) (descriptorAddress s) (prefixDescriptor bytes)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2300000 in
theorem completeInit {profile base rights s words} (m : OpeningMemory profile base rights s words)
    (link : InitLinkMemory profile base rights s) (canonicalLink : canonical (base + 79#64) = true)
    {front events} (opening : OpeningResult profile base rights s words front)
    (body : Crypto.Poly1305.X86_64.Replay X86Code (initBase profile base) rights (initTarget profile s words)
      Crypto.SHA512.x86Ops events (initialized profile s words)) :
    Initialized profile base rights s words (front ++ events) := by
  let c := admitInit m link opening.call canonicalLink
  let child := initTarget profile s words
  let result := initialized profile s words
  let frame := openingFrame s
  have valid : frame.Valid := stackRegion_valid _ _ m.stackSpace
  have r := c.serialResult
  have view := (prefix_effect (described s) words m.placement.copy words le_rfl)
  have stack := view.stackReg.trans (headerView m).stack
  have effect := init_effect m
  have word : result.rip = base + 79#64 := r.1.returns.trans opening.call.returnWord
  have childStack : child.regs.get .rsp = s.regs.get .rsp - 336#64 := by
    rw [show child.regs.get .rsp = _ from opening.call.stack, show (copied s words).regs.get .rsp = _ from stack,
      BitVec.sub_sub]
    rfl
  have resultStack : result.regs.get .rsp = s.regs.get .rsp - 328#64 := by
    rw [show result.regs.get .rsp = child.regs.get .rsp + 8#64 from r.1.stack, childStack]
    bv_omega
  have written : Crypto.SHA512.X86_64.writtenRegion child = regionSlice frame 776 72 := by
    change (⟨child.regs.get .rdi + 0#64, 72⟩ : Region) = _
    rw [effect.2.1, BitVec.add_zero]
    exact (Crypto.HMACSHA256.stackRegion_slice _ 1104 776 72 (by decide)).symm
  have closure := LinkedReplay.fromMultiply (routine := .init) (callerFetch_init _) body
  have lifted := Replay.fromSHA closure (show Crypto.SHA512Blocks.X86_64.Caller.AuthorityFlows rights rights from ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩)
  have state : StateMatches (byteView result.mem) (s.regs.get .rsp - 328#64) Crypto.Ed25519.Hash.initial := by
    rw [← effect.2.1]
    exact serialInitial c
  refine ⟨opening.trace.append lifted, ?_, resultStack, word, r.1.live,
    (r.1.regs 0).trans effect.2.2.1, (r.1.regs 1).trans effect.2.2.2, ?_, state, ?_, ?_, ?_⟩
  · rw [List.length_append, opening.work, body.event_count]
    have measured : Crypto.SHA512.x86Ops.length ≤ 20 := by decide +kernel
    omega
  · intro i untouched
    have args := HashCall.init.child_effect (copied s words) view.live m.placement.initCall
    have enteredLive := (enter_effect s m.live).1
    have sp : savedReg i ≠ .rsp := by clear untouched; revert i; decide +kernel
    have di : savedReg i ≠ .rdi := by clear untouched sp; revert i; decide +kernel
    have si : savedReg i ≠ .rsi := by clear untouched sp di; revert i; decide +kernel
    have copy := copyUnspilled (described s) words words m.placement.copy le_rfl i
    refine (r.1.regs i).trans ((args.2.2.2 _ sp di si).trans ?_)
    refine copy.trans ((headerUnspilled (entered s) enteredLive i untouched).trans ?_)
    change (run wrapperEnter s).regs.get (savedReg i) = _
    rw [(enter_effect s m.live).2.2.1, Regs.get_set_ne _ _ _ _ sp.symm]
  · intro p outside
    exact (r.2 p (fun hit => outside (regionSlice_inside _ _ _ valid (by decide : 776 + 72 ≤ 1104) p (written ▸ hit)))).trans
      (beforeInitOutside m p outside)
  · intro p saved
    have skipSlot : ¬(regionSlice frame 768 8).Contains p := fun hit =>
      regionSlices_disjoint _ 768 8 1088 16 valid (by decide) (by decide : 1088 + 16 ≤ 1104) p ⟨hit, saved⟩
    have skipInit : ¬(Crypto.SHA512.X86_64.writtenRegion child).Contains p := fun hit =>
      regionSlices_disjoint _ 776 72 1088 16 valid (by decide) (by decide : 1088 + 16 ≤ 1104) p ⟨written ▸ hit, saved⟩
    exact (r.2 p skipInit).trans ((initSlotUnchanged m p skipSlot).trans (read8_of_cell p (copied_saved m p saved)))
  · intro bytes width secret
    have given := copied_descriptor m bytes width secret
    have range : (⟨descriptorAddress s, 88⟩ : Region) = regionSlice frame 984 88 := by
      change (⟨s.regs.get .rsp - 328#64 + 208#64, 88⟩ : Region) = ⟨s.regs.get .rsp - 1104#64 + 984#64, 88⟩
      exact congrArg (fun p => (⟨p, 88⟩ : Region)) (by bv_omega)
    have descriptorValid : (⟨descriptorAddress s, 88⟩ : Region).Valid :=
      range.symm ▸ regionSlice_valid _ _ _ valid (by decide : 984 + 88 ≤ 1104)
    have layout : (prefixDescriptor bytes).WellFormed := by
      apply prefixDescriptor_layout
      rcases m.wordsFit with four | eight
      · exact .inl (width.trans (by rw [four]))
      · exact .inr (width.trans (by rw [eight]))
    apply given.preserved layout (extent := 88) (by change 88 ≤ 88; decide) descriptorValid
    intro p hit
    have outsideInit : ¬(Crypto.SHA512.X86_64.writtenRegion child).Contains p := fun write =>
      regionSlices_disjoint _ 776 72 984 88 valid (by decide) (by decide : 984 + 88 ≤ 1104) p ⟨written ▸ write, range ▸ hit⟩
    have outsideSlot : ¬(regionSlice frame 768 8).Contains p := fun write =>
      regionSlices_disjoint _ 768 8 984 88 valid (by decide) (by decide : 984 + 88 ≤ 1104) p ⟨write, range ▸ hit⟩
    exact congrArg (fun v => some (none, v)) ((r.2 p outsideInit).trans (initSlotUnchanged m p outsideSlot))

set_option maxRecDepth 12000 in
theorem openingThroughInit_matched {profile base authA authB s t words}
    (a : OpeningMemory profile base authA s words) (b : OpeningMemory profile base authB t words)
    (la : InitLinkMemory profile base authA s) (lb : InitLinkMemory profile base authB t)
    (canonicalLink : canonical (base + 79#64) = true)
    (wxA : ∀ p, authA.executable p → ¬authA.writable p) (wxB : ∀ p, authB.executable p → ¬authB.writable p)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (prefixPtr : s.regs.get .rdi = t.regs.get .rdi)
    (lengthPtr : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ events, Initialized profile base authA s words events ∧ Initialized profile base authB t words events := by
  obtain ⟨front, fa, fb⟩ := opening_matched a.placement b.placement sp prefixPtr lengthPtr
  let ca := admitInit a la fa.call canonicalLink
  let cb := admitInit b lb fb.call canonicalLink
  obtain ⟨ev, x⟩ := ca.serialPath wxA
  obtain ⟨_, y⟩ := cb.serialPath wxB
  have target := (init_effect a).2.1.trans ((congrArg (· - 328#64) sp).trans (init_effect b).2.1.symm)
  have stackA := (prefix_effect (described s) words a.placement.copy words le_rfl).stackReg.trans (headerView a).stack
  have stackB := (prefix_effect (described t) words b.placement.copy words le_rfl).stackReg.trans (headerView b).stack
  have stack := fa.call.stack.trans ((congrArg (· - 8#64)
    (stackA.trans ((congrArg (· - 328#64) sp).trans stackB.symm))).trans fb.call.stack.symm)
  have same := Crypto.SHA512.X86_64.trace x y (ca.pc.trans cb.pc.symm) target stack
  have yy := same.symm ▸ y
  exact ⟨front ++ ev, completeInit a la canonicalLink fa x, completeInit b lb canonicalLink fb yy⟩

end Crypto.Ed25519.Hash.X86_64

import Proofs.Ed25519Sign.X86PointAdmission
import Proofs.Ed25519Sign.X86EncodeReplay
import Proofs.Ed25519PointEncode.X86Paired

namespace Crypto.Ed25519.Sign.X86_64.Encode

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint stackRegion_slice frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PointEncode.X86_64
  (Call encodeImage encoderRegion exponentRegion powerBase multiplyBase freezeBase stackRegion returnRegion
    inputRegion outputRegion readFootprint borrow pointAt)
open Crypto.Ed25519.PointEncode (WellFormed inverseExponent)
open Crypto.Ed25519.FePow.X86_64 (multiplierArea wrapperArea)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

inductive Slot | publicKey | nonce

def Slot.stage : Slot → Stage
  | .publicKey => .publicEncode
  | .nonce => .nonceEncode

def Slot.dest : Slot → Nat
  | .publicKey => 96
  | .nonce => 64

abbrev address (base : Val) := childBase base .publicEncode

def powerImage := Crypto.Ed25519.FePow.X86_64.instructions
def mulImage := Crypto.Ed25519.FePow.X86_64.childInstructions
def freezeImage := Crypto.Ed25519.Freeze.x86Instructions

abbrev imageRegion (addr : Val) (code : List (Array UInt8)) : Region :=
  ⟨addr, byteLength code⟩

structure CodeResources (scope : BorrowScope) (phys : Authority) (s : Cpu)
    (addr : Val) (code : List (Array UInt8)) : Prop where
  bytes : loaded code addr s
  valid : (imageRegion addr code).Valid
  owned : ∀ p, (imageRegion addr code).Contains p → scope.shared p
  exec : ∀ p, (imageRegion addr code).Contains p → phys.executable p

structure Text (base : Val) (scope : BorrowScope) (phys : Authority) (s : Cpu) : Prop where
  encoder : CodeResources scope phys s (address base) encodeImage
  power : CodeResources scope phys s (powerBase (address base)) powerImage
  multiply : CodeResources scope phys s (multiplyBase (address base)) mulImage
  freeze : CodeResources scope phys s (freezeBase (address base)) freezeImage
  expValid : (exponentRegion (address base)).Valid
  expOwned : ∀ p, (exponentRegion (address base)).Contains p → scope.shared p
  expRead : ∀ p, (exponentRegion (address base)).Contains p → phys.readable p
  exponent : (memoryWords s (exponentRegion (address base)).base).bytes = inverseExponent
  expAligned : (exponentRegion (address base)).base.toNat % 8 = 0

theorem dispatch_shape (slot : Slot) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let out := childEntry slot.stage s
    out.rip = address base ∧ out.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ out.ms = none ∧
      out.regs.get .rdi = s.regs.get .rsp + 352#64 ∧
      out.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 slot.dest := by
  have location : childBase base slot.stage = address base := by cases slot <;> rfl
  have machine := child_dispatch_model slot.stage base s pc live (location.symm ▸ target)
  have args := dispatch_child slot.stage base s pc live
  have awake := setup_live slot.stage s live
  dsimp only
  rw [machine]
  simp only [location, awake, Regs.get_set_same, true_and,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rsi)]
  cases slot <;>
    simp only [Slot.stage, Slot.dest, arguments] at args ⊢ <;>
    exact ⟨congrArg Prod.fst args, congrArg (fun a => a.2.1) args⟩

theorem regions (slot : Slot) (base : Val) (initial s : Cpu)
    (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let out := childEntry slot.stage s
    stackRegion out = regionSlice (frame initial) 776 392 ∧
      returnRegion out = regionSlice (frame initial) 1168 8 ∧
      inputRegion out = regionSlice (frame initial) 1528 128 ∧
      outputRegion out = regionSlice (frame initial) (1176 + slot.dest) 32 := by
  obtain ⟨_, stack, _, inp, out⟩ := dispatch_shape slot base s pc live target
  let sp := initial.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1712) :
      regionSlice (frame initial) off len = ⟨sp - BitVec.ofNat 64 (1712 - off), len⟩ :=
    stackRegion_slice sp 1712 off len within
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stackRegion, stack, parentStack, slice 776 392 (by decide), BitVec.sub_sub, BitVec.sub_sub]
    rfl
  · rw [returnRegion, stack, parentStack, slice 1168 8 (by decide), BitVec.sub_sub]
    rfl
  · rw [inputRegion, inp, parentStack, slice 1528 128 (by decide)]
    congr 1
    change sp - 536#64 + 352#64 = sp - 184#64
    bv_omega
  · rw [outputRegion, out, parentStack]
    cases slot
    · rw [show 1176 + Slot.dest .publicKey = 1272 from rfl, slice 1272 32 (by decide)]
      congr 1
      change sp - 536#64 + 96#64 = sp - 440#64
      bv_omega
    · rw [show 1176 + Slot.dest .nonce = 1240 from rfl, slice 1240 32 (by decide)]
      congr 1
      change sp - 536#64 + 64#64 = sp - 472#64
      bv_omega


theorem multiplier_layout (base : Val) :
    Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase (address base)) =
      imageRegion (multiplyBase (address base)) mulImage :=
  by
    simp only [Crypto.Ed25519.FePow.X86_64.multiplierArea, powerBase, multiplyBase, BitVec.add_assoc]
    rfl

theorem CodeResources.fetch {scope phys s addr code} (c : CodeResources scope phys s addr code) :
    ∀ j < byteLength code, scope.protected (addr + BitVec.ofNat 64 j) :=
  fun _ h => .inl (c.owned _ (caller_region_contains_offset _ c.valid _ h))

theorem Text.fetch {scope phys s base} (text : Text base scope phys s) : EncodeFetchOwned (address base) scope :=
  ⟨text.encoder.fetch, text.power.fetch,
    text.multiply.fetch,
    text.freeze.fetch⟩

theorem CodeResources.executable {scope phys s addr code} (c : CodeResources scope phys s addr code)
    (canon : ∀ p, scope.protected p → canonical p = true) :
    ∀ j < byteLength code, canonical (addr + BitVec.ofNat 64 j) = true ∧ phys.executable (addr + BitVec.ofNat 64 j) :=
  fun _ h => ⟨canon _ (c.fetch _ h), c.exec _ (caller_region_contains_offset _ c.valid _ h)⟩

theorem CodeResources.transfer {scope phys s t addr code} {events}
    (text : CodeResources scope phys s addr code) (run : Replay scope s events t)
    (stable : ∀ p, scope.shared p → ¬scope.exclusive p) : CodeResources scope phys t addr code := by
  refine { text with bytes := ?_ }
  intro j fits
  exact (congrArg UInt8.ofBitVec (run.frame _ (stable _
    (text.owned _ (caller_region_contains_offset _ text.valid j fits))))).trans (text.bytes j fits)

theorem Text.transfer {base scope phys s t} {events}
    (text : Text base scope phys s) (run : Replay scope s events t)
    (stable : ∀ p, scope.shared p → ¬scope.exclusive p) : Text base scope phys t := by
  refine { text with
    encoder := CodeResources.transfer text.encoder run stable
    power := CodeResources.transfer text.power run stable
    multiply := CodeResources.transfer text.multiply run stable
    freeze := CodeResources.transfer text.freeze run stable
    exponent := ?_ }
  have word := Crypto.Ed25519.FePow.X86_64.field_eq_of_bytes t s (exponentRegion (address base)).base ?_
  · exact word.trans text.exponent
  · intro j
    exact run.frame _ (stable _ (text.expOwned _ (caller_region_contains_offset _ text.expValid j.val j.isLt)))

open Multiply (slice_members slice_shared_disjoint)

set_option maxHeartbeats 4000000 in
def childCall {profile base scope initial} (c : EntryInput profile base scope initial)
    (slot : Slot) (s : Cpu) (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true)
    (returnWord : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (text : Text base scope c.physical (childEntry slot.stage s))
    (formed : WellFormed (pointAt (childEntry slot.stage s))) : Call (address base) := by
  let t := childEntry slot.stage s
  have shape := dispatch_shape slot base s pc live target
  have geometry := regions slot base initial s parentStack pc live target
  have stack : stackRegion t = _ := geometry.1
  have ret : returnRegion t = _ := geometry.2.1
  have input : inputRegion t = _ := geometry.2.2.1
  have output : outputRegion t = _ := geometry.2.2.2
  have outputFits : 1176 + slot.dest + 32 ≤ 1712 := by cases slot <;> decide
  have spEq : t.regs.get .rsp = initial.regs.get .rsp - 544#64 := by
    rw [show t.regs.get .rsp = _ from shape.2.1, parentStack, BitVec.sub_sub]
    rfl
  have stackNat : (t.regs.get .rsp).toNat + 544 = (initial.regs.get .rsp).toNat := by
    rw [spEq]
    exact frame_base_end _ _ (by have := c.stackSpace; omega)
  have slotCanonical : canonical (base + BitVec.ofNat 64 (stageSite slot.stage + 5)) = true :=
    c.canonical _ (c.ownsText _ (by cases slot <;> decide +kernel))
  have fixed {p} (h : (encoderRegion (address base)).Contains p ∨
      (wrapperArea (powerBase (address base))).Contains p ∨
      (Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase (address base))).Contains p ∨
      (imageRegion (freezeBase (address base)) freezeImage).Contains p ∨
      (exponentRegion (address base)).Contains p) : scope.shared p := by
    rcases h with h | h | h | h | h
    · exact text.encoder.owned p h
    · exact text.power.owned p h
    · exact text.multiply.owned p (multiplier_layout base ▸ h)
    · exact text.freeze.owned p h
    · exact text.expOwned p h
  have protect (p) (held : (borrow (address base) t).protected p) : scope.protected p := by
    rcases held with (h | h | h | h | h | h | h) | (h | h)
    · exact .inl (fixed (.inl h))
    · exact .inl (fixed (.inr (.inl h)))
    · exact .inl (fixed (.inr (.inr (.inl h))))
    · exact .inl (fixed (.inr (.inr (.inr (.inl h)))))
    · exact .inl (fixed (.inr (.inr (.inr (.inr h)))))
    · exact .inr (slice_members c 1168 8 (by decide) p (ret ▸ h))
    · exact .inr (slice_members c 1528 128 (by decide) p (input ▸ h))
    · exact .inr (slice_members c 776 392 (by decide) p (stack ▸ h))
    · exact .inr (slice_members c _ 32 outputFits p (output ▸ h))
  have apart (off len : Nat) (fit : off + len ≤ 1712)
      (retOrder : off + len ≤ 1168 ∨ 1176 ≤ off) (inpOrder : off + len ≤ 1528)
      (p : Val) (here : (regionSlice (frame initial) off len).Contains p) :
      ¬readFootprint (address base) t p := by
    have domain := slice_shared_disjoint c off len fit p here
    rintro (h | h | h | h | h | retByte | inByte)
    · exact domain (fixed (.inl h))
    · exact domain (fixed (.inr (.inl h)))
    · exact domain (fixed (.inr (.inr (.inl h))))
    · exact domain (fixed (.inr (.inr (.inr (.inl h)))))
    · exact domain (fixed (.inr (.inr (.inr (.inr h)))))
    · rcases retOrder with h | h
      · exact regionSlices_disjoint _ off len 1168 8 c.frameValid h
          (by change 1176 ≤ 1712; decide) p ⟨here, ret ▸ retByte⟩
      · exact regionSlices_disjoint _ 1168 8 off len c.frameValid h fit p ⟨ret ▸ retByte, here⟩
    · exact regionSlices_disjoint _ off len 1528 128 c.frameValid inpOrder
        (by change 1656 ≤ 1712; decide) p ⟨here, input ▸ inByte⟩
  refine {
    cpu := t
    auth := c.physical
    entry := shape.1
    live := shape.2.2.1
    code := text.encoder.bytes
    encodingCode := text.encoder.executable c.canonical
    power := text.power.bytes
    powerCode := text.power.executable c.canonical
    multiplier := text.multiply.bytes
    multiplierCode := text.multiply.executable c.canonical
    freeze := text.freeze.bytes
    freezeCode := text.freeze.executable c.canonical
    encoderFits := text.encoder.valid
    powerFits := text.power.valid
    multiplierFits := (multiplier_layout base).symm ▸ text.multiply.valid
    freezeFits := text.freeze.valid
    exponentFits := text.expValid
    inputFits := input.symm ▸ regionSlice_valid _ 1528 128 c.frameValid (by change 1656 ≤ 1712; decide)
    outputFits := output.symm ▸ regionSlice_valid _ _ 32 c.frameValid outputFits
    returnFits := ret.symm ▸ regionSlice_valid _ 1168 8 c.frameValid (by change 1176 ≤ 1712; decide)
    stackFits := by have := c.stackSpace; omega
    returnPC := returnWord.symm ▸ slotCanonical
    addresses := fun p h => c.canonical p (protect p h)
    stackShared := fun p h => apart 776 392 (by decide) (.inl (by decide)) (by decide) p (stack ▸ h)
    outputShared := fun p h => apart _ 32 outputFits (.inr (by omega))
      (by cases slot <;> decide) p (output ▸ h)
    stackOutput := ?_
    stackRead := fun p h => c.readFrame p (c.framePart 776 392 (by decide) p (stack ▸ h))
    stackWrite := fun p h => c.writeFrame p (c.framePart 776 392 (by decide) p (stack ▸ h))
    returnRead := fun p h => c.readFrame p (c.framePart 1168 8 (by decide) p (ret ▸ h))
    inputRead := fun p h => c.readFrame p (c.framePart 1528 128 (by decide) p (input ▸ h))
    exponentRead := text.expRead
    outputWrite := fun p h => c.writeFrame p (c.framePart _ 32 outputFits p (output ▸ h))
    inputValid := formed
    literal := text.exponent
    inputAligned := ?_
    exponentAligned := text.expAligned
    stackAligned := ?_ }
  · rw [stack, output]
    exact regionSlices_disjoint _ _ _ _ _ c.frameValid (by omega) outputFits
  · rw [input, show regionSlice (frame initial) 1528 128 = _ from
      stackRegion_slice (initial.regs.get .rsp) 1712 1528 128 (by decide)]
    change (initial.regs.get .rsp - 184#64).toNat % 8 = 0
    have n := frame_base_end (initial.regs.get .rsp) 184 (by have := c.stackSpace; omega)
    have := c.stackAligned
    change (initial.regs.get .rsp - 184#64).toNat + 184 = _ at n
    omega
  · have := c.stackAligned
    omega

end Crypto.Ed25519.Sign.X86_64.Encode

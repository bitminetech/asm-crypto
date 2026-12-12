import Proofs.Ed25519Sign.X86ExpandAdmission
import Proofs.Ed25519PointMul.X86Scope
import Proofs.Ed25519PublicKey.ReferenceBridge

namespace Crypto.Ed25519.Sign.X86_64.Multiply

open X86 Crypto.Baseline
open Crypto.Ed25519.PointMul.X86_64 (Call TextLoaded stackRegion returnRegion scalarRegion inputRegion
  outputRegion coefficientRegion addBase doubleBase pointMulImage textFootprint scalarAt)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PublicKey (basePointBytes basePointBytes_formed)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_valid regionSlices_disjoint frame_base_end)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

inductive Slot | publicKey | nonce

def Slot.stage : Slot → Stage
  | .publicKey => .publicMultiply
  | .nonce => .nonceMultiply

def Slot.scalar : Slot → Nat
  | .publicKey => 0
  | .nonce => 256

abbrev address (base : Val) := childBase base .publicMultiply

def basePointRegion (base : Val) : Region := ⟨basePoint base, 128⟩

theorem dispatch_shape (slot : Slot) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let out := childEntry slot.stage s
    out.rip = address base ∧ out.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ out.ms = none ∧
      out.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 slot.scalar ∧
      out.regs.get .rsi = basePoint base ∧ out.regs.get .rdx = s.regs.get .rsp + 352#64 := by
  have location : childBase base slot.stage = address base := by cases slot <;> rfl
  have machine := child_dispatch_model slot.stage base s pc live (location.symm ▸ target)
  have args := dispatch_child slot.stage base s pc live
  have awake : (Crypto.ChaCha20.X86_64.execute (stageSetup slot.stage) s).ms = none := by
    exact setup_live slot.stage s live
  dsimp only
  rw [machine]
  simp only [location, awake, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rsi), Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdx), true_and]
  cases slot <;>
    simp only [Slot.stage, Slot.scalar, arguments, BitVec.add_zero] at args ⊢ <;>
    exact ⟨congrArg Prod.fst args, congrArg (fun a => a.2.1) args, congrArg (fun a => a.2.2.1) args⟩

theorem regions (slot : Slot) (base : Val) (initial s : Cpu)
    (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let out := childEntry slot.stage s
    stackRegion out = regionSlice (frame initial) 8 1160 ∧
      returnRegion out = regionSlice (frame initial) 1168 8 ∧
      scalarRegion out = regionSlice (frame initial) (1176 + slot.scalar) 32 ∧
      inputRegion out = basePointRegion base ∧
      outputRegion out = regionSlice (frame initial) 1528 128 := by
  obtain ⟨_, stack, _, scalar, input, output⟩ := dispatch_shape slot base s pc live target
  let sp := initial.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1712) :
      regionSlice (frame initial) off len = ⟨sp - BitVec.ofNat 64 (1712 - off), len⟩ :=
    stackRegion_slice sp 1712 off len within
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stackRegion, stack, parentStack, slice 8 1160 (by decide), BitVec.sub_sub, BitVec.sub_sub]
    rfl
  · rw [returnRegion, stack, parentStack, slice 1168 8 (by decide), BitVec.sub_sub]
    rfl
  · rw [scalarRegion, scalar, parentStack]
    cases slot
    · rw [show 1176 + Slot.scalar .publicKey = 1176 from rfl, slice 1176 32 (by decide)]
      congr 1
      change sp - 536#64 + 0#64 = sp - 536#64
      bv_omega
    · rw [show 1176 + Slot.scalar .nonce = 1432 from rfl, slice 1432 32 (by decide)]
      congr 1
      change sp - 536#64 + 256#64 = sp - 280#64
      bv_omega
  · rw [inputRegion, input, basePointRegion]
  · rw [outputRegion, output, parentStack, slice 1528 128 (by decide)]
    congr 1
    change sp - 536#64 + 352#64 = sp - 184#64
    bv_omega

structure Text (base : Val) (scope : BorrowScope) (s : Cpu) (physical : Authority) : Prop where
  loaded : TextLoaded (address base) s
  writableNever : ∀ p, textFootprint (address base) p → ¬scope.exclusive p
  owned : ∀ p, textFootprint (address base) p → scope.shared p
  executable : ∀ p, textFootprint (address base) p → physical.executable p
  wrapperValid : (⟨address base, byteLength pointMulImage⟩ : Region).Valid
  addValid : (Crypto.Ed25519.PointAdd.X86_64.wrapperRegion (addBase (address base))).Valid
  doubleValid : (Crypto.Ed25519.PointDouble.X86_64.wrapperRegion (doubleBase (address base))).Valid
  addFields : ∀ op, (Crypto.Ed25519.PointAdd.X86_64.childRegion (addBase (address base)) op).Valid
  doubleFields : ∀ op, (Crypto.Ed25519.PointDouble.X86_64.childRegion (doubleBase (address base)) op).Valid
  align : (addBase (address base)).toNat % 8 = 0
  coefficientValid : (coefficientRegion (address base)).Valid
  coefficientOwned : ∀ p, (coefficientRegion (address base)).Contains p → scope.shared p
  coefficientRead : ∀ p, (coefficientRegion (address base)).Contains p → physical.readable p
  coefficientBytes : ∀ i : Fin 32,
    UInt8.ofBitVec (s.mem.read ((coefficientRegion (address base)).base + BitVec.ofNat 64 i.val)) =
      Crypto.Ed25519.PointAdd.X86_64.coefficientBytes[i.val]!

structure BasePoint (base : Val) (scope : BorrowScope) (s : Cpu) (physical : Authority) : Prop where
  valid : (basePointRegion base).Valid
  owned : ∀ p, (basePointRegion base).Contains p → scope.shared p
  admitted : ∀ p, (basePointRegion base).Contains p → physical.readable p
  bytes : ∀ i : Fin 128,
    UInt8.ofBitVec (s.mem.read (basePoint base + BitVec.ofNat 64 i.val)) = basePointBytes[i.val]

set_option maxRecDepth 12000 in
theorem Text.transfer {base scope s t physical} (text : Text base scope s physical)
    {events} (run : Replay scope s events t) (exclusive : ∀ p, scope.shared p → ¬scope.exclusive p) :
    Text base scope t physical := by
  refine { text with loaded := ⟨?_, ?_, ?_, ?_, ?_⟩, coefficientBytes := ?_ }
  · intro j fit
    exact (congrArg UInt8.ofBitVec (run.frame _ (text.writableNever _ (.inl ⟨j, fit, rfl⟩)))).trans
      (text.loaded.wrapper j fit)
  · intro j fit
    exact (congrArg UInt8.ofBitVec (run.frame _ (text.writableNever _ (.inr (.inl ⟨j, fit, rfl⟩))))).trans
      (text.loaded.add j fit)
  · intro j fit
    exact (congrArg UInt8.ofBitVec (run.frame _ (text.writableNever _ (.inr (.inr (.inl ⟨j, fit, rfl⟩)))))).trans
      (text.loaded.double j fit)
  · intro op j fit
    exact (congrArg UInt8.ofBitVec
      (run.frame _ (text.writableNever _ (.inr (.inr (.inr (.inl ⟨op, j, fit, rfl⟩))))))).trans
      (text.loaded.addField op j fit)
  · intro op j fit
    exact (congrArg UInt8.ofBitVec
      (run.frame _ (text.writableNever _ (.inr (.inr (.inr (.inr ⟨op, j, fit, rfl⟩))))))).trans
      (text.loaded.doubleField op j fit)
  · intro i
    have owned := text.coefficientOwned _ (caller_region_contains_offset _ text.coefficientValid i.val i.isLt)
    exact (congrArg UInt8.ofBitVec (run.frame _ (exclusive _ owned))).trans (text.coefficientBytes i)

theorem BasePoint.transfer {base scope s t physical} (point : BasePoint base scope s physical)
    {events} (run : Replay scope s events t) (exclusive : ∀ p, scope.shared p → ¬scope.exclusive p) :
    BasePoint base scope t physical := by
  refine { point with bytes := ?_ }
  intro i
  have owned := point.owned _ (caller_region_contains_offset _ point.valid i.val i.isLt)
  exact (congrArg UInt8.ofBitVec (run.frame _ (exclusive _ owned))).trans (point.bytes i)

open Crypto.Ed25519.PointMul.X86_64 (borrow shared)

theorem slice_members {profile base scope initial} (c : EntryInput profile base scope initial)
    (off len : Nat) (fits : off + len ≤ 1712) (p : Val)
    (inside : (regionSlice (frame initial) off len).Contains p) : scope.exclusive p :=
  c.frameOwned p (c.framePart off len fits p inside)

theorem slice_shared_disjoint {profile base scope initial} (c : EntryInput profile base scope initial)
    (off len : Nat) (fits : off + len ≤ 1712) (p : Val)
    (inside : (regionSlice (frame initial) off len).Contains p) : ¬scope.shared p :=
  fun h => c.sharedStable p h (slice_members c off len fits p inside)

theorem borrow_refines {profile base scope initial} (c : EntryInput profile base scope initial)
    (slot : Slot) (s : Cpu) (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true)
    (text : Text base scope (childEntry slot.stage s) c.physical)
    (point : BasePoint base scope (childEntry slot.stage s) c.physical) :
    let child := childEntry slot.stage s
    (∀ p, (borrow (address base) child).protected p → scope.protected p) ∧
      (∀ p, (borrow (address base) child).exclusive p → scope.exclusive p) := by
  obtain ⟨stack, ret, scalar, input, output⟩ := regions slot base initial s parentStack pc live target
  have scalarFits : 1176 + slot.scalar + 32 ≤ 1712 := by cases slot <;> decide
  have writable : ∀ p, (borrow (address base) (childEntry slot.stage s)).exclusive p →
      scope.exclusive p := by
    intro p h
    rcases h with h | h
    · exact slice_members c 8 1160 (by decide) p (stack ▸ h)
    · exact slice_members c 1528 128 (by decide) p (output ▸ h)
  refine ⟨?_, writable⟩
  intro p h
  rcases h with (h | h | h | h | h) | h
  · exact .inl (text.owned p h)
  · exact .inl (text.coefficientOwned p h)
  · exact .inr (slice_members c 1168 8 (by decide) p (ret ▸ h))
  · exact .inr (slice_members c _ 32 scalarFits p (scalar ▸ h))
  · exact .inl (point.owned p (input ▸ h))
  · exact .inr (writable p h)

set_option maxHeartbeats 4000000 in
def childCall {profile base scope initial} (c : EntryInput profile base scope initial)
    (slot : Slot) (s : Cpu) (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true)
    (returnWord : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
      base + BitVec.ofNat 64 (stageSite slot.stage + 5))
    (text : Text base scope (childEntry slot.stage s) c.physical)
    (point : BasePoint base scope (childEntry slot.stage s) c.physical) : Call (address base) := by
  let t := childEntry slot.stage s
  have shape := dispatch_shape slot base s pc live target
  have entry := shape.1
  have childStack := shape.2.1
  have alive := shape.2.2.1
  have geometry := regions slot base initial s parentStack pc live target
  have stack := geometry.1
  have ret := geometry.2.1
  have scalar := geometry.2.2.1
  have input := geometry.2.2.2.1
  have output := geometry.2.2.2.2
  change stackRegion t = _ at stack
  change returnRegion t = _ at ret
  change scalarRegion t = _ at scalar
  change inputRegion t = _ at input
  change outputRegion t = _ at output
  have scalarFits : 1176 + slot.scalar + 32 ≤ 1712 := by cases slot <;> decide
  have spEq : t.regs.get .rsp = initial.regs.get .rsp - 544#64 := by
    rw [show t.regs.get .rsp = _ from childStack, parentStack, BitVec.sub_sub]
    rfl
  have subtraction (n : Nat) (small : n ≤ 1712) : n ≤ (initial.regs.get .rsp).toNat :=
    small.trans c.stackSpace
  have slotCanonical : canonical (base + BitVec.ofNat 64 (stageSite slot.stage + 5)) = true :=
    c.canonical _ (c.ownsText _ (by cases slot <;> decide +kernel))
  have apart (off len : Nat) (format : off + len ≤ 1712)
      (afterReturn : 1176 ≤ off ∨ off + len ≤ 1168)
      (beforeScalar : off + len ≤ 1176 + slot.scalar ∨ 1176 + slot.scalar + 32 ≤ off)
      (p : Val) (here : (regionSlice (frame initial) off len).Contains p) : ¬shared (address base) t p := by
    rintro (code | coefficient | returnByte | scalarByte | inputByte)
    · exact slice_shared_disjoint c off len format p here (text.owned p code)
    · exact slice_shared_disjoint c off len format p here (text.coefficientOwned p coefficient)
    · rcases afterReturn with h | h
      · exact regionSlices_disjoint _ 1168 8 off len c.frameValid h format p ⟨ret ▸ returnByte, here⟩
      · exact regionSlices_disjoint _ off len 1168 8 c.frameValid h (by change 1176 ≤ 1712; decide) p ⟨here, ret ▸ returnByte⟩
    · rcases beforeScalar with h | h
      · exact regionSlices_disjoint _ off len _ 32 c.frameValid h scalarFits p ⟨here, scalar ▸ scalarByte⟩
      · exact regionSlices_disjoint _ _ 32 off len c.frameValid h format p ⟨scalar ▸ scalarByte, here⟩
    · exact slice_shared_disjoint c off len format p here (point.owned p (input ▸ inputByte))
  have protectedBytes := (borrow_refines c slot s parentStack pc live target text point).1
  refine {
    cpu := t
    auth := c.physical
    entry := entry
    live := alive
    text := text.loaded
    exec := text.executable
    wrapperFits := text.wrapperValid
    addFits := text.addValid
    doubleFits := text.doubleValid
    addFieldFits := text.addFields
    doubleFieldFits := text.doubleFields
    coefficientFits := text.coefficientValid
    inputFits := input.symm ▸ point.valid
    scalarFits := scalar.symm ▸ regionSlice_valid _ _ _ c.frameValid scalarFits
    outputFits := output.symm ▸ regionSlice_valid _ 1528 128 c.frameValid (by change 1656 ≤ 1712; decide)
    returnFits := ret.symm ▸ regionSlice_valid _ 1168 8 c.frameValid (by change 1176 ≤ 1712; decide)
    stackFits := ?_
    stackAligned := ?_
    addAligned := text.align
    outputAligned := ?_
    returnPC := returnWord.symm ▸ slotCanonical
    addresses := fun p h => c.canonical p (protectedBytes p h)
    stackShared := fun p h => apart 8 1160 (by decide) (.inr (by decide))
      (.inl (by omega)) p (stack ▸ h)
    outputShared := fun p h => apart 1528 128 (by decide) (.inl (by decide))
      (.inr (by cases slot <;> decide)) p (output ▸ h)
    stackOutput := ?_
    stackRead := fun p h => c.readFrame p (c.framePart 8 1160 (by decide) p (stack ▸ h))
    stackWrite := fun p h => c.writeFrame p (c.framePart 8 1160 (by decide) p (stack ▸ h))
    returnRead := fun p h => c.readFrame p (c.framePart 1168 8 (by decide) p (ret ▸ h))
    inputRead := fun p h => point.admitted p (input ▸ h)
    scalarRead := fun p h => c.readFrame p (c.framePart _ 32 scalarFits p (scalar ▸ h))
    coefficientRead := text.coefficientRead
    outputWrite := fun p h => c.writeFrame p (c.framePart 1528 128 (by decide) p (output ▸ h))
    inputValid := ?_
    coefficientLoaded := text.coefficientBytes }
  · rw [spEq, BitVec.toNat_sub_of_le (subtraction 544 (by decide))]
    change 1160 ≤ (initial.regs.get .rsp).toNat - 544
    have := c.stackSpace
    omega
  · rw [spEq, BitVec.toNat_sub_of_le (subtraction 544 (by decide))]
    change ((initial.regs.get .rsp).toNat - 544) % 16 = 8
    have := c.stackSpace
    have := c.stackAligned
    omega
  · rw [output, show regionSlice (frame initial) 1528 128 = _ from
      stackRegion_slice (initial.regs.get .rsp) 1712 1528 128 (by decide)]
    change (initial.regs.get .rsp - 184#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le (subtraction 184 (by decide))]
    change ((initial.regs.get .rsp).toNat - 184) % 8 = 0
    have := c.stackSpace
    have := c.stackAligned
    omega
  · rw [stack, output]
    exact regionSlices_disjoint _ 8 1160 1528 128 c.frameValid (by decide) (by change 1656 ≤ 1712; decide)
  · have value : pointAt t (inputRegion t).base = basePointBytes := by
      rw [input]
      apply Vector.ext
      intro j inside
      simpa only [pointAt, Vector.getElem_ofFn] using point.bytes ⟨j, inside⟩
    rw [value]
    exact basePointBytes_formed

end Crypto.Ed25519.Sign.X86_64.Multiply

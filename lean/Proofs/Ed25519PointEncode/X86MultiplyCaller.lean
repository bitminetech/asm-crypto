import Proofs.Ed25519PointEncode.X86FieldAreas

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)

local notation "mulImage" => Crypto.Ed25519.FePow.X86_64.childInstructions
local notation "mulCode" => Crypto.Ed25519.FeMul.X86_64.codeRegion
local notation "mulLink" => Crypto.Ed25519.FeMul.X86_64.stackRegion
local notation "mulScratch" => Crypto.Ed25519.FeMul.X86_64.scratchRegion
local notation "mulLeft" => Crypto.Ed25519.FeMul.X86_64.leftAddr
local notation "mulRight" => Crypto.Ed25519.FeMul.X86_64.rightAddr
local notation "mulOutput" => Crypto.Ed25519.FeMul.X86_64.resultAddr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
def multiplyCaller {base : Val} {c : Invocation base} {s : Cpu}
    (aligned : PowerAlignment c) (x : Bool) (tail : FieldTail c (multiplyStage x) s) :
    Crypto.Ed25519.FeMul.X86_64.Standard.Invocation (multiplyBase base) := by
  let u := (multiplyStage x).called s
  have left := multiplyLeft x tail
  have right := multiplyRight x tail
  have result := multiplyOutput x tail
  have scratch := multiplyScratch x tail
  have link := tail.linkArea
  have bytes : byteLength mulImage = 554 := by decide +kernel
  have codeShape : (⟨multiplyBase base, byteLength mulImage⟩ : Region) = mulCode (multiplyBase base) := by
    rw [bytes]
    rfl
  have scopeCode : Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase base) =
      mulCode (multiplyBase base) := by
    unfold Crypto.Ed25519.FePow.X86_64.multiplierArea Crypto.Ed25519.FeMul.X86_64.codeRegion
    rw [bytes]
    congr 1
    simp only [powerBase, multiplyBase, BitVec.add_assoc]
    rfl
  have codeValid : (mulCode (multiplyBase base)).Valid := scopeCode ▸ c.multiplierFits
  have held p (h : (mulCode (multiplyBase base)).Contains p) : readFootprint base c.cpu p :=
    .inr (.inr (.inl (scopeCode.symm ▸ h)))
  have landing : u.rip = multiplyBase base := by
    have effect := tail.calledView.pc
    cases x <;> exact effect
  have spanLeft : pointOffset x + 32 ≤ (inputRegion c.cpu).bytes := by
    change pointOffset x + 32 ≤ 128
    cases x <;> decide
  have spanOut : looseOffset x + 32 ≤ 392 := by cases x <;> decide
  have leftInside p (h : (fieldRegion (mulLeft u)).Contains p) :
      (inputRegion c.cpu).Contains p := slice_inside c.inputFits spanLeft (by decide) p (left ▸ h)
  have outputInside p (h : (fieldRegion (mulOutput u)).Contains p) :
      (stackRegion c.cpu).Contains p := stackSliceInside c spanOut (by decide) p (result ▸ h)
  have linkInside p (h : (mulLink u).Contains p) :
      (stackRegion c.cpu).Contains p := stackSliceInside c (by decide) (by decide) p (link ▸ h)
  have scratchInside p (h : (mulScratch u).Contains p) :
      (stackRegion c.cpu).Contains p := stackSliceInside c (by decide) (by decide) p (scratch ▸ h)
  have rightInside p (h : (fieldRegion (mulRight u)).Contains p) :
      (stackRegion c.cpu).Contains p := stackSliceInside c (by decide) (by decide) p (right ▸ h)
  have leftHeld p (h : (inputRegion c.cpu).Contains p) : readFootprint base c.cpu p :=
    .inr (.inr (.inr (.inr (.inr (.inr h)))))
  have canonicalStack p (h : (stackRegion c.cpu).Contains p) : canonical p = true :=
    c.addresses p (.inr (.inl h))
  refine {
    cpu := u
    authority := c.auth
    pc := landing
    code := tail.callKeepsCode codeValid rfl bytes.symm held tail.multiply
    live := tail.calledView.live
    stackAligned := tail.callAligned aligned
    resultAligned := ?_
    leftAligned := ?_
    rightAligned := ?_
    returnCanonical := tail.returnCanonical
    codeExtent := codeValid
    linkExtent := link.symm ▸ stackSliceValid c (by decide) (by decide)
    resultExtent := result.symm ▸ stackSliceValid c spanOut (by decide)
    leftExtent := left.symm ▸ slice_valid c.inputFits spanLeft (by decide)
    rightExtent := right.symm ▸ stackSliceValid c (by decide) (by decide)
    scratchExtent := scratch.symm ▸ stackSliceValid c (by decide) (by decide)
    scratchCode := fun p h => c.stackShared p (scratchInside p h.1) (held p h.2)
    scratchLink := ?_
    scratchLeft := fun p h => c.stackShared p (scratchInside p h.1) (leftHeld p (leftInside p h.2))
    scratchRight := ?_
    scratchOutput := ?_
    separatesCode := fun p h => c.stackShared p (outputInside p h.1) (held p h.2)
    separatesLink := ?_
    codeAccess := fun _ h => codeRegionAccess c.multiplierCode (codeShape.symm ▸ h)
    linkAccess := fun p h => ⟨canonicalStack p (linkInside p h), c.stackRead p (linkInside p h)⟩
    leftAccess := fun p h => ⟨c.addresses p (.inl (leftHeld p (leftInside p h))), c.inputRead p (leftInside p h)⟩
    rightAccess := fun p h => ⟨canonicalStack p (rightInside p h), c.stackRead p (rightInside p h)⟩
    scratchRead := fun p h => ⟨canonicalStack p (scratchInside p h), c.stackRead p (scratchInside p h)⟩
    scratchWrite := fun p h => ⟨canonicalStack p (scratchInside p h), c.stackWrite p (scratchInside p h)⟩
    writable := fun p h => ⟨canonicalStack p (outputInside p h), c.stackWrite p (outputInside p h)⟩
    separateLeft := fun p h => c.stackShared p (outputInside p h.1) (leftHeld p (leftInside p h.2))
    separateRight := ?_ }
  · change (fieldRegion (mulOutput u)).base.toNat % 8 = 0
    rw [result]
    exact stackSliceAligned c aligned _ _ (by cases x <;> decide)
  · change (fieldRegion (mulLeft u)).base.toNat % 8 = 0
    rw [left]
    exact alignedOffset _ _ aligned.input (by cases x <;> decide)
  · change (fieldRegion (mulRight u)).base.toNat % 8 = 0
    rw [right]
    exact stackSliceAligned c aligned _ _ (by decide)
  · rw [scratch, link]
    exact disjointSlices c.stackValid (by simp [stackRegion]) (by simp [stackRegion]) (by decide) (by decide) (by decide)
  · rw [scratch, right]
    exact disjointSlices c.stackValid (by simp [stackRegion]) (by simp [stackRegion]) (by decide) (by decide) (by decide)
  · rw [scratch, result]
    exact disjointSlices c.stackValid (by simp [stackRegion]) spanOut (by decide) (by decide) (by cases x <;> decide)
  · rw [result, link]
    intro p h
    exact disjointSlices (lo := 232) (lowCount := 8) (hi := looseOffset x) (highCount := 32)
      c.stackValid (by simp [stackRegion]) spanOut (by decide) (by decide) (by cases x <;> decide) p h.symm
  · rw [result, right]
    intro p h
    exact disjointSlices (lo := 240) (lowCount := 32) (hi := looseOffset x) (highCount := 32)
      c.stackValid (by simp [stackRegion]) spanOut (by decide) (by decide) (by cases x <;> decide) p h.symm

end Crypto.Ed25519.PointEncode.X86_64

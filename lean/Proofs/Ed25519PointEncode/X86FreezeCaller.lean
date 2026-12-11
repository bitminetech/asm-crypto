import Proofs.Ed25519PointEncode.X86FieldAreas

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (slice disjointSlices)

local notation "freezeImage" => Crypto.Ed25519.Freeze.x86Instructions
local notation "freezeCode" => Crypto.Ed25519.Freeze.X86_64.Standard.codeRegion
local notation "freezeReturn" => Crypto.Ed25519.Freeze.X86_64.Standard.stackRegion
local notation "freezeInput" => Crypto.Ed25519.Freeze.X86_64.inputAddr
local notation "freezeOutput" => Crypto.Ed25519.Freeze.X86_64.resultAddr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
def freezeCaller {base : Val} {c : Invocation base} {s : Cpu}
    (aligned : PowerAlignment c) (x : Bool) (tail : FieldTail c (freezeStage x) s) :
    Crypto.Ed25519.Freeze.X86_64.Standard.Invocation (freezeBase base) := by
  let u := (freezeStage x).called s
  have source := freezeSource x tail
  have result := freezeDestination x tail
  have link : freezeReturn u = slice (stackRegion c.cpu) 232 8 := tail.linkArea
  have bytes : byteLength freezeImage = 144 := by decide +kernel
  have codeShape : (⟨freezeBase base, byteLength freezeImage⟩ : Region) = freezeCode (freezeBase base) := by
    rw [bytes]
    rfl
  have codeValid : (freezeCode (freezeBase base)).Valid := codeShape ▸ c.freezeFits
  have held p (h : (freezeCode (freezeBase base)).Contains p) : readFootprint base c.cpu p :=
    .inr (.inr (.inr (.inl (codeShape.symm ▸ h))))
  have landing : u.rip = freezeBase base := by
    have effect := tail.calledView.pc
    cases x <;> exact effect
  have spanIn : looseOffset x + 32 ≤ 392 := by cases x <;> decide
  have spanOut : canonicalOffset x + 32 ≤ 392 := by cases x <;> decide
  have sourceInside p (h : (fieldRegion (freezeInput u)).Contains p) :
      (stackRegion c.cpu).Contains p := stackSliceInside c spanIn (by decide) p (source ▸ h)
  have resultInside p (h : (fieldRegion (freezeOutput u)).Contains p) :
      (stackRegion c.cpu).Contains p := stackSliceInside c spanOut (by decide) p (result ▸ h)
  have returnInside p (h : (freezeReturn u).Contains p) :
      (stackRegion c.cpu).Contains p := stackSliceInside c (by decide) (by decide) p (link ▸ h)
  have canonicalStack p (h : (stackRegion c.cpu).Contains p) : canonical p = true :=
    c.addresses p (.inr (.inl h))
  refine {
    cpu := u
    authority := c.auth
    pc := landing
    code := tail.callKeepsCode codeValid rfl bytes.symm held tail.freeze
    live := tail.calledView.live
    stackAligned := tail.callAligned aligned
    resultAligned := ?_
    inputAligned := ?_
    returnCanonical := tail.returnCanonical
    codeExtent := codeValid
    linkExtent := link.symm ▸ stackSliceValid c (by decide) (by decide)
    resultExtent := result.symm ▸ stackSliceValid c spanOut (by decide)
    inputExtent := source.symm ▸ stackSliceValid c spanIn (by decide)
    separatesInput := ?_
    separatesCode := fun p h => c.stackShared p (resultInside p h.1) (held p h.2)
    separatesLink := ?_
    codeAccess := fun _ h => codeRegionAccess c.freezeCode (codeShape.symm ▸ h)
    linkAccess := fun p h => ⟨canonicalStack p (returnInside p h), c.stackRead p (returnInside p h)⟩
    inputAccess := fun p h => ⟨canonicalStack p (sourceInside p h), c.stackRead p (sourceInside p h)⟩
    writable := fun p h => ⟨canonicalStack p (resultInside p h), c.stackWrite p (resultInside p h)⟩ }
  · change (fieldRegion (freezeOutput u)).base.toNat % 8 = 0
    rw [result]
    exact stackSliceAligned c aligned _ _ (by cases x <;> decide)
  · change (fieldRegion (freezeInput u)).base.toNat % 8 = 0
    rw [source]
    exact stackSliceAligned c aligned _ _ (by cases x <;> decide)
  · rw [result, source]
    apply disjointSlices c.stackValid spanOut spanIn (by decide) (by decide)
    cases x <;> decide
  · rw [result, link]
    intro p h
    exact disjointSlices (lo := 232) (lowCount := 8) (hi := canonicalOffset x) (highCount := 32)
      c.stackValid (by simp [stackRegion]) spanOut (by decide) (by decide) (by cases x <;> decide) p h.symm

end Crypto.Ed25519.PointEncode.X86_64

import Proofs.KzgComputeKzgProof.ARMEncodeImage

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.ComputeKzgProof.ARM64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Arm64 (State)

variable {rom : Region → Prop} {base : Word} {s u : State} {n : Nat} {c : Invocation rom base s n}
    (image : EncodeLoaded c) (h : AtCall c u) (a : EncodeArgs base s u n)

include image h a in
theorem encode_route : Delegated (scope rom base s n) (Crypto.Kzg.FrToBytes.ARM64.scope (encodeBase base) u) := by
  have l := image u h.fixed a.pc
  have reg := encode_regions a
  have valid := h.ready
  have inside := encode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom base s r := .inr (.inr hr)
  constructor
  · intro p hp
    rcases hp with hp | hp | hp | hp | hp
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.codeROM),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.canonicalROM),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.multiplyROM),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    · rw [reg.1] at hp
      exact (.inr (.inr (.inl (valid.value_inside p hp))))
  · intro p hp
    rcases hp with hp | hp
    · exact .inl (inside p hp)
    · rw [reg.2] at hp
      exact (.inr (.inr (.inr hp)))

def encodeCaller (image : EncodeLoaded c) (h : AtCall c u) (a : EncodeArgs base s u n) :
    Crypto.Kzg.FrToBytes.ARM64.Invocation (encodeBase base) := by
  have l := image u h.fixed a.pc
  have reg := encode_regions a
  have valid := h.ready
  have inside := encode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom base s r := .inr (.inr hr)
  have si : (Crypto.Kzg.FrToBytes.ARM64.stackRegion u).Disjoint (Crypto.Kzg.FrToBytes.ARM64.inputRegion u) := by
    rw [reg.1]
    exact fun p hp => c.mapping.stackStorage p ⟨inside p hp.1,valid.value_inside p hp.2⟩
  have so : (Crypto.Kzg.FrToBytes.ARM64.stackRegion u).Disjoint (Crypto.Kzg.FrToBytes.ARM64.outputRegion u) := by
    rw [reg.2]
    exact fun p hp => c.mapping.stackAnswer p ⟨inside p hp.1,hp.2⟩
  have oi : (Crypto.Kzg.FrToBytes.ARM64.outputRegion u).Disjoint (Crypto.Kzg.FrToBytes.ARM64.inputRegion u) := by
    rw [reg.1,reg.2]
    exact fun p hp => valid.answerScratch p ⟨hp.1,valid.value_inside p hp.2⟩
  have mask := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask h.align
  exact {
    cpu := u
    live := h.live
    pc := a.pc
    image := l.image
    canonicalImage := l.canonicalImage
    multiplyImage := l.multiplyImage
    returnAligned := h.link
    stackAligned := beq_iff_eq.mpr mask
    inputAligned := by rw [reg.1]; exact valid.value_aligned
    constantAligned := l.constantAligned
    codeValid := c.mapping.constantsValid _ (listed _ l.codeROM)
    canonicalValid := c.mapping.constantsValid _ (listed _ l.canonicalROM)
    multiplyValid := c.mapping.constantsValid _ (listed _ l.multiplyROM)
    constantsValid := c.mapping.constantsValid _ (listed _ l.constantsROM)
    stackValid := stackRegion_valid _ 256 (Nat.le_trans (by decide) h.room)
    inputValid := by rw [reg.1]; exact valid.value_valid
    outputValid := by rw [reg.2]; exact valid.answer
    stackCode := fun p hp => c.mapping.constantsApart _ (listed _ l.codeROM) p (.inl (inside p hp.1)) hp.2
    stackCanonical := fun p hp => c.mapping.constantsApart _ (listed _ l.canonicalROM) p (.inl (inside p hp.1)) hp.2
    stackMultiply := fun p hp => c.mapping.constantsApart _ (listed _ l.multiplyROM) p (.inl (inside p hp.1)) hp.2
    stackConstants := fun p hp => c.mapping.constantsApart _ (listed _ l.constantsROM) p (.inl (inside p hp.1)) hp.2
    outputInput := oi
    stackInput := si
    stackOutput := so
    outputCode := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.codeROM) p (.inr (.inr (.inr hp.1))) hp.2
    outputCanonical := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.canonicalROM) p (.inr (.inr (.inr hp.1))) hp.2
    outputMultiply := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.multiplyROM) p (.inr (.inr (.inr hp.1))) hp.2
    outputConstants := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.constantsROM) p (.inr (.inr (.inr hp.1))) hp.2
    readInput := by rw [reg.1]; exact fun p hp => h.read p (.inr (.inr (.inl (valid.value_inside p hp))))
    readConstants := fun p hp => h.read p (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    readStack := fun p hp => h.read p (.inr (.inl (inside p hp)))
    writeStack := fun p hp => h.write p (.inl (inside p hp))
    writeOutput := by rw [reg.2]; exact fun p hp => h.write p (.inr (.inr (.inr hp)))
    constantsMatch := l.constantsMatch
    inverseMatch := l.inverseMatch
  }

end Crypto.Kzg.ComputeKzgProof.ARM64

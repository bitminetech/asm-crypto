import Proofs.KzgComputeKzgProof.X86EncodeImage

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.ComputeKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open X86 (Cpu Val)

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat} {c : Invocation rom profile base s n}
    (image : EncodeLoaded c) (h : AtCall c u) (a : EncodeArgs base s u n)

include image h a in
theorem encode_route : Delegated (scope rom profile base s n) (Crypto.Kzg.FrToBytes.X86_64.scope (encodeBase base) u) := by
  have l := image u h.fixed a.pc
  have reg := encode_regions a
  have valid := h.ready
  have inside := encode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom profile base s r := .inr (.inr (.inl hr))
  constructor
  · intro p hp
    rcases hp with ⟨i,hp⟩ | hp | hp | hp
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ (l.imagesROM i)),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    · exact (.inr (.inl (h.parent.link_inside h.stack p hp)))
    · rw [reg.1] at hp
      exact (.inr (.inr (.inl (valid.value_inside p hp))))
  · intro p hp
    rcases hp with hp | hp
    · exact .inl (inside p hp)
    · rw [reg.2] at hp
      exact (.inr (.inr (.inr hp)))

def encodeCaller (image : EncodeLoaded c) (h : AtCall c u) (a : EncodeArgs base s u n) :
    Crypto.Kzg.FrToBytes.X86_64.Invocation (encodeBase base) := by
  have l := image u h.fixed a.pc
  have reg := encode_regions a
  have valid := h.ready
  have inside := encode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom profile base s r := .inr (.inr (.inl hr))
  have si : (Crypto.Kzg.FrToBytes.X86_64.wideStack u).Disjoint (Crypto.Kzg.FrToBytes.X86_64.inputRegion u) := by
    rw [reg.1]
    exact fun p hp => c.mapping.stackStorage p ⟨((encode_wide h).2) p hp.1,valid.value_inside p hp.2⟩
  have so : (Crypto.Kzg.FrToBytes.X86_64.wideStack u).Disjoint (Crypto.Kzg.FrToBytes.X86_64.outputRegion u) := by
    rw [reg.2]
    exact fun p hp => c.mapping.stackAnswer p ⟨((encode_wide h).2) p hp.1,hp.2⟩
  have oi : (Crypto.Kzg.FrToBytes.X86_64.outputRegion u).Disjoint (Crypto.Kzg.FrToBytes.X86_64.inputRegion u) := by
    rw [reg.1,reg.2]
    exact fun p hp => valid.answerScratch p ⟨hp.1,valid.value_inside p hp.2⟩
  exact {
    cpu := u
    authority := c.authority
    pc := a.pc
    live := h.live
    images := l.images
    stackAlign := h.align
    inputAlign := by rw [reg.1]; exact valid.value_aligned
    constantAlign := l.constantAlign
    stackValid := (encode_wide h).1
    imageValid := fun i => c.mapping.constantsValid _ (listed _ (l.imagesROM i))
    inputValid := by rw [reg.1]; exact valid.value_valid
    outputValid := by rw [reg.2]; exact valid.answer
    constantsValid := c.mapping.constantsValid _ (listed _ l.constantsROM)
    outputInput := oi
    stackInput := si
    stackOutput := so
    stackConstants := fun p hp => c.mapping.constantsApart _ (listed _ l.constantsROM) p (.inl (((encode_wide h).2) p hp.1)) hp.2
    stackImages := fun i => fun p hp => c.mapping.constantsApart _ (listed _ (l.imagesROM i)) p (.inl (((encode_wide h).2) p hp.1)) hp.2
    outputImages := fun i => by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ (l.imagesROM i)) p (.inr (.inr (.inr hp.1))) hp.2
    outputConstants := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.constantsROM) p (.inr (.inr (.inr hp.1))) hp.2
    imageRights := l.imageRights
    readInput := by rw [reg.1]; exact fun p hp => c.readable p (.inr (.inr (.inl (valid.value_inside p hp))))
    readConstants := fun p hp => c.readable p (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    readStack := fun p hp => c.readable p (.inr (.inl (((encode_wide h).2) p hp)))
    writeStack := fun p hp => c.writable p (.inl (inside p hp))
    writeOutput := by rw [reg.2]; exact fun p hp => c.writable p (.inr (.inr (.inr hp)))
    returnCanonical := h.link
    modulusImage := l.modulusImage
    inverseImage := l.inverseImage
  }

end Crypto.Kzg.ComputeKzgProof.X86_64

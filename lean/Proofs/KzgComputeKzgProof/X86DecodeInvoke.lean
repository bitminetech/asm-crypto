import Proofs.KzgComputeKzgProof.X86DecodeImage

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.ComputeKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open X86 (Cpu Val)

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat} {c : Invocation rom profile base s n}
    (image : DecodeLoaded c) (h : AtCall c u) (a : DecodeArgs base s u n)

include image h a in
theorem decode_route : Delegated (scope rom profile base s n) (Crypto.Kzg.FrFromBytes.X86_64.scope (decodeBase base) u) := by
  have l := image u h.fixed a.pc
  have reg := decode_regions a
  have valid := h.ready
  have inside := decode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom profile base s r := .inr (.inr (.inl hr))
  constructor
  · intro p hp
    rcases hp with hp | hp | hp | hp | hp | hp
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.codeROM),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.calleeROM),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    · exact (.inr (.inl (h.parent.link_inside h.stack p hp)))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.radixROM),hp⟩))))
    · rw [reg.1] at hp
      exact (.inl (.inr (.inr (.inl hp))))
  · intro p hp
    rcases hp with hp | hp
    · exact .inl (inside p hp)
    · rw [reg.2] at hp
      exact (.inr (.inl (valid.scalar_inside p hp)))

def decodeCaller (image : DecodeLoaded c) (h : AtCall c u) (a : DecodeArgs base s u n) :
    Crypto.Kzg.FrFromBytes.X86_64.Invocation (decodeBase base) := by
  have l := image u h.fixed a.pc
  have reg := decode_regions a
  have valid := h.ready
  have inside := decode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom profile base s r := .inr (.inr (.inl hr))
  have si : (Crypto.Kzg.FrFromDigest.X86_64.wideStack u).Disjoint (Crypto.Kzg.FrFromBytes.X86_64.inputRegion u) := by
    rw [reg.1]
    exact fun p hp => c.mapping.stackEncoded p ⟨((decode_wide h).2) p hp.1,hp.2⟩
  have so : (Crypto.Kzg.FrFromDigest.X86_64.wideStack u).Disjoint (Crypto.Kzg.FrFromBytes.X86_64.outputRegion u) := by
    rw [reg.2]
    exact fun p hp => c.mapping.stackStorage p ⟨((decode_wide h).2) p hp.1,valid.scalar_inside p hp.2⟩
  have oi : (Crypto.Kzg.FrFromBytes.X86_64.outputRegion u).Disjoint (Crypto.Kzg.FrFromBytes.X86_64.inputRegion u) := by
    rw [reg.1,reg.2]
    exact fun p hp => valid.encodedScratch p ⟨hp.2,valid.scalar_inside p hp.1⟩
  exact {
    cpu := u
    authority := c.authority
    pc := a.pc
    live := h.live
    code := l.code
    multiplyImage := l.multiplyImage
    stackAlign := h.align
    radixAlign := l.radixAlign
    outputAlign := by rw [reg.2]; exact valid.scalar_aligned
    constantsAlign := l.constantsAlign
    stackValid := (decode_wide h).1
    codeValid := c.mapping.constantsValid _ (listed _ l.codeROM)
    calleeValid := c.mapping.constantsValid _ (listed _ l.calleeROM)
    inputValid := by rw [reg.1]; exact valid.encoded
    radixValid := c.mapping.constantsValid _ (listed _ l.radixROM)
    outputValid := by rw [reg.2]; exact valid.scalar_valid
    constantsValid := c.mapping.constantsValid _ (listed _ l.constantsROM)
    stackInput := si
    outputInput := oi
    stackRadix := fun p hp => c.mapping.constantsApart _ (listed _ l.radixROM) p (.inl (((decode_wide h).2) p hp.1)) hp.2
    stackOutput := so
    stackConstants := fun p hp => c.mapping.constantsApart _ (listed _ l.constantsROM) p (.inl (((decode_wide h).2) p hp.1)) hp.2
    stackCode := fun p hp => c.mapping.constantsApart _ (listed _ l.codeROM) p (.inl (((decode_wide h).2) p hp.1)) hp.2
    stackCallee := fun p hp => c.mapping.constantsApart _ (listed _ l.calleeROM) p (.inl (((decode_wide h).2) p hp.1)) hp.2
    outputCode := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.codeROM) p (.inr (.inl (valid.scalar_inside p hp.1))) hp.2
    outputCallee := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.calleeROM) p (.inr (.inl (valid.scalar_inside p hp.1))) hp.2
    outputConstants := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.constantsROM) p (.inr (.inl (valid.scalar_inside p hp.1))) hp.2
    codeRights := l.codeRights
    calleeRights := l.calleeRights
    outputRadix := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.radixROM) p (.inr (.inl (valid.scalar_inside p hp.1))) hp.2
    readInput := by rw [reg.1]; exact fun p hp => c.readable p (.inl (.inr (.inr (.inl hp))))
    readRadix := fun p hp => c.readable p (.inl (.inr (.inr (.inr ⟨_,(listed _ l.radixROM),hp⟩))))
    readConstants := fun p hp => c.readable p (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    readStack := fun p hp => c.readable p (.inr (.inl (((decode_wide h).2) p hp)))
    writeStack := fun p hp => c.writable p (.inl (inside p hp))
    writeOutput := by rw [reg.2]; exact fun p hp => c.writable p (.inr (.inl (valid.scalar_inside p hp)))
    returnCanonical := h.link
    radixImage := l.radixImage
    modulusImage := l.modulusImage
    inverseImage := l.inverseImage
  }

end Crypto.Kzg.ComputeKzgProof.X86_64

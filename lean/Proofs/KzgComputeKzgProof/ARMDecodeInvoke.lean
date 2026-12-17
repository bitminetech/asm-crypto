import Proofs.KzgComputeKzgProof.ARMDecodeImage

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.ComputeKzgProof.ARM64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Arm64 (State)

variable {rom : Region → Prop} {base : Word} {s u : State} {n : Nat} {c : Invocation rom base s n}
    (image : DecodeLoaded c) (h : AtCall c u) (a : DecodeArgs base s u n)

include image h a in
theorem decode_route : Delegated (scope rom base s n) (Crypto.Kzg.FrFromBytes.ARM64.scope (decodeBase base) u) := by
  have l := image u h.fixed a.pc
  have reg := decode_regions a
  have valid := h.ready
  have inside := decode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom base s r := .inr (.inr hr)
  constructor
  · intro p hp
    rcases hp with hp | hp | hp | hp | hp
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.codeROM),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.multiplyROM),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.radixROM),hp⟩))))
    · rw [reg.1] at hp
      exact (.inl (.inr (.inr (.inl hp))))
  · intro p hp
    rcases hp with hp | hp
    · exact .inl (inside p hp)
    · rw [reg.2] at hp
      exact (.inr (.inl (valid.scalar_inside p hp)))

def decodeCaller (image : DecodeLoaded c) (h : AtCall c u) (a : DecodeArgs base s u n) :
    Crypto.Kzg.FrFromBytes.ARM64.Invocation (decodeBase base) := by
  have l := image u h.fixed a.pc
  have reg := decode_regions a
  have valid := h.ready
  have inside := decode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom base s r := .inr (.inr hr)
  have si : (Crypto.Kzg.FrFromBytes.ARM64.stackRegion u).Disjoint (Crypto.Kzg.FrFromBytes.ARM64.inputRegion u) := by
    rw [reg.1]
    exact fun p hp => c.mapping.stackEncoded p ⟨inside p hp.1,hp.2⟩
  have so : (Crypto.Kzg.FrFromBytes.ARM64.stackRegion u).Disjoint (Crypto.Kzg.FrFromBytes.ARM64.outputRegion u) := by
    rw [reg.2]
    exact fun p hp => c.mapping.stackStorage p ⟨inside p hp.1,valid.scalar_inside p hp.2⟩
  have oi : (Crypto.Kzg.FrFromBytes.ARM64.outputRegion u).Disjoint (Crypto.Kzg.FrFromBytes.ARM64.inputRegion u) := by
    rw [reg.1,reg.2]
    exact fun p hp => valid.encodedScratch p ⟨hp.2,valid.scalar_inside p hp.1⟩
  have mask := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask h.align
  exact {
    cpu := u
    live := h.live
    pc := a.pc
    image := l.image
    multiplyImage := l.multiplyImage
    stackAligned := beq_iff_eq.mpr mask
    savedAligned := Crypto.Kzg.FrToBytes.ARM64.stack_aligned_sub _ 96#64 mask (by decide)
    localAligned := Crypto.Kzg.FrToBytes.ARM64.stack_aligned_sub _ 128#64 mask (by decide)
    returnAligned := h.link
    radixAligned := l.radixAligned
    outputAligned := by rw [reg.2]; exact valid.scalar_aligned
    constantAligned := l.constantAligned
    codeValid := c.mapping.constantsValid _ (listed _ l.codeROM)
    stackValid := stackRegion_valid _ 128 (Nat.le_trans (by decide) h.room)
    inputValid := by rw [reg.1]; exact valid.encoded
    radixValid := c.mapping.constantsValid _ (listed _ l.radixROM)
    outputValid := by rw [reg.2]; exact valid.scalar_valid
    multiplyValid := c.mapping.constantsValid _ (listed _ l.multiplyROM)
    constantsValid := c.mapping.constantsValid _ (listed _ l.constantsROM)
    stackInput := si
    outputInput := oi
    stackRadix := fun p hp => c.mapping.constantsApart _ (listed _ l.radixROM) p (.inl (inside p hp.1)) hp.2
    stackOutput := so
    stackCode := fun p hp => c.mapping.constantsApart _ (listed _ l.codeROM) p (.inl (inside p hp.1)) hp.2
    stackMultiply := fun p hp => c.mapping.constantsApart _ (listed _ l.multiplyROM) p (.inl (inside p hp.1)) hp.2
    stackConstants := fun p hp => c.mapping.constantsApart _ (listed _ l.constantsROM) p (.inl (inside p hp.1)) hp.2
    outputCode := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.codeROM) p (.inr (.inl (valid.scalar_inside p hp.1))) hp.2
    outputMultiply := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.multiplyROM) p (.inr (.inl (valid.scalar_inside p hp.1))) hp.2
    outputConstants := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.constantsROM) p (.inr (.inl (valid.scalar_inside p hp.1))) hp.2
    outputRadix := by rw [reg.2]; exact fun p hp => c.mapping.constantsApart _ (listed _ l.radixROM) p (.inr (.inl (valid.scalar_inside p hp.1))) hp.2
    readInput := by rw [reg.1]; exact fun p hp => h.read p (.inl (.inr (.inr (.inl hp))))
    readRadix := fun p hp => h.read p (.inl (.inr (.inr (.inr ⟨_,(listed _ l.radixROM),hp⟩))))
    readConstants := fun p hp => h.read p (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    readStack := fun p hp => h.read p (.inr (.inl (inside p hp)))
    writeStack := fun p hp => h.write p (.inl (inside p hp))
    writeOutput := by rw [reg.2]; exact fun p hp => h.write p (.inr (.inl (valid.scalar_inside p hp)))
    radixMatch := l.radixMatch
    constantsMatch := l.constantsMatch
    inverseMatch := l.inverseMatch
  }

end Crypto.Kzg.ComputeKzgProof.ARM64

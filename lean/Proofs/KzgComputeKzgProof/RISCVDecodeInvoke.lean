import Proofs.KzgComputeKzgProof.RISCVDecodeImage

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.ComputeKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.RISCV64 (CPU Addr)

variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat} {c : Invocation rom base s n}
    (image : DecodeLoaded c) (h : AtCall c u) (a : DecodeArgs base s u n)

include image h a in
theorem decode_route : Delegated (scope rom base s n) (Crypto.Kzg.FrFromBytes.RISCV64.scope (decodeBase base) u) := by
  have l := image u h.fixed a.pc
  have reg := decode_regions a
  have valid := h.ready
  have inside := decode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom base s r := .inr (.inr (.inr (.inr (.inr hr))))
  constructor
  · intro p hp
    rcases hp with ⟨i,hp⟩ | hp | hp | hp
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ (l.imagesROM i)),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.radixROM),hp⟩))))
    · rw [reg.1] at hp
      exact (.inl (.inr (.inr (.inl hp))))
  · intro p hp
    rcases hp with hp | hp
    · rw [reg.2] at hp
      exact (.inr (.inl (valid.scalar_inside p hp)))
    · exact .inl (inside p hp)

def decodeCaller (image : DecodeLoaded c) (h : AtCall c u) (a : DecodeArgs base s u n) :
    Crypto.Kzg.FrFromBytes.RISCV64.Invocation (decodeBase base) := by
  have l := image u h.fixed a.pc
  have reg := decode_regions a
  have valid := h.ready
  have inside := decode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom base s r := .inr (.inr (.inr (.inr (.inr hr))))
  have si : (Crypto.Kzg.FrFromBytes.RISCV64.stackRegion u).Disjoint (Crypto.Kzg.FrFromBytes.RISCV64.inputRegion u) := by
    rw [reg.1]
    exact fun p hp => c.mapping.stackEncoded p ⟨inside p hp.1,hp.2⟩
  have so : (Crypto.Kzg.FrFromBytes.RISCV64.stackRegion u).Disjoint (Crypto.Kzg.FrFromBytes.RISCV64.outputRegion u) := by
    rw [reg.2]
    exact fun p hp => c.mapping.stackStorage p ⟨inside p hp.1,valid.scalar_inside p hp.2⟩
  have oi : (Crypto.Kzg.FrFromBytes.RISCV64.outputRegion u).Disjoint (Crypto.Kzg.FrFromBytes.RISCV64.inputRegion u) := by
    rw [reg.1,reg.2]
    exact fun p hp => valid.encodedScratch p ⟨hp.2,valid.scalar_inside p hp.1⟩
  have apart : ∀ p, (Crypto.Kzg.FrFromBytes.RISCV64.scope (decodeBase base) u).shared p → ¬(Crypto.Kzg.FrFromBytes.RISCV64.scope (decodeBase base) u).exclusive p := by
    intro p hs he
    have own := (decode_route image h a).exclusive p he
    rcases hs with ⟨i,hp⟩ | hp | hp | hp
    · exact c.mapping.constantsApart _ (listed _ (l.imagesROM i)) p own hp
    · exact c.mapping.constantsApart _ (listed _ l.constantsROM) p own hp
    · exact c.mapping.constantsApart _ (listed _ l.radixROM) p own hp
    · exact he.elim (fun hit => oi p ⟨hit,hp⟩) (fun hit => si p ⟨hit,hp⟩)
  exact {
    cpu := u
    pc := a.pc
    image := l.image
    imageValid := fun i => c.mapping.constantsValid _ (listed _ (l.imagesROM i))
    executable := l.executable
    codeAlign := l.codeAlign
    multiplyAlign := l.multiplyAlign
    stackAlign := h.align
    returnAlign := h.link
    radixAlign := l.radixAlign
    outputAlign := by rw [reg.2]; exact valid.scalar_aligned
    constantAlign := l.constantAlign
    stackRoom := Nat.le_trans (by decide) h.room
    stackValid := stackRegion_valid _ 224 (Nat.le_trans (by decide) h.room)
    inputValid := by rw [reg.1]; exact valid.encoded
    radixValid := c.mapping.constantsValid _ (listed _ l.radixROM)
    outputValid := by rw [reg.2]; exact valid.scalar_valid
    constantValid := c.mapping.constantsValid _ (listed _ l.constantsROM)
    stackInput := si
    outputInput := oi
    stackRadix := fun p hp => c.mapping.constantsApart _ (listed _ l.radixROM) p (.inl (inside p hp.1)) hp.2
    stackOutput := so
    scopeSeparated := apart
    readInput := by rw [reg.1]; exact fun p hp => h.read p (.inl (.inr (.inr (.inl hp))))
    readRadix := fun p hp => h.read p (.inl (.inr (.inr (.inr ⟨_,(listed _ l.radixROM),hp⟩))))
    readConstants := fun p hp => h.read p (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    readStack := fun p hp => h.read p (.inr (.inl (inside p hp)))
    writeStack := fun p hp => h.write p (.inl (inside p hp))
    writeOutput := by rw [reg.2]; exact fun p hp => h.write p (.inr (.inl (valid.scalar_inside p hp)))
    radix := l.radix
    constants := l.constants
    inverse := l.inverse
  }

end Crypto.Kzg.ComputeKzgProof.RISCV64

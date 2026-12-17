import Proofs.KzgComputeKzgProof.RISCVEncodeImage

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.ComputeKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.RISCV64 (CPU Addr)

variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat} {c : Invocation rom base s n}
    (image : EncodeLoaded c) (h : AtCall c u) (a : EncodeArgs base s u n)

include image h a in
theorem encode_route : Delegated (scope rom base s n) (Crypto.Kzg.FrToBytes.RISCV64.scope (encodeBase base) u) := by
  have l := image u h.fixed a.pc
  have reg := encode_regions a
  have valid := h.ready
  have inside := encode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom base s r := .inr (.inr (.inr (.inr (.inr hr))))
  constructor
  · intro p hp
    rcases hp with ⟨i,hp⟩ | hp | hp
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ (l.imagesROM i)),hp⟩))))
    · exact (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    · rw [reg.1] at hp
      exact (.inr (.inr (.inl (valid.value_inside p hp))))
  · intro p hp
    rcases hp with hp | hp
    · rw [reg.2] at hp
      exact (.inr (.inr (.inr hp)))
    · exact .inl (inside p hp)

def encodeCaller (image : EncodeLoaded c) (h : AtCall c u) (a : EncodeArgs base s u n) :
    Crypto.Kzg.FrToBytes.RISCV64.Invocation (encodeBase base) := by
  have l := image u h.fixed a.pc
  have reg := encode_regions a
  have valid := h.ready
  have inside := encode_inside h
  have listed (r : Region) (hr : rom r) : Fixed rom base s r := .inr (.inr (.inr (.inr (.inr hr))))
  have si : (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Disjoint (Crypto.Kzg.FrToBytes.RISCV64.inputRegion u) := by
    rw [reg.1]
    exact fun p hp => c.mapping.stackStorage p ⟨inside p hp.1,valid.value_inside p hp.2⟩
  have so : (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Disjoint (Crypto.Kzg.FrToBytes.RISCV64.outputRegion u) := by
    rw [reg.2]
    exact fun p hp => c.mapping.stackAnswer p ⟨inside p hp.1,hp.2⟩
  have oi : (Crypto.Kzg.FrToBytes.RISCV64.outputRegion u).Disjoint (Crypto.Kzg.FrToBytes.RISCV64.inputRegion u) := by
    rw [reg.1,reg.2]
    exact fun p hp => valid.answerScratch p ⟨hp.1,valid.value_inside p hp.2⟩
  have apart : ∀ p, (Crypto.Kzg.FrToBytes.RISCV64.scope (encodeBase base) u).shared p → ¬(Crypto.Kzg.FrToBytes.RISCV64.scope (encodeBase base) u).exclusive p := by
    intro p hs he
    have own := (encode_route image h a).exclusive p he
    rcases hs with ⟨i,hp⟩ | hp | hp
    · exact c.mapping.constantsApart _ (listed _ (l.imagesROM i)) p own hp
    · exact c.mapping.constantsApart _ (listed _ l.constantsROM) p own hp
    · exact he.elim (fun hit => oi p ⟨hit,hp⟩) (fun hit => si p ⟨hit,hp⟩)
  exact {
    cpu := u
    pc := a.pc
    images := l.images
    fetchSuffix := l.fetchSuffix
    imageValid := fun i => c.mapping.constantsValid _ (listed _ (l.imagesROM i))
    executable := l.executable
    imageAlign := l.imageAlign
    stackAlign := h.align
    returnAlign := h.link
    inputAlign := by rw [reg.1]; exact valid.value_aligned
    constantsAlign := l.constantsAlign
    stackRoom := Nat.le_trans (by decide) h.room
    stackValid := stackRegion_valid _ 368 (Nat.le_trans (by decide) h.room)
    inputValid := by rw [reg.1]; exact valid.value_valid
    outputValid := by rw [reg.2]; exact valid.answer
    constantsValid := c.mapping.constantsValid _ (listed _ l.constantsROM)
    outputInput := oi
    stackInput := si
    stackOutput := so
    scopeSeparated := apart
    readInput := by rw [reg.1]; exact fun p hp => h.read p (.inr (.inr (.inl (valid.value_inside p hp))))
    readConstants := fun p hp => h.read p (.inl (.inr (.inr (.inr ⟨_,(listed _ l.constantsROM),hp⟩))))
    readStack := fun p hp => h.read p (.inr (.inl (inside p hp)))
    writeStack := fun p hp => h.write p (.inl (inside p hp))
    writeOutput := by rw [reg.2]; exact fun p hp => h.write p (.inr (.inr (.inr hp)))
    constants := l.constants
    inverse := l.inverse
  }

end Crypto.Kzg.ComputeKzgProof.RISCV64

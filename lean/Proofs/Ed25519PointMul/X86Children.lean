import Proofs.Ed25519PointMul.X86ChildLayout
import Proofs.Ed25519PointAdd.X86Equal
import Proofs.Ed25519PointDouble.X86Equal

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside slice_base disjointSlices)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)

set_option maxRecDepth 8192

private theorem memberOffset {r : Region} {p : Val} (h : r.Contains p) :
    ∃ j < r.bytes, p = r.base + BitVec.ofNat 64 j := by
  refine ⟨(p - r.base).toNat, ?_, (address_reconstruct r.base p).symm⟩
  have ge : r.base ≤ p := h.1
  rw [BitVec.toNat_sub_of_le ge]
  have upper := h.2
  have lower : r.base.toNat ≤ p.toNat := h.1
  omega

private theorem Call.sliceApart {base : Val} (c : Call base)
    {a al b bl : Nat} (aFits : a+al ≤ 1160) (bFits : b+bl ≤ 1160)
    (aPositive : 0 < al) (bPositive : 0 < bl) (apart : a+al ≤ b ∨ b+bl ≤ a) :
    (slice (stackRegion c.cpu) a al).Disjoint (slice (stackRegion c.cpu) b bl) := by
  rcases apart with h | h
  · exact disjointSlices c.stackValid aFits bFits aPositive bPositive h
  · intro p both
    exact disjointSlices c.stackValid bFits aFits bPositive aPositive h p both.symm

private theorem Call.sliceAlign {base : Val} (c : Call base)
    {a al : Nat} (fit : a+al ≤ 1160) (positive : 0 < al) (offset : a % 8 = 0) :
    (slice (stackRegion c.cpu) a al).base.toNat % 8 = 0 := by
  have floor := c.stackFits
  have fits : 1160#64 ≤ c.cpu.regs.get .rsp := floor
  rw [slice_base c.stackValid fit positive]
  change ((c.cpu.regs.get .rsp - 1160#64).toNat + a) % 8 = 0
  rw [BitVec.toNat_sub_of_le fits]
  change ((c.cpu.regs.get .rsp).toNat - 1160 + a) % 8 = 0
  have aligned := c.stackAligned
  omega

private theorem continuationCanonical {base : Val} (c : Call base) (ch : Child) :
    canonical (ch.continuation base) = true :=
  c.addresses _ (.inl (.inl (.inl ⟨ch.site+5, by cases ch <;> decide +kernel, rfl⟩)))

private theorem Call.coefficientAt {base : Val} (c : Call base) {t : Cpu} {events}
    (prior : NativePath base c.borrowed c.cpu events t) (i : Fin 32) :
    UInt8.ofBitVec (t.mem.read ((coefficientRegion base).base + BitVec.ofNat 64 i.val)) =
      PointAdd.X86_64.coefficientBytes[i.val]! := by
  rw [prior.keepsNonWritable _ (c.sharedNotWritable (.inr (.inl
    (caller_region_contains_offset _ c.coefficientFits i.val i.isLt))))]
  exact c.coefficientLoaded i

section PointDouble

open PointDouble.X86_64 (Invocation)

private theorem doubleCodeInside {base p : Val}
    (h : PointDouble.X86_64.textFootprint (doubleBase base) p) : textFootprint base p := by
  rcases h with h | ⟨op, h⟩
  · obtain ⟨j, fit, eq⟩ := memberOffset h
    exact .inr (.inr (.inl ⟨j, fit, eq⟩))
  · obtain ⟨j, fit, eq⟩ := memberOffset h
    exact .inr (.inr (.inr (.inr ⟨op, j, fit, eq⟩)))

def doubleCall {base : Val} (c : Call base) {s t : Cpu} {events past}
    (d : Dispatch base .double c.borrowed s t events)
    (prior : NativePath base c.borrowed c.cpu past t)
    (layout : ChildLayout c.cpu .double t)
    (valid : WellFormed (pointAt t (Child.input .double c.cpu).base))
     :
    PointDouble.X86_64.Call (doubleBase base) := by
  let text := c.keepsText prior c.text
  have scratch := layout.doubleScratch
  have input := layout.doubleIn
  have output := layout.doubleOut
  have link := layout.doubleReturn
  
  have stack := c.childStack .double layout
  have internal {off bytes : Nat} (fit : off+bytes ≤ 1160) (positive : 0 < bytes) (p : Val)
      (inside : (slice (stackRegion c.cpu) off bytes).Contains p) :
      (stackRegion c.cpu).Contains p := slice_inside c.stackValid fit positive p inside
  have protect (p : Val) (h : PointDouble.X86_64.shared (doubleBase base) t p) :
      (borrow base c.cpu).protected p := by
    rcases h with code | ⟨op, code⟩ | linkHit | inputHit
    · exact .inl (.inl (doubleCodeInside (.inl code)))
    · exact .inl (.inl (doubleCodeInside (.inr ⟨op, code⟩)))
    · rw [link] at linkHit
      exact .inr (.inl (internal (by decide) (by decide) p linkHit))
    · rw [input] at inputHit
      exact .inr (.inl (internal (by decide) (by decide) p inputHit))
  have separate {off bytes : Nat} (fit : off+bytes ≤ 1160) (positive : 0 < bytes)
      (returnApart : off+bytes ≤ 712 ∨ 720 ≤ off)
      (inputApart : off+bytes ≤ Child.inputStart .double ∨ Child.inputStart .double + 128 ≤ off)
      
      (p : Val) (inSlice : (slice (stackRegion c.cpu) off bytes).Contains p) :
      ¬PointDouble.X86_64.shared (doubleBase base) t p := by
    rintro (code | ⟨op, code⟩ | linkHit | inputHit)
    · exact c.stackShared p (internal fit positive p inSlice) (.inl (doubleCodeInside (.inl code)))
    · exact c.stackShared p (internal fit positive p inSlice) (.inl (doubleCodeInside (.inr ⟨op, code⟩)))
    · rw [link] at linkHit
      exact c.sliceApart fit (by decide) positive (by decide) returnApart p ⟨inSlice, linkHit⟩
    · rw [input] at inputHit
      exact c.sliceApart fit (by decide) positive (by decide) inputApart p ⟨inSlice, inputHit⟩
  refine {
    cpu := t
    auth := c.borrowed
    entry := d.entry
    live := d.live
    code := text.double
    wrapperCode := fun i fit => c.codeAuthority (bytes := PointDouble.X86_64.instructions)
      (addr := doubleBase base) (fun j h => .inr (.inr (.inl ⟨j, h, rfl⟩))) |>.code i fit
    child := text.doubleField
    childCode := fun op i fit => c.codeAuthority (bytes := PointDouble.X86_64.childBytes op)
      (addr := PointDouble.X86_64.childBase (doubleBase base) op)
      (fun j h => .inr (.inr (.inr (.inr ⟨op, j, h, rfl⟩)))) |>.code i fit
    wrapperFits := c.doubleFits
    childFits := c.doubleFieldFits
    inputFits := input ▸ slice_valid c.stackValid (by change _ ≤ 1160; decide) (by decide)
    outputFits := output ▸ slice_valid c.stackValid (by change _ ≤ 1160; decide) (by decide)
    returnFits := link ▸ slice_valid c.stackValid (by change _ ≤ 1160; decide) (by decide)
    stackFits := stack.2
    stackAligned := stack.1
    outputAligned := output ▸ c.sliceAlign (by decide) (by decide) (by decide)
    returnPC := d.returnWord ▸ continuationCanonical c .double
    addresses := ?_
    stackShared := fun p hp => separate (by decide) (by decide) (by decide) (by decide)  p (scratch ▸ hp)
    outputShared := fun p hp => separate (by decide) (by decide) (by decide) (by decide)  p (output ▸ hp)
    stackOutput := by rw [scratch, output]; exact c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide)
    stackRead := fun p hp => c.slotRead (by decide) (by decide) p (scratch ▸ hp)
    stackWrite := fun p hp => c.slotWrite (by decide) (by decide) p (scratch ▸ hp)
    returnRead := fun p hp => c.slotRead (by decide) (by decide) p (link ▸ hp)
    inputRead := fun p hp => c.slotRead (by decide) (by decide) p (input ▸ hp)
    outputWrite := fun p hp => c.slotWrite (by decide) (by decide) p (output ▸ hp)
    inputValid := input ▸ valid
  }
  rintro p (h | scratchHit | outHit)
  · exact c.addresses p (protect p h)
  · exact c.slotCanonical (by decide) (by decide) p (scratch ▸ scratchHit)
  · exact c.slotCanonical (by decide) (by decide) p (output ▸ outHit)

end PointDouble

section PointAdd

open PointAdd.X86_64 (Invocation)

private theorem addCodeInside {base p : Val}
    (h : PointAdd.X86_64.textFootprint (addBase base) p) : textFootprint base p := by
  rcases h with h | ⟨op, h⟩
  · obtain ⟨j, fit, eq⟩ := memberOffset h
    exact .inr (.inl ⟨j, fit, eq⟩)
  · obtain ⟨j, fit, eq⟩ := memberOffset h
    exact .inr (.inr (.inr (.inl ⟨op, j, fit, eq⟩)))

def addCall {base : Val} (c : Call base) {s t : Cpu} {events past}
    (d : Dispatch base .add c.borrowed s t events)
    (prior : NativePath base c.borrowed c.cpu past t)
    (layout : ChildLayout c.cpu .add t)
    (valid : WellFormed (pointAt t (Child.input .add c.cpu).base))
    (right : WellFormed (pointAt t (snapshot c.cpu).base)) :
    PointAdd.X86_64.Call (addBase base) := by
  let text := c.keepsText prior c.text
  have scratch := layout.addScratch
  have input := layout.addIn
  have output := layout.addOut
  have link := layout.addReturn
  have rhs := layout.addRight
  have stack := c.childStack .add layout
  have internal {off bytes : Nat} (fit : off+bytes ≤ 1160) (positive : 0 < bytes) (p : Val)
      (inside : (slice (stackRegion c.cpu) off bytes).Contains p) :
      (stackRegion c.cpu).Contains p := slice_inside c.stackValid fit positive p inside
  have protect (p : Val) (h : PointAdd.X86_64.shared (addBase base) t p) :
      (borrow base c.cpu).protected p := by
    rcases h with code | ⟨op, code⟩ | linkHit | inputHit | rightHit | coefficientHit
    · exact .inl (.inl (addCodeInside (.inl code)))
    · exact .inl (.inl (addCodeInside (.inr ⟨op, code⟩)))
    · rw [link] at linkHit
      exact .inr (.inl (internal (by decide) (by decide) p linkHit))
    · rw [input] at inputHit
      exact .inr (.inl (internal (by decide) (by decide) p inputHit))
    · rw [rhs] at rightHit
      exact .inr (.inl (internal (by decide) (by decide) p rightHit))
    · exact .inl (.inr (.inl coefficientHit))
  have separate {off bytes : Nat} (fit : off+bytes ≤ 1160) (positive : 0 < bytes)
      (returnApart : off+bytes ≤ 712 ∨ 720 ≤ off)
      (inputApart : off+bytes ≤ Child.inputStart .add ∨ Child.inputStart .add + 128 ≤ off)
      (rightApart : off+bytes ≤ 976 ∨ 1104 ≤ off)
      (p : Val) (inSlice : (slice (stackRegion c.cpu) off bytes).Contains p) :
      ¬PointAdd.X86_64.shared (addBase base) t p := by
    rintro (code | ⟨op, code⟩ | linkHit | inputHit | rightHit | coefficientHit)
    · exact c.stackShared p (internal fit positive p inSlice) (.inl (addCodeInside (.inl code)))
    · exact c.stackShared p (internal fit positive p inSlice) (.inl (addCodeInside (.inr ⟨op, code⟩)))
    · rw [link] at linkHit
      exact c.sliceApart fit (by decide) positive (by decide) returnApart p ⟨inSlice, linkHit⟩
    · rw [input] at inputHit
      exact c.sliceApart fit (by decide) positive (by decide) inputApart p ⟨inSlice, inputHit⟩
    · rw [rhs] at rightHit
      exact c.sliceApart fit (by decide) positive (by decide) rightApart p ⟨inSlice, rightHit⟩
    · exact c.stackShared p (internal fit positive p inSlice) (.inr (.inl coefficientHit))
  refine {
    cpu := t
    auth := c.borrowed
    entry := d.entry
    live := d.live
    code := text.add
    wrapperCode := fun i fit => c.codeAuthority (bytes := PointAdd.X86_64.instructions)
      (addr := addBase base) (fun j h => .inr (.inl ⟨j, h, rfl⟩)) |>.code i fit
    child := text.addField
    childCode := fun op i fit => c.codeAuthority (bytes := PointAdd.X86_64.childBytes op)
      (addr := PointAdd.X86_64.childBase (addBase base) op)
      (fun j h => .inr (.inr (.inr (.inl ⟨op, j, h, rfl⟩)))) |>.code i fit
    wrapperFits := c.addFits
    childFits := c.addFieldFits
    inputFits := input ▸ slice_valid c.stackValid (by change _ ≤ 1160; decide) (by decide)
    outputFits := output ▸ slice_valid c.stackValid (by change _ ≤ 1160; decide) (by decide)
    returnFits := link ▸ slice_valid c.stackValid (by change _ ≤ 1160; decide) (by decide)
    stackFits := stack.2
    stackAligned := stack.1
    outputAligned := output ▸ c.sliceAlign (by decide) (by decide) (by decide)
    returnPC := d.returnWord ▸ continuationCanonical c .add
    addresses := ?_
    stackShared := fun p hp => separate (by decide) (by decide) (by decide) (by decide) (by decide) p (scratch ▸ hp)
    outputShared := fun p hp => separate (by decide) (by decide) (by decide) (by decide) (by decide) p (output ▸ hp)
    stackOutput := by rw [scratch, output]; exact c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide)
    stackRead := fun p hp => c.slotRead (by decide) (by decide) p (scratch ▸ hp)
    stackWrite := fun p hp => c.slotWrite (by decide) (by decide) p (scratch ▸ hp)
    returnRead := fun p hp => c.slotRead (by decide) (by decide) p (link ▸ hp)
    inputRead := fun p hp => c.slotRead (by decide) (by decide) p (input ▸ hp)
    outputWrite := fun p hp => c.slotWrite (by decide) (by decide) p (output ▸ hp)
    inputValid := input ▸ valid
    codeAligned := c.addAligned
    rightFits := rhs ▸ slice_valid c.stackValid (by change _ ≤ 1160; decide) (by decide)
    coefficientFits := c.coefficientFits
    inputAligned := input ▸ c.sliceAlign (by decide) (by decide) (by decide)
    rightAligned := rhs ▸ c.sliceAlign (by decide) (by decide) (by decide)
    rightRead := fun p hp => c.slotRead (by decide) (by decide) p (rhs ▸ hp)
    coefficientRead := fun p hp => ⟨c.coefficientRead p hp, .inl (.inr (.inl hp))⟩
    rightValid := rhs ▸ right
    coefficientLoaded := c.coefficientAt prior
  }
  rintro p (h | scratchHit | outHit)
  · exact c.addresses p (protect p h)
  · exact c.slotCanonical (by decide) (by decide) p (scratch ▸ scratchHit)
  · exact c.slotCanonical (by decide) (by decide) p (output ▸ outHit)

end PointAdd

end Crypto.Ed25519.PointMul.X86_64

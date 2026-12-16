import Proofs.ARM64.ImportedDisclosure
import Proofs.KzgExtendedCells.X86EncodeImage
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.BatchInverse (slot)

section
variable {profile : Profile} {base : Val} {s u : Cpu} {i : Nat} (c : Invocation profile base s)
    (e : EncoderEntry profile base s u i) (im : EncoderImage base s)
include c e

theorem EncoderEntry.stack_input : (FrToBytes.X86_64.wideStack u).Disjoint (FrToBytes.X86_64.inputRegion u) :=
  fun p q => c.stackPoly p ⟨e.stack_inside c p q.1,e.input_inside c p q.2⟩
theorem EncoderEntry.stack_output : (FrToBytes.X86_64.wideStack u).Disjoint (FrToBytes.X86_64.outputRegion u) :=
  fun p q => c.stackOutput p ⟨e.stack_inside c p q.1,e.output_inside c p q.2⟩
theorem EncoderEntry.output_input : (FrToBytes.X86_64.outputRegion u).Disjoint (FrToBytes.X86_64.inputRegion u) :=
  fun p q => c.outputPoly p ⟨e.output_inside c p q.1,e.input_inside c p q.2⟩

theorem EncoderEntry.stack_off {r : Region} (l : r ∈ fixedRegions profile base s) : (FrToBytes.X86_64.wideStack u).Disjoint r :=
  fun p q => c.frameFixed r l p ⟨e.stack_inside c p q.1,q.2⟩
theorem EncoderEntry.output_off {r : Region} (l : r ∈ fixedRegions profile base s) : (FrToBytes.X86_64.outputRegion u).Disjoint r :=
  fun p q => c.outputFixed r l p ⟨e.output_inside c p q.1,q.2⟩

end

variable {profile : Profile} {base : Val} {s u : Cpu} {i : Nat}
def EncoderEntry.call (c : Invocation profile base s) (e : EncoderEntry profile base s u i) (im : EncoderImage base s) :
    FrToBytes.X86_64.Invocation (encodeBase base) where
  cpu := u
  pc := e.pc
  inputValid := by rw [e.input_eq]; exact slot_valid c.polyValid rfl e.fit
  outputValid := by rw [e.output_eq]; exact slot_valid c.outputValid rfl e.fit
  constantsValid := c.fixedValid _ constants_listed
  stackValid := e.stack_valid c
  stackInput := e.stack_input c
  stackOutput := e.stack_output c
  outputInput := e.output_input c
  inputAlign := by rw [e.input_eq]; exact slot_aligned c.polyValid rfl c.polyAligned e.fit
  live := e.live
  authority := c.authority
  images := e.loaded c
  stackAlign := e.align c
  constantAlign := im.poolAlign
  imageValid := fun r => c.fixedValid _ (encoder_image_listed r)
  stackImages := fun r => e.stack_off c (encoder_image_listed r)
  outputImages := fun r => e.output_off c (encoder_image_listed r)
  stackConstants := e.stack_off c constants_listed
  outputConstants := e.output_off c constants_listed
  returnCanonical := by
    rw [FrCanonical.X86_64.stack,e.link]
    exact (c.parentExecute.code 134 (by cases profile <;> decide +kernel)).1
  imageRights := by
    intro r p hp
    obtain ⟨j,rfl⟩ := Crypto.ARM64.Imported.disclosure_region_offset _ p hp
    exact (c.encoderExecute r).code j j.isLt
  modulusImage := e.correction c im
  inverseImage := (e.constant_word c 32 (by decide)).trans im.inverse
  readConstants := fun p h => c.readable p (.inl ⟨_,constants_listed,h⟩)
  readInput := fun p h => by
    have q := e.input_inside c p h
    exact c.readable p (.inr (.inr (.inr (.inl q))))
  readStack := fun p h => by
    have q := e.stack_inside c p h
    exact c.readable p (.inr (.inl q))
  writeStack := fun p h => by
    have q := e.stack_inside c p (owned_inside h)
    exact c.writable p (.inl q)
  writeOutput := fun p h => by
    have q := e.output_inside c p h
    exact c.writable p (.inr (.inr (.inr q)))

end Crypto.Kzg.ExtendedCells.X86_64

import Proofs.KzgExtendedCells.ARMEncodeImage
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.BatchInverse (slot)

variable {base : Word} {s u : State} {i : Nat} (c : Invocation base s)
    (e : EncoderEntry base s u i) (im : EncoderImage base s)
include c e

theorem EncoderEntry.stack_input : (FrToBytes.ARM64.stackRegion u).Disjoint (FrToBytes.ARM64.inputRegion u) :=
  fun p q => c.stackPoly p ⟨e.stack_inside c p q.1,e.input_inside c p q.2⟩
theorem EncoderEntry.stack_output : (FrToBytes.ARM64.stackRegion u).Disjoint (FrToBytes.ARM64.outputRegion u) :=
  fun p q => c.stackOutput p ⟨e.stack_inside c p q.1,e.output_inside c p q.2⟩
theorem EncoderEntry.output_input : (FrToBytes.ARM64.outputRegion u).Disjoint (FrToBytes.ARM64.inputRegion u) :=
  fun p q => c.outputPoly p ⟨e.output_inside c p q.1,e.input_inside c p q.2⟩

theorem EncoderEntry.stack_off {r : Region} (l : r ∈ fixedRegions base s) : (FrToBytes.ARM64.stackRegion u).Disjoint r :=
  fun p q => c.stackFixed r l p ⟨e.stack_inside c p q.1,q.2⟩
theorem EncoderEntry.output_off {r : Region} (l : r ∈ fixedRegions base s) : (FrToBytes.ARM64.outputRegion u).Disjoint r :=
  fun p q => c.outputFixed r l p ⟨e.output_inside c p q.1,q.2⟩

theorem EncoderEntry.aligned_link : (u.readReg64 .lr).toNat % 4 = 0 := by
  have m : base.toNat % 4 = 0 := (Crypto.ARM64.Imported.codeLoaded_iff.mp (c.code .wrapper)).1
  rw [e.link, BitVec.toNat_add]
  change ((base.toNat + 148) % 2^64) % 4 = 0
  omega

omit c e in
def EncoderEntry.call (c : Invocation base s) (e : EncoderEntry base s u i) (im : EncoderImage base s) :
    FrToBytes.ARM64.Invocation (encodeBase base) where
  cpu := u
  pc := e.pc
  inputValid := by rw [e.input_eq]; exact slot_valid c.polyValid rfl e.fit
  outputValid := by rw [e.output_eq]; exact slot_valid c.outputValid rfl e.fit
  constantsValid := c.fixedValid _ constants_listed
  stackValid := e.stack_valid c
  stackInput := e.stack_input c
  stackOutput := e.stack_output c
  outputInput := e.output_input c
  inputAligned := by rw [e.input_eq]; exact slot_aligned c.polyValid rfl c.polyAligned e.fit
  live := e.live
  image := e.loaded c .wrapper
  canonicalImage := e.loaded c .canonical
  multiplyImage := e.loaded c .multiply
  returnAligned := e.aligned_link c
  stackAligned := by simp [State.spAligned,RootsOfUnity.Qualified.ARM64.aligned_mask (e.align c)]
  constantAligned := im.poolAlign
  codeValid := c.fixedValid (FrToBytes.ARM64.codeRegion (encodeBase base)) (encoder_listed (by simp [encoderRegions]))
  stackCode := e.stack_off c (encoder_listed (by simp [encoderRegions]))
  outputCode := e.output_off c (encoder_listed (by simp [encoderRegions]))
  canonicalValid := c.fixedValid (FrToBytes.ARM64.canonicalRegion (encodeBase base)) (encoder_listed (by simp [encoderRegions]))
  stackCanonical := e.stack_off c (encoder_listed (by simp [encoderRegions]))
  outputCanonical := e.output_off c (encoder_listed (by simp [encoderRegions]))
  multiplyValid := c.fixedValid (FrToBytes.ARM64.multiplyRegion (encodeBase base)) (encoder_listed (by simp [encoderRegions]))
  stackMultiply := e.stack_off c (encoder_listed (by simp [encoderRegions]))
  outputMultiply := e.output_off c (encoder_listed (by simp [encoderRegions]))
  stackConstants := e.stack_off c constants_listed
  outputConstants := e.output_off c constants_listed
  constantsMatch := e.correction c im
  inverseMatch := e.inverse c im
  readConstants := fun p h => e.read p (.inl ⟨_,constants_listed,h⟩) (c.fixedRead _ constants_listed p h)
  readInput := fun p h => by
    have q := e.input_inside c p h
    exact e.read p (.inr (.inr (.inr (.inl q)))) (c.polyRead p q)
  readStack := fun p h => by
    have q := e.stack_inside c p h
    exact e.read p (.inr (.inl q)) (c.stackRead p q)
  writeStack := fun p h => by
    have q := e.stack_inside c p h
    exact e.write p (.inr (.inl q)) (c.stackWrite p q)
  writeOutput := fun p h => by
    have q := e.output_inside c p h
    exact e.write p (.inr (.inr (.inr (.inr q)))) (c.outputWrite p q)

end Crypto.Kzg.ExtendedCells.ARM64

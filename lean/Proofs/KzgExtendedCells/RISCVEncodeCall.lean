import Proofs.KzgExtendedCells.RISCVEncodeImage
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.BatchInverse (slot)

variable {base : Addr} {s u : CPU} {i : Nat} (c : Invocation base s)
    (e : EncoderEntry base s u i) (im : EncoderImage base s)
include c e

theorem EncoderEntry.stack_input : (FrToBytes.RISCV64.stackRegion u).Disjoint (FrToBytes.RISCV64.inputRegion u) :=
  fun p q => c.stackPoly p ⟨e.stack_inside c p q.1,e.input_inside c p q.2⟩
theorem EncoderEntry.stack_output : (FrToBytes.RISCV64.stackRegion u).Disjoint (FrToBytes.RISCV64.outputRegion u) :=
  fun p q => c.stackOutput p ⟨e.stack_inside c p q.1,e.output_inside c p q.2⟩
theorem EncoderEntry.output_input : (FrToBytes.RISCV64.outputRegion u).Disjoint (FrToBytes.RISCV64.inputRegion u) :=
  fun p q => c.outputPoly p ⟨e.output_inside c p q.1,e.input_inside c p q.2⟩

theorem EncoderEntry.separated (p : Addr) (h : (FrToBytes.RISCV64.scope (encodeBase base) u).shared p) :
    ¬(FrToBytes.RISCV64.scope (encodeBase base) u).exclusive p := by
  intro hit
  have off (r : Region) (l : r ∈ constants base s) (inside : r.Contains p) : False := by
    have fixed : fixedRegion base s p := .inr (.inr (.inr ⟨r,l,inside⟩))
    exact hit.elim (fun q => c.outputFixed p (e.output_inside c p q) fixed)
      (fun q => c.stackFixed p (e.stack_inside c p q) fixed)
  rcases h with ⟨r,q⟩ | q | q
  · exact off _ (encoder_image_listed r) q
  · exact off _ constants_listed q
  · exact hit.elim (fun o => e.output_input c p ⟨o,q⟩) (fun f => e.stack_input c p ⟨f,q⟩)

theorem EncoderEntry.aligned_link : (u.reg 1#5).toNat % 2 = 0 := by
  have m : base.toNat % 2 = 0 := c.wrapperAlign
  rw [e.link, BitVec.toNat_add]
  change ((base.toNat + 132) % 2^64) % 2 = 0
  omega

omit c e in
def EncoderEntry.call (c : Invocation base s) (e : EncoderEntry base s u i) (im : EncoderImage base s) :
    FrToBytes.RISCV64.Invocation (encodeBase base) where
  cpu := u
  pc := e.pc
  inputValid := by rw [e.input_eq]; exact slot_valid c.polyValid rfl e.fit
  outputValid := by rw [e.output_eq]; exact slot_valid c.outputValid rfl e.fit
  constantsValid := c.poolValid _ constants_listed
  stackValid := e.stack_valid c
  stackInput := e.stack_input c
  stackOutput := e.stack_output c
  outputInput := e.output_input c
  inputAlign := by rw [e.input_eq]; exact slot_aligned c.polyValid rfl c.polyAligned e.fit
  images := e.loaded c
  fetchSuffix := fun r j =>
    (Crypto.ARM64.Imported.read8_of_cell _ (e.code_cell c r _ (by have := j.isLt; omega))).trans (im.suffix r j)
  imageValid := fun r => c.poolValid _ (encoder_image_listed r)
  executable := fun r => (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (e.code_cell c r)).trans (c.encoderExec r)
  imageAlign := im.aligned
  stackAlign := e.align c
  returnAlign := e.aligned_link c
  constantsAlign := im.poolAlign
  stackRoom := e.room c
  scopeSeparated := e.separated c
  constants := e.correction c im
  inverse := e.inverse c im
  readConstants := fun p h => e.read p (.inl (.inr (.inr (.inr ⟨_,constants_listed,h⟩)))) (c.poolRead _ constants_listed p h)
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

end Crypto.Kzg.ExtendedCells.RISCV64

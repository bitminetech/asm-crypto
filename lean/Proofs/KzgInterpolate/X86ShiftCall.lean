import Proofs.KzgInterpolate.X86ShiftImage
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Interpolate.X86_64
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
open Crypto.Kzg.ShiftVals (valuesArea valueArea)
open Crypto.Kzg.ShiftVals.X86_64 (factorArea countArea)
open Crypto.Kzg.FrSub (modulus)

variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s) (h : ShiftEntry profile base s u)
variable (im : ShiftImage c)


include c h in
theorem ShiftEntry.link_valid : canonical (u.mem.readSize .q (u.regs.get .rsp)) = true := by
  rw [h.link]
  exact (c.parentExecute.code 122 (by cases profile <;> decide +kernel)).1

include c h in
theorem ShiftEntry.valid {r : Region} (l : r ∈ ShiftVals.X86_64.fixedRegions (shiftBase profile base) u) :
    r.Valid := by
  rcases h.fixed_list c l with rfl | given
  · exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.frame_valid (by change 328+8 ≤ 392;decide)
  · exact c.fixedValid r given

include c h in
theorem ShiftEntry.stack_fixed {r : Region} (l : r ∈ ShiftVals.X86_64.fixedRegions (shiftBase profile base) u) :
    (ShiftVals.X86_64.stackArea u).Disjoint r := by
  rcases h.fixed_list c l with rfl | given
  · rw [h.stack_part]
    exact regionSlices_disjoint _ 160 168 328 8 c.frame_valid (by decide) (by change 328+8 ≤ 392;decide)
  · exact fun p hit => c.frameFixed _ given p ⟨h.stack_inside c p hit.1,hit.2⟩

include c h in
theorem ShiftEntry.values_fixed {r : Region} (l : r ∈ ShiftVals.X86_64.fixedRegions (shiftBase profile base) u) :
    (poly s).Disjoint r := by
  rcases h.fixed_list c l with rfl | given
  · exact fun p hit => c.stackPoly p ⟨c.link_in_frame p hit.2,hit.1⟩
  · exact c.polyFixed _ given

include h in
theorem ShiftEntry.values_canonical (i : Nat) (hi : i < (args profile base s).n) :
    (Crypto.P256.ModAdd.X86_64.readLimbs u.mem (valueArea (u.regs.get .rdi) (args profile base s).n i).base).value < modulus := by
  rw [h.vals]
  exact h.inputs.toAnswer.canonical i hi

def ShiftEntry.call (c : Invocation profile base s) (h : ShiftEntry profile base s u) (im : ShiftImage c) :
    ShiftVals.X86_64.Entry (shiftBase profile base) where
  cpu := u
  n := (args profile base s).n
  pc := h.pc
  count := by rw [byteView_read64,h.order]; exact h.size
  countAlign := by rw [h.order]; exact c.orderAligned
  valuesAlign := by rw [h.vals]; exact c.polyAligned
  factorAlign := by rw [h.factor_area]; exact h.alignment
  stackRoom := h.room c
  stackAlign := h.align c
  valuesValid := by rw [h.state]; exact c.polyValid
  stackValues := by
    rw [h.state]
    exact fun p hit => c.stackPoly p ⟨h.stack_inside c p hit.1,hit.2⟩
  factorCanonical := h.factor_value c |>.trans_lt (Crypto.Kzg.FrInverse.encoded_canonical _)
  valuesCanonical := h.values_canonical
  authority := c.authority
  live := h.live
  image := h.loaded c im
  codeGrant := im.codeRights.code
  multiplyImage := h.multiply c im
  multiplyCodeGrant := im.productRights.code
  poolAlign := im.poolAlign
  linkCanonical := h.link_valid c
  fixedValid := fun _ l => h.valid c l
  stackFixed := fun _ l => h.stack_fixed c l
  valuesFixed := by rw [h.state]; exact fun _ l => h.values_fixed c l
  readable := fun p hit => c.readable p (h.protect c p hit)
  writable := fun p hit => c.writable p (h.use c p hit)
  oneBytes := h.one c im
  modulusBytes := h.correction c im
  inverse := (h.constant_word c 32 (by decide)).trans im.inverse

end Crypto.Kzg.Interpolate.X86_64

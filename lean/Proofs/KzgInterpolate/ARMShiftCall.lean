import Proofs.KzgInterpolate.ARMShiftImage
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Interpolate.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.ShiftVals (valuesArea valueArea)
open Crypto.Kzg.ShiftVals.ARM64 (factorArea countArea)
open Crypto.Kzg.FrSub (modulus)

variable {base : Word} {s u : State} (c : Invocation base s) (h : ShiftEntry base s u)
variable (im : ShiftImage base s)


include c h in
theorem ShiftEntry.write (p : Word) (held : (scope base s).protected p) (allow : s.mem.canWrite p 1 = true) :
    u.mem.canWrite p 1 = true := by
  simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,h.perm p held] using allow

include c h in
theorem ShiftEntry.aligned_link : (u.readReg64 .lr).toNat % 4 = 0 := by
  have m : base.toNat % 4 = 0 := (Crypto.ARM64.Imported.codeLoaded_iff.mp (c.code .wrapper)).1
  rw [h.link]
  rw [BitVec.toNat_add]; change ((base.toNat + 116) % 2^64) % 4 = 0; omega

include h in
theorem ShiftEntry.values_canonical (i : Nat) (hi : i < (args base s).n) :
    (Crypto.P256.ModAdd.ARM64.readLimbs u.mem (valueArea (u.readReg64 .x0) (args base s).n i).base).value < modulus := by
  rw [h.vals]
  exact h.inputs.toAnswer.canonical i hi

def ShiftEntry.call (c : Invocation base s) (h : ShiftEntry base s u) (im : ShiftImage base s) :
    ShiftVals.ARM64.Invocation (shiftBase base) where
  cpu := u
  n := (args base s).n
  pc := h.pc
  count := by rw [h.order]; exact h.size
  countAligned := by rw [h.order]; exact c.reversalOrderAlignment
  valuesAligned := by rw [h.vals]; exact c.polyAligned
  factorAligned := by rw [h.source]; exact h.alignment
  stackSpace := h.room c
  stackAligned := h.align c
  valuesValid := by rw [h.state]; exact c.polyValid
  stackValues := by
    rw [h.state]
    exact fun p hit => c.stackPoly p ⟨h.stack_inside c p hit.1,hit.2⟩
  factorCanonical := h.factor_value c |>.trans_lt (Crypto.Kzg.FrInverse.encoded_canonical _)
  valuesCanonical := h.values_canonical
  live := h.live
  loaded := h.loaded c
  linkAligned := h.aligned_link c
  modulusAligned := im.poolAlign
  literalAligned := im.oneAlign
  fixedValid := fun _ l => c.fixedValid _ (shift_code_listed l)
  stackCount := by
    rw [h.order]
    exact fun p hit => c.stackFixed _ order_listed p ⟨h.stack_inside c p hit.1,hit.2⟩
  valuesCount := by rw [h.state,h.order]; exact c.polyFixed _ order_listed
  stackFactor := by
    rw [h.factor_area]
    exact fun p hit => c.stackFixed _ (factor_listed) p ⟨h.stack_inside c p hit.1,hit.2⟩
  valuesFactor := by rw [h.state,h.factor_area]; exact c.polyFixed _ (factor_listed)
  stackFixed := fun _ l p hit => c.stackFixed _ (shift_code_listed l) p ⟨h.stack_inside c p hit.1,hit.2⟩
  valuesFixed := by rw [h.state]; exact fun _ l => c.polyFixed _ (shift_code_listed l)
  fixedReadable := fun _ l p hit => h.read p (.inl ⟨_,shift_code_listed l,hit⟩) (c.fixedRead _ (shift_code_listed l) p hit)
  literalOne := h.one c im
  modulusMatch := h.correction c im
  inverseMatch := h.inverse c im
  countValid := by rw [h.order]; exact c.fixedValid _ order_listed
  factorValid := by rw [h.factor_area]; exact c.fixedValid _ (factor_listed)
  stackReadable := fun p hit => h.read p (.inr (.inl (h.stack_inside c p hit))) (c.stackRead p (h.stack_inside c p hit))
  valuesReadable := by rw [h.state]; exact fun p hit => h.read p (.inr (.inr (.inr hit))) (c.polyRead p hit)
  stackWritable := fun p hit => h.write c p (.inr (.inl (h.stack_inside c p hit))) (c.stackWrite p (h.stack_inside c p hit))
  valuesWritable := by rw [h.state]; exact fun p hit => h.write c p (.inr (.inr (.inr hit))) (c.polyWrite p hit)
  factorReadable := by rw [h.factor_area]; exact fun p hit => h.read p (.inl ⟨_,(factor_listed),hit⟩) (c.fixedRead _ (factor_listed) p hit)
  countReadable := by rw [h.order]; exact fun p hit => h.read p (.inl ⟨_,order_listed,hit⟩) (c.fixedRead _ order_listed p hit)

end Crypto.Kzg.Interpolate.ARM64

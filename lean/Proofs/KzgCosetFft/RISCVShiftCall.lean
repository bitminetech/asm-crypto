import Proofs.KzgCosetFft.RISCVShiftImage
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.ShiftVals (valuesArea valueArea)
open Crypto.Kzg.ShiftVals.RISCV64 (factorArea countArea)
open Crypto.Kzg.FrSub (modulus)

variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : ShiftEntry base s u)
variable (im : ShiftImage base s)


include c h in
theorem ShiftEntry.aligned_link : (u.reg 1#5).toNat % 2 = 0 := by
  have := c.wrapperAlign
  rw [h.link]
  split
  · rw [BitVec.toNat_add]; change ((base.toNat + 90) % 2^64) % 2 = 0; omega
  · rw [BitVec.toNat_add]; change ((base.toNat + 56) % 2^64) % 2 = 0; omega

include c h in
theorem ShiftEntry.shared (p : Addr) (hit : (shiftScope base s u).shared p) : fixedRegion base s p := by
  rcases hit with code | pool | one | f | n
  · exact .inr (.inr (.inl code))
  · exact .inr (.inr (.inr ⟨_,shift_pool,pool⟩))
  · exact .inr (.inr (.inr ⟨_,shift_one,one⟩))
  · exact .inr (.inr (.inr ⟨_,factor_listed _,h.factor_area ▸ f⟩))
  · exact .inr (.inr (.inr ⟨_,order_listed,h.order ▸ n⟩))

include h in
theorem ShiftEntry.values_canonical (i : Nat) (hi : i < (args s).n) :
    (Crypto.P256.ModAdd.RISCV64.readLimbs u.mem (valueArea (u.reg 10#5) (args s).n i).base).value < modulus := by
  rw [h.vals]
  exact h.inputs.data i hi

def ShiftEntry.call (c : Invocation base s) (h : ShiftEntry base s u) (im : ShiftImage base s) :
    ShiftVals.RISCV64.Invocation (shiftBase base) where
  cpu := u
  n := (args s).n
  pc := h.pc
  count := by rw [h.order]; exact h.inputs.size
  countAlign := by rw [h.order]; exact c.aligned.2.1
  valuesAlign := by rw [h.vals]; exact c.aligned.1
  factorAlign := by rw [h.factor_area]; exact c.factorAlign _
  stackRoom := h.room c
  stackAlign := h.align c
  valuesValid := by rw [h.state]; exact c.valid.state
  stackValues := by
    rw [h.state]
    exact fun p hit => c.stackPoly p ⟨h.stack_inside c p hit.1,hit.2⟩
  factorCanonical := h.factor_value c |>.trans_lt (factor_lt _)
  valuesCanonical := h.values_canonical
  images := h.loaded c im
  imageValid := im.valid
  executable := fun i => (h.placement c im i).executable
  codeAlign := im.aligned
  returnAlign := h.aligned_link c
  poolAlign := im.poolAlign
  oneAlign := im.oneAlign
  poolValid := c.poolValid _ shift_pool
  oneValid := c.poolValid _ shift_one
  separated := by
    intro p shared own
    rcases h.use c p own with st | val
    · exact c.stackFixed p st (h.shared c p shared)
    · exact c.polyFixed p val (h.shared c p shared)
  montgomeryOne := h.one c im
  constants := h.correction c im
  inverse := h.inverse c im
  countValid := by rw [h.order]; exact c.valid.length
  factorValid := by rw [h.factor_area]; exact c.poolValid _ (factor_listed _)
  stackRead := fun p hit => h.read p (.inr (.inl (h.stack_inside c p hit))) (c.stackRead p (h.stack_inside c p hit))
  valuesRead := by rw [h.state]; exact fun p hit => h.read p (.inr (.inr hit)) (c.polyRead p hit)
  stackWrite := fun p hit => h.write p (.inr (.inl (h.stack_inside c p hit))) (c.stackWrite p (h.stack_inside c p hit))
  valuesWrite := by rw [h.state]; exact fun p hit => h.write p (.inr (.inr hit)) (c.polyWrite p hit)
  factorRead := by rw [h.factor_area]; exact fun p hit => h.read p (.inl (.inr (.inr (.inr ⟨_,(factor_listed _),hit⟩)))) (c.poolRead _ (factor_listed _) p hit)
  countRead := by rw [h.order]; exact fun p hit => h.read p (.inl (.inr (.inr (.inr ⟨_,order_listed,hit⟩)))) (c.poolRead _ order_listed p hit)
  poolRead := fun p hit => h.read p (.inl (.inr (.inr (.inr ⟨_,shift_pool,hit⟩)))) (c.poolRead _ shift_pool p hit)
  oneRead := fun p hit => h.read p (.inl (.inr (.inr (.inr ⟨_,shift_one,hit⟩)))) (c.poolRead _ shift_one p hit)

end Crypto.Kzg.CosetFft.RISCV64

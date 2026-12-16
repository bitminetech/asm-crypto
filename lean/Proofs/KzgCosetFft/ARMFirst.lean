import Proofs.KzgCosetFft.ARMShiftRun
import Proofs.KzgFft.ARMRuntime
import Proofs.KzgCosetFft.ARMFragments
import Proofs.KzgRootsOfUnity.Qualified.ARMEqual
import Proofs.HMACSHA256.RegionSlice
import Proofs.ARM64.ImportedMemoryLocality

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.CosetFft.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_write codeLoaded_of_cells codeLoaded_iff)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)


theorem saved_base (s : State) : (savedArea s).base = localStack s := by
  unfold savedArea frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.saved_valid {base : Word} {s : State} (c : Invocation base s) :
    (savedArea s).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 256 ≤ 256; decide)

theorem Invocation.local_width {base : Word} {s : State} (c : Invocation base s) :
    (localStack s).toNat = s.sp.toNat - 96 := by
  rw [localStack, BitVec.toNat_sub_of_le (by have := c.enoughStack; change 96 ≤ s.sp.toNat; omega)]
  rfl

theorem Invocation.saves {base : Word} {s : State} (c : Invocation base s) : SaveGrants s := by
  have entry : s.spAligned = true := by
    simp [Arm64.State.spAligned, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.stackAlign]
  refine ⟨entry, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.local_aligned, ?_⟩
  intro i
  change s.mem.canWrite (localStack s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rw [← saved_base]
  exact caller_region_write _ _ c.saved_valid (fun p hit => c.stackWrite p (c.saved_inside p hit)) _ _
    (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)


open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
variable {base : Word} {s : State} (c : Invocation base s)
include c

theorem Invocation.outside {p : Word} (away : ¬(frame s).Contains p) :
    (frameMem s 96).cells p = s.mem.cells p := by
  have h := caller_outside_delta _ c.saved_valid p (fun hit => away (c.saved_inside p hit))
  rw [saved_base] at h
  exact writeWords_outside _ _ _ _ _ h

theorem Invocation.flag_value :
    (frameMem s 96).read64 (s.readReg64 .x3) = if backward s then 1#64 else 0#64 := by
  refine Eq.trans ?_ c.inputs.direction
  apply read64_eq_of_cells
  intro j
  exact c.outside (fun hit => c.stackFixed _ flag_listed _ ⟨hit,
    caller_region_contains_offset _ c.valid.mode j.val j.isLt⟩)

theorem Invocation.flag_read : (frameMem s 96).canRead (s.readReg64 .x3) 8 = true := by
  have grant := caller_region_read _ _ c.valid.mode (c.fixedRead _ flag_listed) 0 8 (by change 0 + 8 ≤ 8; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at grant
  exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ grant

theorem Invocation.first :
    Crypto.ARM64.Linked.LinkedExecution (imageAt base) s
      (Crypto.HMACSHA256.ARM64.decodedEvents (enterCode ++ [branch]) s) (dispatched s (backward s)) :=
  dispatch c.pc (c.code .wrapper) c.live c.saves _ c.flag_read c.flag_value

end Crypto.Kzg.CosetFft.ARM64

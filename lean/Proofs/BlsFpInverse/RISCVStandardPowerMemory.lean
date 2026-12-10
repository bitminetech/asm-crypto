import Proofs.BlsFpInverse.RISCVStandardPowerGeometry
import Proofs.BlsFpPow.RISCVStandardCopyValue

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

set_option maxRecDepth 14000

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem view restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.Keccak256 (byteLength)

theorem prelude_bytes {base : Addr} (c : Invocation base) (p : Addr) (away : ¬(frame c.cpu).Contains p) :
    (powerEntry c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [power_memory, (prepare c.cpu).memory]
  have sameAddr : (savedArea c.cpu).base = c.cpu.reg 2#5 - 112#64 := by
    change c.cpu.reg 2#5 - 1120#64 + 1008#64 = c.cpu.reg 2#5 - 112#64
    bv_omega
  rw [← sameAddr]
  apply writeWords_outside
  have fit := regionSlice_valid (frame c.cpu) 1008 104 c.frame_valid (by change 1008 + 104 ≤ 1120; decide)
  exact caller_outside_delta _ fit p
    (fun saved => away (regionSlice_inside _ _ _ c.frame_valid (by change 1008 + 104 ≤ 1120; decide) p saved))

private theorem power_held_code {base : Addr} (c : Invocation base) (p : Addr) (inside : (powerArea base).Contains p) :
    (powerScope base c.cpu).protected p := .inl (.inl inside)

private theorem product_held_code {base : Addr} (c : Invocation base) (p : Addr) (inside : (productArea base).Contains p) :
    (powerScope base c.cpu).protected p :=
  .inl (.inr (.inl (inside)))

theorem narrowed_code {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.Code (powAt base) (narrowedEntry base c.cpu) := by
  intro j valid
  let p := powAt base + BitVec.ofNat 64 j
  have inCode : (powerArea base).Contains p :=
    caller_region_contains_offset (powerArea base) c.powerPlacement.window.noWrap j
      (Nat.lt_of_lt_of_le valid (Nat.le_add_right _ _))
  have unchanged := prelude_bytes c p
    (fun own => c.separated p (.inr own) (.inr (.inl inCode)))
  have read : (narrowedEntry base c.cpu).mem.read8 p = c.cpu.mem.read8 p := by
    change (restrictMem (powerScope base c.cpu) (powerEntry c.cpu).mem).read8 p = _
    rw [restricted_read8]
    exact read8_of_cell p unchanged
  exact (congrArg UInt8.ofBitVec read).trans (c.powerCode j valid)

theorem narrowed_product {base : Addr} (c : Invocation base) :
    Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions
      (Crypto.BlsFpPow.RISCV64.Standard.calleeBase (powAt base)) (narrowedEntry base c.cpu) := by
  intro j valid
  let p := productAt base + BitVec.ofNat 64 j
  have inCode : (productArea base).Contains p :=
    caller_region_contains_offset (productArea base) (c.productPlacement).window.noWrap j
      (Nat.lt_of_lt_of_le valid (Nat.le_add_right _ _))
  have unchanged := prelude_bytes c p
    (fun own => c.separated p (.inr own) (.inr (.inr (.inl inCode))))
  have read : (narrowedEntry base c.cpu).mem.read8 p = c.cpu.mem.read8 p := by
    change (restrictMem (powerScope base c.cpu) (powerEntry c.cpu).mem).read8 p = _
    rw [restricted_read8]
    exact read8_of_cell p unchanged
  exact (congrArg UInt8.ofBitVec read).trans (c.productCode j valid)

theorem narrowed_pow_place {base : Addr} (c : Invocation base)
    :
    ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions (powAt base) (narrowedEntry base c.cpu).mem := by
  refine ⟨c.powerPlacement.window, ?_, c.powerPlacement.packed⟩
  have held (j : Nat) (fits : j < byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2) :
      (powerScope base c.cpu).protected (powAt base + BitVec.ofNat 64 j) :=
    power_held_code c _ (caller_region_contains_offset (powerArea base) c.powerPlacement.window.noWrap j fits)
  change (restrictMem (powerScope base c.cpu) (powerEntry c.cpu).mem).canExec _ _ = _
  rw [restricted_exec held]
  change (powerEntry c.cpu).mem.allPerm (·.x) (powAt base)
    (byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2) = true
  rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (prelude_permissions c.cpu) (·.x)]
  exact c.powerPlacement.executable

theorem narrowed_mul_place {base : Addr} (c : Invocation base)
    :
    ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (Crypto.BlsFpPow.RISCV64.Standard.calleeBase (powAt base))
      (narrowedEntry base c.cpu).mem := by
  let place := c.productPlacement
  refine ⟨place.window, ?_, place.packed⟩
  have held (j : Nat) (fits : j < byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2) :
      (powerScope base c.cpu).protected (productAt base + BitVec.ofNat 64 j) :=
    product_held_code c _ (caller_region_contains_offset (productArea base) place.window.noWrap j fits)
  change (restrictMem (powerScope base c.cpu) (powerEntry c.cpu).mem).canExec (productAt base) _ = _
  rw [restricted_exec held]
  change (powerEntry c.cpu).mem.allPerm (·.x) (productAt base)
    (byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2) = true
  rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (prelude_permissions c.cpu) (·.x)]
  exact place.executable

theorem keeps_values (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    readLimbs (restrictMem scope m) p = readLimbs m p := by
  simp [readLimbs, restricted_read64]

theorem narrowed_field {base : Addr} (c : Invocation base) (r : Region) (valid : r.Valid) (width : 48 ≤ r.bytes)
    (apart : (frame c.cpu).Disjoint r) :
    readLimbs (narrowedEntry base c.cpu).mem r.base = readLimbs c.cpu.mem r.base := by
  change readLimbs (restrictMem (powerScope base c.cpu) (powerEntry c.cpu).mem) r.base = _
  rw [keeps_values]
  have same : ReadSame (powerEntry c.cpu).mem c.cpu.mem r :=
    fun p h => prelude_bytes c p (fun own => apart p ⟨own, h⟩)
  exact same.limbs valid width

end Crypto.BlsFpInverse.RISCV64.Standard

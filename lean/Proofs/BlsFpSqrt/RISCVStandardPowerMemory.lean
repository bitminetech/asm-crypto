import Proofs.BlsFpSqrt.RISCVStandardPowerGeometry

namespace Crypto.BlsFpSqrt.RISCV64.Standard

set_option maxRecDepth 14000

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem view restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)

def ReadSame (target original : Arm64.Memory) (r : Region) : Prop :=
  ∀ p, r.Contains p → target.cells p = original.cells p

theorem ReadSame.word {m n : Arm64.Memory} {r : Region} (h : ReadSame m n r) (valid : r.Valid) (off : Nat)
    (fits : off + 8 ≤ r.bytes) : m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply h
  exact caller_region_contains_offset r valid (off + i.val) (by have := i.isLt; omega)

theorem ReadSame.limbs {m n : Arm64.Memory} {r : Region} (h : ReadSame m n r) (valid : r.Valid) (fits : 48 ≤ r.bytes) :
    readLimbs m r.base = readLimbs n r.base := by
  have first := h.word valid 0 (by omega)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, h.word valid 8 (by omega), h.word valid 16 (by omega), h.word valid 24 (by omega),
    h.word valid 32 (by omega), h.word valid 40 (by omega)]


private theorem pc_mem (s : CPU) (pc : Addr) : ({ s with pc := pc } : CPU).mem = s.mem := rfl

private theorem jal_mem (base : Addr) (s : CPU) : (entryState base 0 s).mem = s.mem := by
  rw [entryState, pc_mem, Crypto.RISCV64.memory_put]

theorem power_mem {base : Addr} (c : Invocation base) :
    (powerEntry base c.cpu).mem = (entered c.cpu).mem := jal_mem base (entered c.cpu)

theorem prelude_bytes {base : Addr} (c : Invocation base) (p : Addr) (away : ¬(frame c.cpu).Contains p) :
    (powerEntry base c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [power_mem c, (prepare c.cpu).memory]
  have sameAddr : (savedArea c.cpu).base = c.cpu.reg 2#5 - 112#64 := by
    change c.cpu.reg 2#5 - 1216#64 + 1104#64 = c.cpu.reg 2#5 - 112#64
    bv_omega
  rw [← sameAddr]
  apply writeWords_outside
  have fit := regionSlice_valid (frame c.cpu) 1104 104 c.frame_valid (by change 1104 + 104 ≤ 1216; decide)
  exact caller_outside_delta _ fit p
    (fun saved => away (regionSlice_inside _ _ _ c.frame_valid (by change 1104 + 104 ≤ 1216; decide) p saved))

private theorem power_held_code {base : Addr} (c : Invocation base) (p : Addr) (inside : (powerArea base).Contains p) :
    (powerScope base c.cpu).protected p := .inl (.inl inside)

private theorem product_held_code {base : Addr} (c : Invocation base) (p : Addr) (inside : (imageArea base .multiply).Contains p) :
    (powerScope base c.cpu).protected p :=
  .inl (.inr (.inl (power_child_code base ▸ inside)))

private theorem after_perms {base : Addr} (c : Invocation base) {events : List (List Crypto.RISCV64.Access)}
    (walk : Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) events (powerEntry base c.cpu))
    (p : Addr) : (powerEntry base c.cpu).mem.perm p = c.cpu.mem.perm p :=
  Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm walk p

theorem narrowed_code {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.Code (calleeBase base 0) (narrowedEntry base c.cpu) := by
  intro j valid
  let p := calleeBase base 0 + BitVec.ofNat 64 j
  have inCode : (powerArea base).Contains p :=
    caller_region_contains_offset (powerArea base) c.powerPlacement.window.noWrap j
      (Nat.lt_of_lt_of_le valid (Nat.le_add_right _ _))
  have unchanged := prelude_bytes c p
    (fun own => c.separated p (.inr own) (.inr (.inl inCode)))
  have read : (narrowedEntry base c.cpu).mem.read8 p = c.cpu.mem.read8 p := by
    change (restrictMem (powerScope base c.cpu) (powerEntry base c.cpu).mem).read8 p = _
    rw [restricted_read8]
    exact read8_of_cell p unchanged
  exact (congrArg UInt8.ofBitVec read).trans (c.powerImage j valid)

theorem narrowed_product {base : Addr} (c : Invocation base) :
    Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions
      (Crypto.BlsFpPow.RISCV64.Standard.calleeBase (calleeBase base 0)) (narrowedEntry base c.cpu) := by
  rw [child_base]
  intro j valid
  let p := calleeBase base 1 + BitVec.ofNat 64 j
  have inCode : (imageArea base .multiply).Contains p :=
    caller_region_contains_offset (imageArea base .multiply) (c.imagePlacement .multiply).window.noWrap j
      (Nat.lt_of_lt_of_le valid (Nat.le_add_right _ _))
  have unchanged := prelude_bytes c p
    (fun own => c.separated p (.inr own) (.inl ⟨.multiply, inCode⟩))
  have read : (narrowedEntry base c.cpu).mem.read8 p = c.cpu.mem.read8 p := by
    change (restrictMem (powerScope base c.cpu) (powerEntry base c.cpu).mem).read8 p = _
    rw [restricted_read8]
    exact read8_of_cell p unchanged
  exact (congrArg UInt8.ofBitVec read).trans (c.image .multiply j valid)

theorem narrowed_pow_place {base : Addr} (c : Invocation base)
    {events : List (List Crypto.RISCV64.Access)}
    (walk : Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) events (powerEntry base c.cpu)) :
    ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions (calleeBase base 0) (narrowedEntry base c.cpu).mem := by
  refine ⟨c.powerPlacement.window, ?_, c.powerPlacement.packed⟩
  have held (j : Nat) (fits : j < byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2) :
      (powerScope base c.cpu).protected (calleeBase base 0 + BitVec.ofNat 64 j) :=
    power_held_code c _ (caller_region_contains_offset (powerArea base) c.powerPlacement.window.noWrap j fits)
  change (restrictMem (powerScope base c.cpu) (powerEntry base c.cpu).mem).canExec _ _ = _
  rw [restricted_exec held]
  change (powerEntry base c.cpu).mem.allPerm (·.x) (calleeBase base 0)
    (byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2) = true
  rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (after_perms c walk) (·.x)]
  exact c.powerPlacement.executable

theorem narrowed_mul_place {base : Addr} (c : Invocation base)
    {events : List (List Crypto.RISCV64.Access)}
    (walk : Crypto.Poly1305.RISCV64.Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) events (powerEntry base c.cpu)) :
    ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (Crypto.BlsFpPow.RISCV64.Standard.calleeBase (calleeBase base 0))
      (narrowedEntry base c.cpu).mem := by
  rw [child_base]
  let place := c.imagePlacement Image.multiply
  refine ⟨place.window, ?_, place.packed⟩
  have held (j : Nat) (fits : j < byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2) :
      (powerScope base c.cpu).protected (calleeBase base 1 + BitVec.ofNat 64 j) :=
    product_held_code c _ (caller_region_contains_offset (imageArea base .multiply) place.window.noWrap j fits)
  change (restrictMem (powerScope base c.cpu) (powerEntry base c.cpu).mem).canExec _ _ = _
  rw [restricted_exec held]
  change (powerEntry base c.cpu).mem.allPerm (·.x) (calleeBase base 1)
    (byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2) = true
  rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (after_perms c walk) (·.x)]
  exact place.executable

theorem keeps_values (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    readLimbs (restrictMem scope m) p = readLimbs m p := by
  simp [readLimbs, restricted_read64]

theorem narrowed_field {base : Addr} (c : Invocation base) (r : Region) (valid : r.Valid) (width : 48 ≤ r.bytes)
    (apart : (frame c.cpu).Disjoint r) :
    readLimbs (narrowedEntry base c.cpu).mem r.base = readLimbs c.cpu.mem r.base := by
  change readLimbs (restrictMem (powerScope base c.cpu) (powerEntry base c.cpu).mem) r.base = _
  rw [keeps_values]
  have same : ReadSame (powerEntry base c.cpu).mem c.cpu.mem r :=
    fun p h => prelude_bytes c p (fun own => apart p ⟨own, h⟩)
  exact same.limbs valid width

end Crypto.BlsFpSqrt.RISCV64.Standard

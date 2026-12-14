import Proofs.Secp256k1ModPow.RISCVProductProgress

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (copy_prefix copyPrefix)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def savedSquare (s : CPU) : CPU := run saveSquare s

def temporary (s : CPU) := (readLimbs s.mem (squareSlot s).base).value

structure Saved (s t : CPU) : Prop where
  pc : t.pc = s.pc + 16#64
  kept : Pointers s t
  counter : t.reg 20 = s.reg 20
  value : accumulator t = temporary s
  retained : temporary t = temporary s
  frame : ∀ p, ¬(resultSlot s).Contains p → t.mem.cells p = s.mem.cells p

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1500000 in
theorem save_effect (s : CPU) (g : RoundLayout s) : Saved s (savedSquare s) := by
  have apart := regionSlices_disjoint (workArea s) 64 32 96 32 g.stack (by decide) (by change 128 ≤ 128; decide)
  have sep (i : Nat) (hi : i < 4) (j : Fin 8) : 8 * 4 ≤
      ((s.reg 2 + BitVec.ofNat 64 (64 + 8 * i) + BitVec.ofNat 64 j.val) -
        (s.reg 2 + BitVec.ofNat 64 32)).toNat := by
    rw [← result_slot_base, BitVec.ofNat_add, ← BitVec.add_assoc, ← square_slot_base,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ g.square_valid (8 * i + j.val)
      (by change _ < 32; have := j.isLt; omega)
    exact caller_outside_delta _ g.result_valid _ (fun h => apart _ ⟨h,hit⟩)
  have shape : saveSquare = copyPrefix 2 2 64 32 2 2 4 := by decide +kernel
  have e := copy_prefix s 2 2 64 32 2 2 4 (by decide) (by decide) sep
  have unchanged (r : Crypto.RISCV64.Reg) (h : r ≠ 5#5) : (savedSquare s).reg r = s.reg r := by
    rw [savedSquare, shape]
    exact e.regs r h
  have regs : Pointers s (savedSquare s) := ⟨unchanged _ (by decide), unchanged _ (by decide),
    unchanged _ (by decide), unchanged _ (by decide)⟩
  have loc : (savedSquare s).pc = s.pc + 16#64 := by
    rw [savedSquare, shape]
    exact copy_pc s 2 2 64 32 2 2 4 (by decide)
  have mem : (savedSquare s).mem = writeWords s.mem (resultSlot s).base
      (fun i => s.mem.read64 ((squareSlot s).base + BitVec.ofNat 64 (8 * i))) 4 := by
    rw [savedSquare, shape, result_slot_base, square_slot_base]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using e.memory
  have frame (p : Addr) (away : ¬(resultSlot s).Contains p) : (savedSquare s).mem.cells p = s.mem.cells p := by
    rw [mem]
    exact word_writes_frame _ _ g.result_valid (by change 32 ≤ 32; decide) _ _ away
  refine ⟨loc, regs, unchanged _ (by decide), ?_, ?_, frame⟩
  · change (readLimbs (savedSquare s).mem (resultSlot (savedSquare s)).base).value = _
    rw [mem, regs.result_slot, memory_copy_words]
    rfl
  · unfold temporary
    rw [regs.square_slot, read_limbs_of_agreement s.mem _ _ g.square_valid (by change 32 ≤ 32; decide)
      (fun p hit => frame p (fun h => apart p ⟨h,hit⟩))]

end Crypto.Secp256k1.ModPow.RISCV64

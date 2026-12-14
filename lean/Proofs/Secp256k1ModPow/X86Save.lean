import Proofs.Secp256k1ModPow.X86ProductProgress

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X25519.Invert.X86_64 (copy_prefix)
open Crypto.X25519.Mul.X86_64 (writes)
open Crypto.Kzg.FrMul.X86_64 (walk_pc codeSpan)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def savedSquare (s : Cpu) : Cpu := execute saveSquare s

def temporary (s : Cpu) := (readLimbs s.mem (squareSlot s).base).value

structure Saved (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 40#64
  kept : LoopRegisters s t
  live : t.ms = none
  value : accumulator t = temporary s
  retained : temporary t = temporary s
  frame : ∀ p, ¬(resultSlot s).Contains p → t.mem.read p = s.mem.read p

set_option maxRecDepth 13000 in
set_option maxHeartbeats 1500000 in
theorem save_effect (s : Cpu) (g : RoundLayout s) (live : s.ms = none) : Saved s (savedSquare s) := by
  have apart := regionSlices_disjoint (workArea s) 88 32 120 32 g.area (by decide) (by change 152 ≤ 152; decide)
  have sep (i : Nat) (hi : i < 4) (j : Fin 8) : 8 * 4 ≤
      ((s.regs.get .rsp + BitVec.ofNat 64 (64 + 8 * i) + BitVec.ofNat 64 j.val) -
        (s.regs.get .rsp + BitVec.ofNat 64 32)).toNat := by
    rw [← result_slot_base, BitVec.ofNat_add, ← BitVec.add_assoc, ← square_slot_base,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ g.square_valid (8 * i + j.val)
      (by change _ < 32; have := j.isLt; omega)
    exact caller_outside_delta _ g.result_valid _ (fun h => apart _ ⟨h,hit⟩)
  have e := copy_prefix s .rsp .rsp 64 32 (fun _ => 5) (fun _ => 5) 4 live (by decide) (by decide) sep
  have regs : LoopRegisters s (savedSquare s) := ⟨e.regs _ (by decide), e.regs _ (by decide), e.regs _ (by decide),
    e.regs _ (by decide), e.regs _ (by decide)⟩
  have loc : (savedSquare s).rip = s.rip + 40#64 := by
    have h := walk_pc s saveSquare (by decide +kernel) e.live
    have size : codeSpan saveSquare = 40 := by decide +kernel
    simpa only [size] using h
  have same (m : Mem) (p : Val) (word : Nat → Val) (n : Nat) :
      Crypto.X25519.Mul.Standard.X86_64.writes m p word n = writes m p word n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Crypto.X25519.Mul.Standard.X86_64.writes, writes, ih]
  have mem : (savedSquare s).mem = writes s.mem (resultSlot s).base
      (fun i => s.mem.readSize .q ((squareSlot s).base + BitVec.ofNat 64 (8 * i))) 4 := by
    rw [savedSquare, saveSquare, e.memory, same, result_slot_base, square_slot_base]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  have frame (p : Val) (away : ¬(resultSlot s).Contains p) : (savedSquare s).mem.read p = s.mem.read p := by
    rw [mem]
    exact four_writes_outside _ _ g.result_valid (by change 32 ≤ 32; decide) _ _ away
  refine ⟨loc, regs, e.live, ?_, ?_, frame⟩
  · change (readLimbs (savedSquare s).mem (resultSlot (savedSquare s)).base).value = _
    rw [mem, regs.result, copied_limbs]
    rfl
  · unfold temporary
    rw [regs.square_slot, read_limbs_of_agreement s.mem _ _ g.square_valid (by change 32 ≤ 32; decide)
      (fun p hit => frame p (fun h => apart p ⟨h,hit⟩))]

end Crypto.Secp256k1.ModPow.X86_64

import Proofs.BlsFp2Sqrt.RISCVInvocation

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (regionSlice frame_base_end regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFpPow.RISCV64.Standard (Window)

def coefficient (s : CPU) (i : Fin 2) : Region :=
  regionSlice (inputArea s) (48 * Fin.val i) 48

def childFrame (s : CPU) : Region := regionSlice (frame s) 0 1120

def operandArea (base : Addr) (s : CPU) : Pointer → Region
  | .input i => coefficient s i
  | .work i => slot s i
  | .sqrtExponent => exponentArea base

private theorem aligned_offset {p : Addr} {n : Nat} (base : p.toNat % 8 = 0) (off : n % 8 = 0) :
    (p + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  have divides : (8 : Nat) ∣ 2^64 := by decide
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ divides]
  omega

theorem frame_aligned {base : Addr} (c : Invocation base) : (frame c.cpu).base.toNat % 8 = 0 := by
  have aligned := c.stackAligned
  have ends : (frame c.cpu).base.toNat + 1424 = (c.cpu.reg 2).toNat :=
    frame_base_end _ _ c.stackAvailable
  omega

theorem coefficient_inside {base : Addr} (c : Invocation base) (i : Fin 2)
    {p : Addr} (hit : (coefficient c.cpu i).Contains p) : (inputArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.input.extent (by have := i.isLt; change 48 * Fin.val i + 48 ≤ 96; omega) p hit

theorem slot_inside {base : Addr} (c : Invocation base) (i : Fin 4)
    {p : Addr} (hit : (slot c.cpu i).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c)
    (by have := i.isLt; change 1120 + 48 * Fin.val i + 48 ≤ 1424; omega) p hit

theorem coefficient_window {base : Addr} (c : Invocation base) (i : Fin 2) : Window (coefficient c.cpu i) := by
  have size : 48 * Fin.val i + 48 ≤ 96 := by have := i.isLt; omega
  have divisible : 48 * Fin.val i % 8 = 0 := by omega
  exact ⟨regionSlice_valid _ _ _ c.input.extent size, aligned_offset c.input.aligned divisible,
    c.input.ram.offset size (by change 0 < 48; decide)⟩

theorem slot_window {base : Addr} (c : Invocation base) (i : Fin 4) : Window (slot c.cpu i) := by
  have size : 1120 + 48 * Fin.val i + 48 ≤ 1424 := by have := i.isLt; omega
  have divisible : (1120 + 48 * Fin.val i) % 8 = 0 := by omega
  exact ⟨regionSlice_valid _ _ _ (frame_valid c) size, aligned_offset (frame_aligned c) divisible,
    c.stackRAM.offset size (by change 0 < 48; decide)⟩

theorem operand_window {base : Addr} (c : Invocation base) (p : Pointer) : Window (operandArea base c.cpu p) := by
  cases p with
  | input i => exact coefficient_window c i
  | work i => exact slot_window c i
  | sqrtExponent => exact c.exponent

theorem distinct_slots {base : Addr} (c : Invocation base) {i j : Fin 4} (distinct : i ≠ j) :
    (slot c.cpu i).Disjoint (slot c.cpu j) := by
  have different : Fin.val i ≠ Fin.val j := fun h => distinct (Fin.eq_of_val_eq h)
  by_cases ordered : Fin.val i < Fin.val j
  · exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1120 + 48 * Fin.val i + 48 ≤ 1120 + 48 * Fin.val j; omega)
      (by have := j.isLt; change 1120 + 48 * Fin.val j + 48 ≤ 1424; omega)
  · intro p ⟨first, second⟩
    exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1120 + 48 * Fin.val j + 48 ≤ 1120 + 48 * Fin.val i; omega)
      (by have := i.isLt; change 1120 + 48 * Fin.val i + 48 ≤ 1424; omega) p ⟨second, first⟩

theorem child_disjoint_slot {base : Addr} (c : Invocation base) (i : Fin 4) :
    (childFrame c.cpu).Disjoint (slot c.cpu i) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by change 0 + 1120 ≤ 1120 + 48 * Fin.val i; omega)
    (by have := i.isLt; change 1120 + 48 * Fin.val i + 48 ≤ 1424; omega)

end Crypto.BlsFp2Sqrt.RISCV64

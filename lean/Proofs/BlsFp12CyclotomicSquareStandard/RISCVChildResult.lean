import Proofs.BlsFp12CyclotomicSquareStandard.RISCVChildBounds
import Proofs.BlsFpPow.RISCVStandardCopyValue

namespace Crypto.BlsFp12CyclotomicSquareStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)

def AbiRegs : List Reg :=
  [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Kept (before after : CPU) : Prop := ∀ r ∈ AbiRegs, after.reg r = before.reg r

structure ChildResult {base : Addr} (c : Invocation base) (s t : CPU) (site : Site)
    (trace : List (List Access)) : Prop where
  path : Native c s trace t
  context : Context c t
  step : Step (read (layout c.cpu)) site s.mem t.mem
  outside : ∀ p, ¬(layout c.cpu).child.Contains p →
    ¬((Operand.work site.output).region (layout c.cpu)).Contains p → t.mem.cells p = s.mem.cells p
  returns : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  kept : Kept s t

theorem preserved_read {l : Layout} (valid : l.Valid) {s t : CPU} {a : Operand} {i : Fin 11}
    (separated : Operand.work i ≠ a)
    (frame : ∀ p, ¬ l.child.Contains p → ¬((Operand.work i).region l).Contains p → t.mem.cells p = s.mem.cells p) :
    read l t.mem a = read l s.mem a := by
  have same : ReadSame t.mem s.mem (a.region l) := by
    intro p held
    exact frame p (a.outsideChild valid held) (fun write => Operand.disjoint valid separated p ⟨write, held⟩)
  let upper := Crypto.BlsFp12Conjugate.slice (a.region l) 48 48
  have validUpper : upper.Valid := Crypto.BlsFp12Conjugate.slice_valid _ _ _ (a.valid valid)
    (by change 48 + 48 ≤ 96; decide) (by decide)
  have high : ReadSame t.mem s.mem upper := fun p member =>
    same p (Crypto.BlsFp12Conjugate.slice_inside _ _ _ (a.valid valid)
      (by change 48 + 48 ≤ 96; decide) (by decide) p member)
  have lowerWords : readLimbs t.mem (a.address l) = readLimbs s.mem (a.address l) :=
    same.limbs (a.valid valid) (by change 48 ≤ 96; decide)
  have upperWords : readLimbs t.mem (a.address l + 48#64) = readLimbs s.mem (a.address l + 48#64) :=
    high.limbs validUpper (by change 48 ≤ 48; decide)
  rw [read, read, lowerWords, upperWords]


open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_read_coefficients view_register view_mem)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

theorem kept_of_saved {s t : CPU}
    (platform : t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4)
    (saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) :
    Kept s t := by
  intro r held
  have located : ∀ r : Reg, r ∈ AbiRegs →
      r = 3 ∨ r = 4 ∨ ∃ i : Fin 13, r = (frameSlot i.val).register := by decide +kernel
  rcases located r held with rfl | rfl | ⟨i, rfl⟩
  · exact platform.1
  · exact platform.2
  · exact saved i

end Crypto.BlsFp12CyclotomicSquareStandard.RISCV64

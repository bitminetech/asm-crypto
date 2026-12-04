import Proofs.BlsFp6Sub.RISCVStages
import Proofs.BlsFp6Sub.NestedMemory

namespace Crypto.BlsFp6Sub.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

def destination (s : CPU) : Region := fullRegion (s.reg 10#5)
def left (s : CPU) : Region := fullRegion (s.reg 11#5)
def right (s : CPU) : Region := fullRegion (s.reg 12#5)
def stack (s : CPU) : Region := ⟨s.reg 2#5 - 224#64, 224⟩
def savedArea (s : CPU) : Region := ⟨savedBase s, 112⟩
def nestedArea (s : CPU) : Region := ⟨(stack s).base, 112⟩

def constants (s : CPU) : Region :=
  ⟨Crypto.BlsFpSub.RISCV64.constantAddr
    (calleeAddr s + BitVec.ofInt 64 Crypto.BlsFp2Sub.riscvReferenceDelta), 48⟩

structure Boundary (s : CPU) : Prop where
  evenPC : s.pc.toNat % 2 = 0
  evenLink : (s.reg 1#5).toNat % 2 = 0
  dstValid : (destination s).Valid
  leftValid : (left s).Valid
  rightValid : (right s).Valid
  stackValid : (stack s).Valid
  constantsValid : (constants s).Valid
  separateLeft : (stack s).Disjoint (left s)
  separateRight : (stack s).Disjoint (right s)
  separateOutput : (stack s).Disjoint (destination s)
  separateTable : (stack s).Disjoint (constants s)
  outputTable : (destination s).Disjoint (constants s)
  aliasLeft : (destination s).base = (left s).base ∨ (destination s).Disjoint (left s)
  aliasRight : (destination s).base = (right s).base ∨ (destination s).Disjoint (right s)
  leftCanonical : ∀ i, (readFp2 s.mem (coefficientRegion (left s).base i).base).canonical
  rightCanonical : ∀ i, (readFp2 s.mem (coefficientRegion (right s).base i).base).canonical
  modulus : readWords s.mem (constants s).base = modulusWords

theorem nested_in_stack (s : CPU) (p : Addr) (here : (nestedArea s).Contains p) : (stack s).Contains p := by
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 112 at here
  exact ⟨here.1, by have upper := here.2; change _ < (stack s).base.toNat + 224; omega⟩

theorem nested_valid (s : CPU) (b : Boundary s) : (nestedArea s).Valid := by
  have total : (stack s).base.toNat + 224 ≤ 2 ^ 64 := b.stackValid
  change (stack s).base.toNat + 112 ≤ 2 ^ 64
  omega

theorem saved_position (s : CPU) : (savedArea s).base = (stack s).base + 112#64 := by
  simp [savedArea, stack, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem saved_start (s : CPU) (b : Boundary s) : (savedArea s).base.toNat = (stack s).base.toNat + 112 := by
  rw [saved_position, BitVec.toNat_add]
  have fit : (stack s).base.toNat + 224 ≤ 2 ^ 64 := b.stackValid
  exact Nat.mod_eq_of_lt (by change (stack s).base.toNat + 112 < 2 ^ 64; omega)

theorem saved_valid (s : CPU) (b : Boundary s) : (savedArea s).Valid := by
  rw [show (savedArea s).Valid = ((savedArea s).base.toNat + 112 ≤ 2 ^ 64) by rfl, saved_start s b]
  have : (stack s).base.toNat + 224 ≤ 2 ^ 64 := b.stackValid
  omega

theorem saved_in_stack (s : CPU) (b : Boundary s) (p : Addr) (here : (savedArea s).Contains p) :
    (stack s).Contains p := by
  change (savedArea s).base.toNat ≤ p.toNat ∧ p.toNat < (savedArea s).base.toNat + 112 at here
  rw [saved_start s b] at here
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 224
  omega

theorem saved_outside_nested (s : CPU) (b : Boundary s) (p : Addr) (here : (savedArea s).Contains p) :
    ¬(nestedArea s).Contains p := by
  change (savedArea s).base.toNat ≤ p.toNat ∧ p.toNat < (savedArea s).base.toNat + 112 at here
  rw [saved_start s b] at here
  intro hit
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 112 at hit
  omega

set_option maxHeartbeats 2500000 in
theorem reserved_frame (s : CPU) (b : Boundary s) (p : Addr) (outside : ¬(stack s).Contains p) :
    (reservedMemory s).cells p = s.mem.cells p := by
  have gap : 112 ≤ (p - (savedArea s).base).toNat :=
    caller_outside_delta _ (saved_valid s b) p (fun hit => outside (saved_in_stack s b p hit))
  unfold reservedMemory
  exact writeWords_outside s.mem (savedArea s).base (fun i => s.reg (frameSlot i).register)
    13 p (Nat.le_trans (by decide : 104 ≤ 112) gap)

def expectedCoefficient (s : CPU) (i : Fin 3) : Crypto.BlsFp2Add.Coefficients :=
  Crypto.BlsFp2Sub.subtractCoefficients (readFp2 s.mem (coefficientRegion (left s).base i).base)
    (readFp2 s.mem (coefficientRegion (right s).base i).base)

structure MemoryProgress (s current : CPU) (count : Nat) : Prop where
  frame : ∀ p, ¬(nestedArea s).Contains p →
    (∀ i : Fin 3, i.val < count → ¬(coefficientRegion (destination s).base i).Contains p) →
    current.mem.cells p = (reservedMemory s).cells p
  words : ∀ i : Fin 3, i.val < count →
    readFp2 current.mem (coefficientRegion (destination s).base i).base = expectedCoefficient s i

theorem clean_before_read (s current : CPU) (b : Boundary s) (n : Nat)
    (progress : MemoryProgress s current n) (p : Addr)
    (awayStack : ¬(stack s).Contains p)
    (awayOutput : ∀ i : Fin 3, i.val < n → ¬(coefficientRegion (destination s).base i).Contains p) :
    current.mem.cells p = s.mem.cells p :=
  (progress.frame p (fun hit => awayStack (nested_in_stack s p hit)) awayOutput).trans
    (reserved_frame s b p awayStack)

theorem clean_input (s current : CPU) (b : Boundary s) (i : Fin 3)
    (progress : MemoryProgress s current i.val) (r : Region)
    (valid : r.Valid) (width : r.bytes = 288)
    (apart : (stack s).Disjoint r)
    (overlap : (destination s).base = r.base ∨ (destination s).Disjoint r) :
    readFp2 current.mem (coefficientRegion r.base i).base =
      readFp2 s.mem (coefficientRegion r.base i).base := by
  have layout : fullRegion r.base = r := by cases r; simp [fullRegion] at width ⊢; omega
  have validFull : (fullRegion r.base).Valid := layout.symm ▸ valid
  apply fp2_bytes_agree _ _ (fp2_boundary validFull i)
  intro p inside
  apply clean_before_read s current b i.val progress p
  · intro stk
    exact apart p ⟨stk, layout ▸ coefficient_in_full validFull i inside⟩
  · intro j earlier taken
    have different : j ≠ i := fun eq => by rw [eq] at earlier; omega
    apply coefficients_disjoint b.dstValid validFull _ j i different p ⟨taken, inside⟩
    simpa only [layout] using overlap

end Crypto.BlsFp6Sub.RISCV64

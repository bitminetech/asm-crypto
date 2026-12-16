import Proofs.BlsClearCofactor.Transition

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

namespace Crypto.BlsClearCofactor

open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2 blsX)
open EthLib.Cryptography.Bls.HashToCurve (c1Psi c2Psi c1Psi2 psi psi2 mulNegX clearCofactor)
open Crypto.BlsG2Mul (Valid toPoint twist two_ne)
open Crypto.BlsG2MulNegX (positive negative)

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Slot

def workRegion (p : Word) : Region := ⟨p,1440⟩

def Slot.offset : Slot → Nat
  | .t1 => 0
  | .t2 => 288
  | .t3 => 576
  | .t4 => 864
  | .t5 => 1152
  | _ => 0

def locations (src work dst : Word) : Locations
  | input => src
  | result => dst
  | i => work + BitVec.ofNat 64 i.offset

variable {src work dst : Word} {i j : Slot}

theorem locations_work (src work dst : Word) (i : Slot) (a : i ≠ input) (b : i ≠ result) :
    pointRegion (locations src work dst i) = slice (workRegion work) i.offset 288 := by
  cases i <;> first | rfl | contradiction

theorem Slot.fits (i : Slot) (work : Word) : i.offset + 288 ≤ (workRegion work).bytes := by
  change i.offset + 288 ≤ 1440
  cases i <;> decide

theorem Slot.inside (valid : (workRegion work).Valid) (a : i ≠ input) (b : i ≠ result)
    (x : Word) (here : (pointRegion (locations src work dst i)).Contains x) :
    (workRegion work).Contains x := by
  rw [locations_work _ _ _ i a b] at here
  exact slice_inside _ _ _ valid (i.fits _) (by decide) x here

theorem Slot.work_apart (valid : (workRegion work).Valid)
    (a : i ≠ input) (b : i ≠ result) (c : j ≠ input) (d : j ≠ result) (neq : i ≠ j) :
    (pointRegion (locations src work dst i)).Disjoint (pointRegion (locations src work dst j)) := by
  rw [locations_work _ _ _ i a b,locations_work _ _ _ j c d]
  have order : i.offset+288 ≤ j.offset ∨ j.offset+288 ≤ i.offset := by
    cases i <;> cases j <;> first | contradiction | decide
  rcases order with lt | gt
  · exact slices_disjoint _ _ _ _ _ valid lt (j.fits _) (by decide) (by decide)
  · exact fun x h => slices_disjoint _ _ _ _ _ valid gt (i.fits _) (by decide) (by decide) x h.symm

structure Buffers (src work dst : Word) : Prop where
  source : (pointRegion src).Valid
  output : (pointRegion dst).Valid
  scratch : (workRegion work).Valid
  ws : (workRegion work).Disjoint (pointRegion src)
  wd : (workRegion work).Disjoint (pointRegion dst)
  ds : (pointRegion dst).Disjoint (pointRegion src)
  s : src.toNat % 8 = 0
  w : work.toNat % 8 = 0
  d : dst.toNat % 8 = 0

theorem Buffers.valid (h : Buffers src work dst) (i : Slot) :
    (pointRegion (locations src work dst i)).Valid := by
  by_cases a : i = input
  · subst i;exact h.source
  by_cases b : i = result
  · subst i;exact h.output
  rw [locations_work _ _ _ i a b]
  exact slice_valid _ _ _ h.scratch (i.fits _) (by decide)

theorem Buffers.aligned (h : Buffers src work dst) (i : Slot) :
    (locations src work dst i).toNat % 8 = 0 := by
  by_cases a : i = input
  · subst i;exact h.s
  by_cases b : i = result
  · subst i;exact h.d
  have eq : locations src work dst i = work + BitVec.ofNat 64 i.offset := by
    cases i <;> first | contradiction | rfl
  have align : (BitVec.ofNat 64 i.offset).toNat % 8 = 0 := by cases i <;> decide
  rw [eq,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,h.w,align]

theorem Buffers.apart (h : Buffers src work dst) (i j : Slot) (neq : i ≠ j) :
    (pointRegion (locations src work dst i)).Disjoint (pointRegion (locations src work dst j)) := by
  intro x both
  by_cases a : i = input
  · subst i
    by_cases b : j = result
    · subst j;exact h.ds x both.symm
    exact h.ws x ⟨Slot.inside h.scratch (Ne.symm neq) b x both.2,both.1⟩
  by_cases b : i = result
  · subst i
    by_cases c : j = input
    · subst j;exact h.ds x both
    exact h.wd x ⟨Slot.inside h.scratch c (Ne.symm neq) x both.2,both.1⟩
  have hit := Slot.inside h.scratch a b x both.1
  by_cases c : j = input
  · subst j;exact h.ws x ⟨hit,both.2⟩
  by_cases d : j = result
  · subst j;exact h.wd x ⟨hit,both.2⟩
  exact Slot.work_apart h.scratch a b c d neq x both

#print axioms Buffers.apart
#print axioms Buffers.aligned
end Crypto.BlsClearCofactor

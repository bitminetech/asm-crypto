import Proofs.BlsG2InSubgroup.RISCVResources
import Proofs.BlsCoreVerifyPoint.RISCVParseRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.RISCV64 (loc slot flagRegion usage frame low)

abbrev GSlot := BlsG2InSubgroup.Slot
abbrev groupStack := Crypto.BlsG2InSubgroup.RISCV64.stack

def groupOffset : GSlot → Nat
  | .result => 2576
  | .t1 => 2864
  | .t2 => 3152
  | .input => 0

theorem local_slot (s : CPU) (i : GSlot) (localSlot : i ≠ .input) :
    slot s i = regionSlice (groupStack s) (groupOffset i) 288 := by
  cases i <;> first | contradiction | skip
  all_goals
    simp only [slot,loc,locations,pointRegion,groupStack,Crypto.BlsG2InSubgroup.RISCV64.stack,stackRegion,regionSlice,
      groupOffset,BlsG2InSubgroup.Slot.offset]
    congr 1; bv_omega

theorem slot_fits (s : CPU) (i : GSlot) : groupOffset i + 288 ≤ (groupStack s).bytes := by
  change groupOffset i + 288 ≤ 3488
  cases i <;> decide

structure GroupLayout (s : CPU) : Prop where
  space : (groupStack s).Valid
  source : (slot s .input).Valid
  far : (groupStack s).Disjoint (slot s .input)
  aligned : (s.reg 10#5).toNat % 8 = 0
  base : (groupStack s).base.toNat % 8 = 0

theorem GroupLayout.inside (h : GroupLayout s) (i : GSlot) (away : i ≠ .input) :
    Within (slot s i) (groupStack s) := by
  rw [local_slot s i away]
  exact regionSlice_inside _ _ _ h.space (slot_fits s i)

theorem GroupLayout.buffers (h : GroupLayout s) :
    Buffers (s.reg 10#5) (s.reg 2-624#64) (s.reg 2-912#64) := by
  let r := groupStack s
  have d : (s.reg 2-912#64) = r.base + BitVec.ofNat 64 2576 := by
    change _ = (s.reg 2#5) - 3488#64 + 2576#64

    bv_omega
  have w : (s.reg 2-624#64) = r.base + BitVec.ofNat 64 2864 := by
    change _ = (s.reg 2#5) - 3488#64 + 2864#64

    bv_omega
  rw [w,d]
  have out : 2576+288 ≤ r.bytes := by change _ ≤ 3488;decide
  have work : 2864+576 ≤ r.bytes := by change _ ≤ 3488;decide
  refine ⟨h.source,regionSlice_valid r 2576 288 h.space out,
    regionSlice_valid r 2864 576 h.space work,?_,?_,?_,h.aligned,
    aligned_plus h.base (n := 2864) (by decide),aligned_plus h.base (n := 2576) (by decide)⟩
  · exact fun p hit => h.far p ⟨regionSlice_inside r 2864 576 h.space work p hit.1,hit.2⟩
  · exact flip (regionSlices_disjoint r 2576 288 2864 576 h.space (by decide) work)
  · exact fun p hit => h.far p ⟨regionSlice_inside r 2576 288 h.space out p hit.1,hit.2⟩

theorem GroupLayout.below (h : GroupLayout s) (i : GSlot) (off len : Nat)
    (fit : off + len ≤ 3488) (early : i ≠ .input → off + len ≤ groupOffset i) :
    (slice (groupStack s) off len).Disjoint (slot s i) := by
  by_cases e : i = .input
  · subst i
    exact fun p hit => h.far p ⟨regionSlice_inside _ off len h.space fit p hit.1,hit.2⟩
  rw [local_slot s i e]
  exact regionSlices_disjoint _ _ _ _ _ h.space (early e) (slot_fits s i)

theorem GroupLayout.child (h : GroupLayout s) (call : Callee) (i : GSlot)
    (safe : call = .signed → i ≠ .result) :
    (slice (groupStack s) (low call - usage call) (usage call)).Disjoint (slot s i) := by
  apply h.below
  · cases call <;> decide
  · intro neq
    cases call <;> cases i <;> first | decide | contradiction

theorem GroupLayout.saved (h : GroupLayout s) (i : GSlot) : (frame s).Disjoint (slot s i) := by
  have place : frame s = regionSlice (groupStack s) 3440 48 := by
    change Region.mk ((s.reg 2#5) - 48#64) 48 = Region.mk ((s.reg 2#5) - 3488#64 + 3440#64) 48
    congr 1; bv_omega
  rw [place]
  by_cases e : i = .input
  · subst i
    exact fun p hit => h.far p ⟨regionSlice_inside _ 3440 48 h.space
      (by change _ ≤ 3488;decide) p hit.1,hit.2⟩
  rw [local_slot s i e]
  exact flip (regionSlices_disjoint _ _ _ _ _ h.space (by cases i <;> decide) (by change _ ≤ 3488;decide))

#print axioms local_slot
#print axioms slot_fits
#print axioms GroupLayout.inside
#print axioms GroupLayout.buffers
#print axioms GroupLayout.below
#print axioms GroupLayout.child
#print axioms GroupLayout.saved

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages

import Proofs.BlsG2InSubgroup.X86Resources
import Proofs.BlsCoreVerifyPoint.X86ParseRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.X86_64 (loc slot flagRegion usage entrySaved childLink activeStack)

abbrev GSlot := BlsG2InSubgroup.Slot
abbrev groupStack := Crypto.BlsG2InSubgroup.X86_64.stack

def groupOffset : GSlot → Nat
  | .result => 2688
  | .t1 => 2976
  | .t2 => 3264
  | .input => 0

theorem local_slot (s : Cpu) (i : GSlot) (localSlot : i ≠ .input) :
    slot s i = regionSlice (groupStack s) (groupOffset i) 288 := by
  cases i <;> first | contradiction | skip
  all_goals
    simp only [slot,loc,locations,pointRegion,groupStack,Crypto.BlsG2InSubgroup.X86_64.stack,stackRegion,regionSlice,
      groupOffset,activeStack,BlsG2InSubgroup.Slot.offset]
    congr 1; bv_omega

theorem slot_fits (s : Cpu) (i : GSlot) : groupOffset i + 288 ≤ (groupStack s).bytes := by
  change groupOffset i + 288 ≤ 3608
  cases i <;> decide

structure GroupLayout (s : Cpu) : Prop where
  space : (groupStack s).Valid
  source : (slot s .input).Valid
  far : (groupStack s).Disjoint (slot s .input)
  aligned : (s.regs.get .rdi).toNat % 8 = 0
  base : (groupStack s).base.toNat % 8 = 0

theorem GroupLayout.inside (h : GroupLayout s) (i : GSlot) (away : i ≠ .input) :
    Within (slot s i) (groupStack s) := by
  rw [local_slot s i away]
  exact regionSlice_inside _ _ _ h.space (slot_fits s i)

theorem GroupLayout.buffers (h : GroupLayout s) :
    Buffers (s.regs.get .rdi) (activeStack s + 288#64) (activeStack s) := by
  let r := groupStack s
  have d : (activeStack s) = r.base + BitVec.ofNat 64 2688 := by
    change _ = (s.regs.get .rsp) - 3608#64 + 2688#64
    unfold activeStack
    bv_omega
  have w : (activeStack s + 288#64) = r.base + BitVec.ofNat 64 2976 := by
    change _ = (s.regs.get .rsp) - 3608#64 + 2976#64
    unfold activeStack
    bv_omega
  rw [w,d]
  have out : 2688+288 ≤ r.bytes := by change _ ≤ 3608;decide
  have work : 2976+576 ≤ r.bytes := by change _ ≤ 3608;decide
  refine ⟨h.source,regionSlice_valid r 2688 288 h.space out,
    regionSlice_valid r 2976 576 h.space work,?_,?_,?_,h.aligned,
    aligned_plus h.base (n := 2976) (by decide),aligned_plus h.base (n := 2688) (by decide)⟩
  · exact fun p hit => h.far p ⟨regionSlice_inside r 2976 576 h.space work p hit.1,hit.2⟩
  · exact flip (regionSlices_disjoint r 2688 288 2976 576 h.space (by decide) work)
  · exact fun p hit => h.far p ⟨regionSlice_inside r 2688 288 h.space out p hit.1,hit.2⟩

theorem GroupLayout.below (h : GroupLayout s) (i : GSlot) (off len : Nat)
    (fit : off + len ≤ 3608) (early : i ≠ .input → off + len ≤ groupOffset i) :
    (slice (groupStack s) off len).Disjoint (slot s i) := by
  by_cases e : i = .input
  · subst i
    exact fun p hit => h.far p ⟨regionSlice_inside _ off len h.space fit p hit.1,hit.2⟩
  rw [local_slot s i e]
  exact regionSlices_disjoint _ _ _ _ _ h.space (early e) (slot_fits s i)

theorem GroupLayout.child (h : GroupLayout s) (call : Callee) (i : GSlot)
     :
    (slice (groupStack s) (2680 - usage call) (usage call)).Disjoint (slot s i) := by
  apply h.below
  · cases call <;> decide
  · intro neq
    cases call <;> cases i <;> first | decide | contradiction

theorem GroupLayout.saved (h : GroupLayout s) (i : GSlot) : (entrySaved s).Disjoint (slot s i) := by
  have place : entrySaved s = regionSlice (groupStack s) 3560 48 := by
    change Region.mk ((s.regs.get .rsp) - 48#64) 48 = Region.mk ((s.regs.get .rsp) - 3608#64 + 3560#64) 48
    congr 1; bv_omega
  rw [place]
  by_cases e : i = .input
  · subst i
    exact fun p hit => h.far p ⟨regionSlice_inside _ 3560 48 h.space
      (by change _ ≤ 3608;decide) p hit.1,hit.2⟩
  rw [local_slot s i e]
  exact flip (regionSlices_disjoint _ _ _ _ _ h.space (by cases i <;> decide) (by change _ ≤ 3608;decide))

theorem GroupLayout.link (h : GroupLayout s) (i : GSlot) : (childLink s).Disjoint (slot s i) := by
  apply h.below i 2680 8 (by decide)
  intro neq
  cases i <;> first | contradiction | decide

#print axioms local_slot
#print axioms slot_fits
#print axioms GroupLayout.inside
#print axioms GroupLayout.buffers
#print axioms GroupLayout.below
#print axioms GroupLayout.child
#print axioms GroupLayout.saved
#print axioms GroupLayout.link

end Crypto.BlsCoreVerifyPoint.X86_64.Stages

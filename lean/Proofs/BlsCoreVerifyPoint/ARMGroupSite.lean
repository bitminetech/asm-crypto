import Proofs.BlsG2Decode.Canonical
import Proofs.BlsCoreVerifyPoint.ARMGroupLayout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.ARM64 (loc slot flagRegion usage frame low)

open Crypto.BlsG2InSubgroup.ARM64 (Resources scopeAt imageRegion constants LinkedTables)

def groupBase (base : Address) :=
  base + BitVec.ofInt 64 CallSite.group.delta

structure GroupSite (base : Address) (s : State) : Prop where
  aligned : s.spAligned = true
  alignedBase : base.toNat % 8 = 0
  alignedReturn : (s.readReg64 .lr).toNat % 4 = 0
  flagAligned : (s.readReg64 .x1).toNat % 8 = 0
  code : ∀ i, (Crypto.BlsG2InSubgroup.ARM64.imageAt base i).CodeLoaded s.mem
  codeValid : ∀ i, (imageRegion base i).Valid
  separate : ∀ p, (scopeAt base s).exclusive p → ¬(scopeAt base s).shared p
  tables : LinkedTables base s.mem
  reads : ∀ i p, (slot s i).Contains p → s.mem.canRead p 1 = true
  pools : ∀ p, constants base p → s.mem.canRead p 1 = true
  readStack : ∀ p, (groupStack s).Contains p → s.mem.canRead p 1 = true
  writes : ∀ p, (scopeAt base s).exclusive p → s.mem.canWrite p 1 = true

def group_call (p : Entry l msg dst base a) (h : Landing l msg (stack a) base .group s)
    (ok : Parsed l (wire l (memory a)) (memory s))
    (u : GroupSite (groupBase base) s) : Resources (groupBase base) := by
  have v := p.inputs.space
  have g := v.parse_output
  have src : s.readReg64 .x0 = l.r := h.actual.1
  have dst : s.readReg64 .x1 = (stack a).body := h.actual.2
  have top : 16 ≤ (stack a).own := by change _ ≤ 112;decide
  have st : groupStack s = stackRegion (stack a).child 3488 := by
    change stackRegion (s.sp) 3488 = _
    rw [h.sp]
  have fo : flagRegion s = flag (stack a) := by
    change Region.mk (s.readReg64 .x1) 8 = _
    rw [dst];rfl
  have cap : 3488 ≤ (stack a).depth := by change _ ≤ 3856;decide
  have room : 3488 ≤ (s.sp).toNat := by rw [h.sp];exact cap.trans (Stack.available v.room)
  have si : slot s .input = l.slot .signature := by
    change Region.mk (s.readReg64 .x0) 288 = _
    rw [src];rfl
  have aligned := u.flagAligned
  change (s.readReg64 .x1).toNat % 8 = 0 at aligned
  rw [dst] at aligned
  have base8 : (groupStack s).base.toNat % 8 = 0 := by
    change ((s.sp) - 3488#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le (by change 3488 ≤ (s.sp).toNat;exact room), h.sp]
    change ((stack a).child.toNat - 3488) % 8 = 0
    have eq : (stack a).child.toNat = (stack a).body.toNat - 0 := by
      unfold Stack.child
      rw [BitVec.toNat_sub_of_le]
      · rfl
      · change 0 ≤ (stack a).body.toNat
        have fit : 3968 ≤ (a.sp).toNat := v.room
        change 0 ≤ ((a.sp) - 112#64).toNat
        rw [BitVec.toNat_sub_of_le (by change 112 ≤ (a.sp).toNat;omega)]
        change 0 ≤ (a.sp).toNat - 112
        omega
    omega
  have geom : GroupLayout s :=
    ⟨by rw [st];exact Stack.child_valid v.room cap,by rw [si];exact g.1,
     by rw [st,si];exact v.outside cap (v.layout.inside .signature),
     by rw [src];exact g.2.1,base8⟩
  have canon : BlsG2Mul.Canonical (memory s) (loc s .input) := by
    change BlsG2Mul.Canonical _ (s.readReg64 .x0)
    rw [src]
    exact BlsG2Decode.parser_canonical ok.point rfl
  exact {
    cpu := s
    pc := h.pc
    live := h.live
    aligned := u.aligned
    alignedBase := u.alignedBase
    alignedReturn := u.alignedReturn
    layout := geom.buffers
    available := room
    flagValid := by rw [fo];exact flag_valid v.room top
    flagAligned := u.flagAligned
    flagApart := by change (groupStack s).Disjoint (flagRegion s);rw [st,fo];exact fun p hit => Stack.child_local v.room cap p ⟨hit.1,flag_local v.room top p hit.2⟩
    inStack := geom.inside
    childApart := geom.child
    savedApart := geom.saved
    code := u.code
    codeValid := u.codeValid
    separate := u.separate
    tables := u.tables
    reads := u.reads
    pools := u.pools
    readStack := u.readStack
    writes := u.writes
    canonical := canon
  }

theorem group_cpu (p : Entry l msg dst base a) (h : Landing l msg (stack a) base .group s)
    (ok : Parsed l (wire l (memory a)) (memory s))
    (u : GroupSite (groupBase base) s) : (group_call p h ok u).cpu = s := by
  rfl

#print axioms group_cpu

end Crypto.BlsCoreVerifyPoint.ARM64.Stages

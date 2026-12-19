import Proofs.BlsG2Decode.Canonical
import Proofs.BlsCoreVerifyPoint.RISCVGroupLayout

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

open Crypto.RISCV64.SailPort
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)
open Crypto.BlsG2InSubgroup.RISCV64 (Resources scopeAt Program subgroupStatic subgroupPools target Tables)

def groupBase (base : Addr) :=
  base + BitVec.ofInt 64 CallSite.group.delta

structure GroupSite (base : Addr) (s : CPU) : Prop where
  aligned : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  flagAligned : (s.reg 11).toNat % 8 = 0
  flagRAM : RAMWindow (s.reg 11) 8
  stackRAM : RAMWindow (groupStack s).base 3488
  slotRAM : ∀ i, RAMWindow (slot s i).base 288
  program : Program (scopeAt s) s s
  baseEven : s.pc.toNat % 2 = 0
  padding : Suffix s.mem s.pc BlsG2InSubgroupImage.riscvInstructions #[0x13,0x00]
  separate : ∀ p, (scopeAt s).exclusive p → ¬(scopeAt s).shared p
  tables : ∀ k (t : CPU), t.pc = target s.pc k →
    (∀ p, subgroupStatic (target s.pc k) t p k → t.mem.cells p = s.mem.cells p) →
    Tables (target s.pc k) t k
  reads : ∀ i p, (slot s i).Contains p → s.mem.canRead p 1 = true
  pools : ∀ k (t : CPU), t.pc = target s.pc k →
    ∀ p, subgroupPools (target s.pc k) t p k → s.mem.canRead p 1 = true
  readStack : ∀ p, (groupStack s).Contains p → s.mem.canRead p 1 = true
  writes : ∀ p, (scopeAt s).exclusive p → s.mem.canWrite p 1 = true

def group_call (p : Entry l msg dst base a) (h : Landing l msg (stack a) base .group s)
    (ok : Parsed l (wire l (memory a)) (memory s))
    (u : GroupSite (groupBase base) s) : Resources (groupBase base) := by
  have v := p.inputs.space
  have g := v.parse_output
  have src : s.reg 10#5 = l.r := h.actual.1
  have dst : s.reg 11#5 = (stack a).body := h.actual.2
  have top : 16 ≤ (stack a).own := by change _ ≤ 128;decide
  have st : groupStack s = stackRegion (stack a).child 3488 := by
    change stackRegion (s.reg 2#5) 3488 = _
    rw [h.sp]
  have fo : flagRegion s = flag (stack a) := by
    change Region.mk (s.reg 11#5) 8 = _
    rw [dst];rfl
  have cap : 3488 ≤ (stack a).depth := by change _ ≤ 3952;decide
  have room : 3488 ≤ (s.reg 2#5).toNat := by rw [h.sp];exact cap.trans (Stack.available v.room)
  have si : slot s .input = l.slot .signature := by
    change Region.mk (s.reg 10#5) 288 = _
    rw [src];rfl
  have aligned := u.flagAligned
  change (s.reg 11#5).toNat % 8 = 0 at aligned
  rw [dst] at aligned
  have base8 : (groupStack s).base.toNat % 8 = 0 := by
    change ((s.reg 2#5) - 3488#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le (by change 3488 ≤ (s.reg 2#5).toNat;exact room), h.sp]
    change ((stack a).child.toNat - 3488) % 8 = 0
    have eq : (stack a).child.toNat = (stack a).body.toNat - 0 := by
      unfold Stack.child
      rw [BitVec.toNat_sub_of_le]
      · rfl
      · change 0 ≤ (stack a).body.toNat
        have fit : 4080 ≤ (a.reg 2#5).toNat := v.room
        change 0 ≤ ((a.reg 2#5) - 128#64).toNat
        rw [BitVec.toNat_sub_of_le (by change 128 ≤ (a.reg 2#5).toNat;omega)]
        change 0 ≤ (a.reg 2#5).toNat - 128
        omega
    omega
  have geom : GroupLayout s :=
    ⟨by rw [st];exact Stack.child_valid v.room cap,by rw [si];exact g.1,
     by rw [st,si];exact v.outside cap (v.layout.inside .signature),
     by rw [src];exact g.2.1,base8⟩
  have canon : BlsG2Mul.Canonical (memory s) (loc s .input) := by
    change BlsG2Mul.Canonical _ (s.reg 10#5)
    rw [src]
    exact BlsG2Decode.parser_canonical ok.point rfl
  exact {
    cpu := s
    pc := h.pc
    aligned := u.aligned
    returnAligned := u.returnAligned
    layout := geom.buffers
    available := room
    flagValid := by rw [fo];exact flag_valid v.room top
    flagAligned := u.flagAligned
    flagRAM := u.flagRAM
    flagApart := by change (groupStack s).Disjoint (flagRegion s);rw [st,fo];exact fun p hit => Stack.child_local v.room cap p ⟨hit.1,flag_local v.room top p hit.2⟩
    inStack := geom.inside
    childApart := geom.child
    savedApart := geom.saved
    stackRAM := u.stackRAM
    slotRAM := u.slotRAM
    program := u.program
    baseEven := u.baseEven
    padding := u.padding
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

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages

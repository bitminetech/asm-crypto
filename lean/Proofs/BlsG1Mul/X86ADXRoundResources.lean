import Proofs.BlsG1Mul.X86ADXLatch
import Proofs.BlsG1Mul.X86ADXSelectPreserve
import Proofs.BlsG1Mul.X86ADXInfinityTrace
import Proofs.BlsG1Mul.X86ADXPreparedPublic

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.BlsG1Add.Standard.X86_64.ADX (oneRegion point_agrees)
open Crypto.BlsG1Mul.Standard.X86_64 (Workspace childWorkspace workspace_regions_valid workspace_regions_inside loaded_from_cells pool_words_from_cells pool_inverse_from_cells)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

def scalarRegion (s : Cpu) : Region := ⟨s.regs.get .r13,32⟩

structure RoundResources (base : Val) (auth : Authority) (s : Cpu) : Prop where
  work : Workspace auth (s.regs.get .rsp)
  code : loaded instructions base s
  codeValid : (⟨base,byteLength instructions⟩ : Region).Valid
  codeAccess : CodeAuthority instructions base auth
  codeOutside : ∀ p, (⟨base,byteLength instructions⟩ : Region).Contains p → ¬(childWorkspace (s.regs.get .rsp)).Contains p
  doubleImage : DoubleChild.ImageResources base auth s
  addImage : AddChild.ImageResources base auth s
  doublePool : DoubleChild.PoolResources base auth s s
  addPool : AddChild.PoolResources base auth s s
  doubleTarget : canonical (doubleBase base) = true
  addTarget : canonical (addBase base) = true
  pointValid : (pointRegion (s.regs.get .rbp)).Valid
  pointAway : (childWorkspace (s.regs.get .rsp)).Disjoint (pointRegion (s.regs.get .rbp))
  pointRead : ∀ p, (pointRegion (s.regs.get .rbp)).Contains p → canonical p = true ∧ auth.readable p
  scalarValid : (scalarRegion s).Valid
  scalarAway : (childWorkspace (s.regs.get .rsp)).Disjoint (scalarRegion s)
  scalarRead : ∀ p, (scalarRegion s).Contains p → canonical p = true ∧ auth.readable p

theorem RoundResources.site {base : Val} {auth : Authority} {s : Cpu} (r : RoundResources base auth s)
    {off : Val} (pc : s.rip = base+off) (live : s.ms = none) : Site base auth s off :=
  ⟨pc,live,r.code,r.codeAccess,r.work⟩

theorem RoundResources.canonical {base : Val} {auth : Authority} {s : Cpu} (r : RoundResources base auth s)
    (j : Nat) (h : j < byteLength instructions) :
    X86.canonical (base+BitVec.ofNat 64 j) = true := (r.codeAccess.code j h).1

theorem selected_access {auth : Authority} {s : Cpu} (base : Val) (r : RoundResources base auth s) :
    SelectorRights auth s := by
  have dst := (workspace_regions_valid _ r.work.valid).2.2.2.2.1
  have dstInside := (workspace_regions_inside _ r.work.valid).2.2.2.2.1
  have inside (i : Fin 18) (p : Val) (hit : DataByte ⟨false,s.regs.get .rsp+BitVec.ofNat 64 (i.val*8)+144#64,8⟩ p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by
    obtain ⟨j,hj,rfl⟩ := hit
    apply dstInside
    rw [show s.regs.get .rsp+BitVec.ofNat 64 (i.val*8)+144#64+BitVec.ofNat 64 j =
      (s.regs.get .rsp+144#64)+BitVec.ofNat 64 (i.val*8+j) by rw [BitVec.ofNat_add]; bv_omega]
    exact caller_region_contains_offset _ dst _ (by change i.val*8+j < 144; have := i.isLt; change j < 8 at hj; omega)
  refine ⟨fun i p h => r.work.read p (inside i p h),fun i p h => r.work.write p (inside i p h),?_⟩
  rintro i _ ⟨j,hj,rfl⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact r.pointRead _ (caller_region_contains_offset _ r.pointValid _ (by
    change i.val*8+j < 144; have := i.isLt; change j < 8 at hj; omega))

theorem scalar_access {auth : Authority} {s : Cpu} (base : Val) (r : RoundResources base auth s) (i : Fin 256) :
    ∀ p, DataByte ⟨false,scalarLimb s i,8⟩ p → canonical p = true ∧ auth.readable p := by
  rintro _ ⟨j,hj,rfl⟩
  rw [scalarLimb,BitVec.add_assoc,← BitVec.ofNat_add]
  exact r.scalarRead _ (caller_region_contains_offset _ r.scalarValid _ (by
    change 8 * (i.val/64)+j < 32; have := i.isLt; change j < 8 at hj; omega))

theorem infinity_access {auth : Authority} {s : Cpu} (base : Val) (r : RoundResources base auth s) :
    (⟨oneLiteral base,48⟩ : Region).Valid ∧
    (pointRegion (s.regs.get .rsp+144#64)).Valid ∧ (pointRegion (s.regs.get .rsp+192#64)).Valid ∧
    (pointRegion (s.regs.get .rsp+144#64)).Disjoint ⟨oneLiteral base,48⟩ ∧
    (pointRegion (s.regs.get .rsp+192#64)).Disjoint ⟨oneLiteral base,48⟩ ∧
    (∀ i : Fin 6, ReadWord auth (oneLiteral base+BitVec.ofNat 64 (8 * (i.val : Nat)))) ∧
    (∀ i : Fin 18, WriteWord auth (s.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) := by
  have same := one_literal_is_child_pool base
  have loV := (workspace_regions_valid _ r.work.valid).2.2.2.2.1
  have loI := (workspace_regions_inside _ r.work.valid).2.2.2.2.1
  have shape : pointRegion (s.regs.get .rsp+192#64) = slice (childWorkspace (s.regs.get .rsp)) 1584 144 := by
    unfold pointRegion slice childWorkspace
    congr 1
    bv_omega
  have hiV : (pointRegion (s.regs.get .rsp+192#64)).Valid := by
    rw [shape]; exact slice_valid _ _ _ r.work.valid (by decide : 1584+144 ≤ 1824) (by decide)
  have hiI (p) (h : (pointRegion (s.regs.get .rsp+192#64)).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by
    rw [shape] at h
    exact slice_inside _ _ _ r.work.valid (by decide : 1584+144 ≤ 1824) (by decide) p h
  have poolV := same ▸ r.addPool.oneValid
  refine ⟨poolV,loV,hiV,fun p h => r.addPool.oneOutside p (same.symm ▸ h.2) (loI p h.1),
    fun p h => r.addPool.oneOutside p (same.symm ▸ h.2) (hiI p h.1),?_,?_⟩
  · intro i j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply r.addPool.oneRead
    rw [same]
    exact caller_region_contains_offset _ poolV _ (by change 8 * (i.val : Nat)+j < 48; have := i.isLt; omega)
  · intro i j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply r.work.write
    apply loI
    exact caller_region_contains_offset _ loV _ (by change 8 * (i.val : Nat)+j < 144; have := i.isLt; omega)

theorem resources_move {base : Val} {auth : Authority} {s t : Cpu} (r : RoundResources base auth s)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (point : t.regs.get .rbp = s.regs.get .rbp)
    (scalar : t.regs.get .r13 = s.regs.get .r13)
    (frame : ∀ addr, ¬(childWorkspace (s.regs.get .rsp)).Contains addr → (byteView t.mem).cells addr = (byteView s.mem).cells addr) :
    RoundResources base auth t := by
  have dPool (op : Crypto.BlsG1Double.Operation) (addr : Val)
      (hit : (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).Contains addr) :=
    frame addr (r.doublePool.outside op addr hit)
  have aPool (op : Crypto.BlsG1Double.Operation) (addr : Val)
      (hit : (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op).Contains addr) :=
    frame addr (r.addPool.outside op addr hit)
  have one (addr : Val) (hit : (oneRegion (addBase base)).Contains addr) := frame addr (r.addPool.oneOutside addr hit)
  have oneEq := pool_words_from_cells r.addPool.oneValid (by exact (by decide : 48 ≤ 48)) one
  have scalarEq : scalarRegion t = scalarRegion s := by unfold scalarRegion; rw [scalar]
  refine ⟨sp.symm ▸ r.work,loaded_from_cells r.code r.codeValid (fun p hit => frame p (r.codeOutside p hit)),
    r.codeValid,r.codeAccess,fun p h => sp.symm ▸ r.codeOutside p h,
    ?_,?_,?_,?_,r.doubleTarget,r.addTarget,point.symm ▸ r.pointValid,
    ?_,?_,scalarEq.symm ▸ r.scalarValid,?_,?_⟩
  · exact ⟨fun i => loaded_from_cells (r.doubleImage.loaded i) (r.doubleImage.extent i)
      (fun p h => frame p (r.doubleImage.outside i p h)),
      r.doubleImage.extent,r.doubleImage.execute,fun i p h => sp.symm ▸ r.doubleImage.outside i p h,
      r.doubleImage.callee,r.doubleImage.resume⟩
  · exact ⟨fun i => loaded_from_cells (r.addImage.loaded i) (r.addImage.extent i)
      (fun p h => frame p (r.addImage.outside i p h)),
      r.addImage.extent,r.addImage.execute,fun i p h => sp.symm ▸ r.addImage.outside i p h,
      r.addImage.callee,r.addImage.resume,r.addImage.double,r.addImage.selector,r.addImage.doubleResume,r.addImage.selectorResume⟩
  · refine ⟨r.doublePool.valid,fun i p h => sp.symm ▸ r.doublePool.outside i p h,r.doublePool.read,?_,?_⟩
    · intro op
      exact (pool_words_from_cells (r.doublePool.valid op)
        (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))
        (dPool op)).trans (r.doublePool.modulus op)
    · exact (pool_inverse_from_cells (r.doublePool.valid .mul) rfl (dPool .mul)).trans r.doublePool.inverse
  · refine ⟨r.addPool.valid,fun i p h => sp.symm ▸ r.addPool.outside i p h,
      r.addPool.read,?_,?_,r.addPool.oneValid,fun p h => sp.symm ▸ r.addPool.oneOutside p h,r.addPool.oneRead,
      (congrArg Crypto.BlsFpNeg.Words.value oneEq).trans r.addPool.one⟩
    · intro op
      exact (pool_words_from_cells (r.addPool.valid op)
        (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))
        (aPool op)).trans (r.addPool.modulus op)
    · exact (pool_inverse_from_cells (r.addPool.valid .mul) rfl (aPool .mul)).trans r.addPool.inverse
  · simpa only [sp,point] using r.pointAway
  · simpa only [point] using r.pointRead
  · simpa only [sp,scalarEq] using r.scalarAway
  · simpa only [scalarEq] using r.scalarRead

theorem point_preserved {base : Val} {auth : Authority} {s t : Cpu} (r : RoundResources base auth s)
    (point : t.regs.get .rbp = s.regs.get .rbp)
    (frame : ∀ addr, ¬(childWorkspace (s.regs.get .rsp)).Contains addr → (byteView t.mem).cells addr = (byteView s.mem).cells addr) :
    pointValue (byteView t.mem) (t.regs.get .rbp) = pointValue (byteView s.mem) (s.regs.get .rbp) := by
  rw [point]
  exact point_agrees _ _ _ r.pointValid (fun p h => frame p (fun work => r.pointAway p ⟨work,h⟩))

theorem scalar_preserved {base : Val} {auth : Authority} {s t : Cpu} (r : RoundResources base auth s)
    (scalar : t.regs.get .r13 = s.regs.get .r13)
    (frame : ∀ addr, ¬(childWorkspace (s.regs.get .rsp)).Contains addr → (byteView t.mem).cells addr = (byteView s.mem).cells addr) :
    readLimbs t.mem (t.regs.get .r13) = readLimbs s.mem (s.regs.get .r13) := by
  rw [scalar]
  have word (i : Fin 4) :
      t.mem.readSize .q (s.regs.get .r13+BitVec.ofNat 64 (8 * (i.val : Nat))) =
      s.mem.readSize .q (s.regs.get .r13+BitVec.ofNat 64 (8 * (i.val : Nat))) := by
    rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply frame
    intro hit
    exact r.scalarAway _ ⟨hit,caller_region_contains_offset _ r.scalarValid _ (by
      change 8 * (i.val : Nat)+j.val < 32; have := i.isLt; have := j.isLt; omega)⟩
  unfold readLimbs
  congr 1
  · simpa only [show BitVec.ofNat 64 (8*(0 : Fin 4).val) = 0#64 from rfl,BitVec.add_zero] using word 0
  · exact word 1
  · exact word 2
  · exact word 3

#print axioms resources_move
#print axioms infinity_access
#print axioms scalar_preserved
end Crypto.BlsG1Mul.Standard.X86_64.ADX

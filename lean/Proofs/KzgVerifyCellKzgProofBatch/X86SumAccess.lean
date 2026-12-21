import Proofs.KzgFft.X86Returned
import Proofs.KzgVerifyCellKzgProofBatch.TotalBounds
import Proofs.KzgVerifyCellKzgProofBatch.X86SumPair

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.FrAdd Crypto.Kzg.FrAdd.X86_64
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs loaded)

structure AccessAt (base : Address) (authority : Crypto.Baseline.Authority) (cpu : Cpu) : Prop where
  code : loaded x86Instructions base cpu
  stackAligned : (stackAddr cpu).toNat % 16 = 8
  resultAligned : (resultAddr cpu).toNat % 8 = 0
  inputAligned : (inputAddr cpu).toNat % 8 = 0
  rightAligned : (rightAddr cpu).toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (stackAddr cpu)) = true
  codeExtent : (codeRegion base).Valid
  constantExtent : (constantRegion base).Valid
  constantMatch : readLimbs cpu.mem (base + BitVec.ofNat 64 x86ModulusOffset) = modulusWords
  separatesCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  separatesConstant : (fieldRegion (resultAddr cpu)).Disjoint (constantRegion base)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  constantAccess : ∀ p, (constantRegion base).Contains p → canonical p = true ∧ authority.readable p
  linkAccess : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  inputAccess : ∀ p, (fieldRegion (inputAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  rightAccess : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → canonical p = true ∧ authority.writable p
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p

def AccessAt.invoke {base : Address} {auth : Crypto.Baseline.Authority} (r : AccessAt base auth s)
    (pc : s.rip = base) (live : s.ms = none)
    (b : Totals.Bounds (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx))
    (link : (stackRegion s).Valid)
    (sep : (fieldRegion (resultAddr s)).Disjoint (stackRegion s)) :
    Crypto.Kzg.FrAdd.X86_64.Invocation base :=
  ⟨s,auth,pc,r.code,live,r.stackAligned,r.resultAligned,r.inputAligned,r.rightAligned,
    r.returnCanonical,r.codeExtent,r.constantExtent,r.constantMatch,b.left,b.right,link,
    b.validResult,b.validLeft,b.validRight,r.separatesCode,r.separatesConstant,sep,r.codeAccess,
    r.constantAccess,r.linkAccess,r.inputAccess,r.rightAccess,r.writable,b.freeLeft,b.freeRight,
    r.executableReadOnly⟩

attribute [local irreducible] args located launch result

theorem Visit.bounds (h : Visit c l v p y u i s) :
    Totals.Bounds (byteView (launch c s).mem)
      ((launch c s).regs.get .rdi) ((launch c s).regs.get .rsi) ((launch c s).regs.get .rdx) := by
  obtain ⟨a,b,d,_⟩ := h.fields
  rw [a,b,d]
  exact h.operands.bounds h.fetch.bank.room h.space.1 rfl h.space.2.2

theorem Visit.link (h : Visit c l v p y u i s) :
    (stackRegion (launch c s)).Valid ∧
    (fieldRegion (resultAddr (launch c s))).Disjoint (stackRegion (launch c s)) := by
  obtain ⟨_,_,d,sp,_⟩ := h.fields
  rw [stackRegion,stackAddr,resultAddr,sp,d]
  have room := h.fetch.bank.room.space.room
  change (stack u).returnSlot.Valid ∧ (sumSlot u).Disjoint (stack u).returnSlot
  constructor
  · rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid room)
      (by change 3688 + 8 ≤ 3944; decide)
  · intro q hit
    exact Stack.link_local room q ⟨hit.2,Crypto.HMACSHA256.regionSlice_inside _ _ _
      (Stack.local_valid room) (by change 128 + 32 ≤ 248; decide) q hit.1⟩

#print axioms Visit.link

theorem Visit.site (h : Visit c l v p y u i s)
    (r : AccessAt (Sum.target c) c.auth (launch c s)) : Site c l v p y u i s := by
  have pc : (launch c s).rip = Sum.target c := by unfold launch Sum.target; rfl
  have live : (launch c s).ms = none := by
    have eq (z : Cpu) : (Calls.entered call c.base z).ms = z.ms := rfl
    unfold launch
    rw [eq]
    exact h.ready.1.2.2.2.2.2.2.2.trans h.fetch.live
  exact ⟨h,r.invoke pc live h.bounds h.link.1 h.link.2,⟨rfl,rfl⟩⟩

#print axioms AccessAt.invoke
#print axioms Visit.bounds
#print axioms Visit.site
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum

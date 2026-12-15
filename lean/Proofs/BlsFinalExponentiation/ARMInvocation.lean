import Proofs.BlsFinalExponentiation.ARMBody

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (whole isCanonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Arm64 (State)

def buffers (s : State) (size : Nat) : Buffers :=
  ⟨s.readReg64 .x0,s.readReg64 .x2,⟨s.readReg64 .x1,size⟩⟩

def stack (s : State) := stackRegion s.sp 3760
def saves (s : State) := stackRegion s.sp 96
def children (s : State) := stackRegion (s.sp - 96#64) 3664

def parameters (base : Word) (s : State) (size : Nat) : BorrowScope where
  shared p := (∃ i, (imageRegion base i).Contains p) ∨ Constant base p ∨
    (whole (buffers s size).src).Contains p
  exclusive p := (stack s).Contains p ∨ (whole (buffers s size).dst).Contains p ∨
    (buffers s size).work.Contains p

structure Invocation (base : Word) where
  cpu : State
  size : Nat
  pc : cpu.pc = base
  live : cpu.status = .Running
  stackAligned : cpu.spAligned = true
  available : 3760 ≤ cpu.sp.toNat
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  valid : (buffers cpu size).Valid
  extent : cpu.mem.read64 (cpu.readReg64 .x1) = BitVec.ofNat 64 size
  canonical : isCanonical cpu.mem (cpu.readReg64 .x0)
  placement : Placement base
  loaded : ∀ i, (Image.program base i).CodeLoaded cpu.mem
  tables : TableData base cpu.mem
  stackInput : (stack cpu).Disjoint (whole (cpu.readReg64 .x0))
  stackOutput : (stack cpu).Disjoint (whole (cpu.readReg64 .x2))
  stackWork : (stack cpu).Disjoint (buffers cpu size).work
  readConstants : ∀ p, Constant base p → cpu.mem.canRead p 1 = true
  readInput : ∀ p, (whole (cpu.readReg64 .x0)).Contains p → cpu.mem.canRead p 1 = true
  readExclusive : ∀ p, (parameters base cpu size).exclusive p → cpu.mem.canRead p 1 = true
  writeExclusive : ∀ p, (parameters base cpu size).exclusive p → cpu.mem.canWrite p 1 = true
  separated : ∀ p, (parameters base cpu size).exclusive p →
    ¬Constant base p ∧ ∀ i, ¬(imageRegion base i).Contains p

variable {base : Word}

def Invocation.layout (c : Invocation base) :=
  (buffers c.cpu c.size).layout (tableBase base) (children c.cpu)

theorem children_eq (s : State) : children s = Crypto.HMACSHA256.regionSlice (stack s) 0 3664 := by
  unfold stack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  apply congrArg (fun p => Region.mk p 3664)
  change s.sp - 96#64 - 3664#64 = s.sp - 3760#64
  bv_omega

theorem saves_eq (s : State) : saves s = Crypto.HMACSHA256.regionSlice (stack s) 3664 96 := by
  unfold stack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.room (c : Invocation base) : 3664 ≤ (c.cpu.sp - 96#64).toNat := by
  have h := c.available
  rw [BitVec.toNat_sub_of_le (by change 96 ≤ c.cpu.sp.toNat; omega)]
  change 3664 ≤ c.cpu.sp.toNat - 96
  omega

theorem Invocation.stackValid (c : Invocation base) : (stack c.cpu).Valid :=
  stackRegion_valid _ _ c.available

theorem Invocation.child_inside (c : Invocation base) (p : Word) (hit : (children c.cpu).Contains p) :
    (stack c.cpu).Contains p := by
  rw [children_eq] at hit
  exact regionSlice_inside _ 0 3664 c.stackValid (by exact of_decide_eq_true rfl) p hit

theorem Invocation.save_inside (c : Invocation base) (p : Word) (hit : (saves c.cpu).Contains p) :
    (stack c.cpu).Contains p := by
  rw [saves_eq] at hit
  exact regionSlice_inside _ 3664 96 c.stackValid (by exact of_decide_eq_true rfl) p hit

theorem Invocation.layoutValid (c : Invocation base) (fit : needed ≤ c.size) : c.layout.Valid :=
  Buffers.toLayout c.valid fit c.placement.exponents
    (fun p h => c.stackInput p ⟨c.child_inside p h.1,h.2⟩)
    (fun p h => c.stackOutput p ⟨c.child_inside p h.1,h.2⟩)
    (fun p h => c.stackWork p ⟨c.child_inside p h.1,h.2⟩)

theorem Invocation.owns (c : Invocation base) (fit : needed ≤ c.size) (p : Word) (hit : Changed c.layout p) :
    (parameters base c.cpu c.size).exclusive p := by
  rcases hit with stk | ⟨i,dst,w⟩
  · exact .inl (c.child_inside p stk)
  · exact .inr (Slot.writable c.valid fit (c.layoutValid fit) dst p w)

theorem Invocation.resources (c : Invocation base) (fit : needed ≤ c.size) :
    Resources base c.layout c.cpu := by
  refine ⟨c.placement,c.layoutValid fit,rfl,Buffers.slot_aligned c.valid fit _ _,c.loaded,c.tables,
    c.readConstants,?_,fun p hit => c.readExclusive p (.inl (c.child_inside p hit)),?_⟩
  · intro i p hit
    by_cases src : i = .input
    · subst i
      rw [Slot.region,input_address] at hit
      exact c.readInput p hit
    exact c.readExclusive p (c.owns fit p (.inr ⟨i,src,hit⟩))
  · intro p hit
    exact ⟨c.writeExclusive p (c.owns fit p hit),c.separated p (c.owns fit p hit)⟩

end Crypto.BlsFinalExponentiation.ARM64

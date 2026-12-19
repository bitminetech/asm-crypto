import Proofs.BlsFinalExponentiation.RISCVBody

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFp12Mul (whole isCanonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

def buffers (s : CPU) (size : Nat) : Buffers :=
  ⟨s.reg 10#5,s.reg 12#5,⟨s.reg 11#5,size⟩⟩

def stack (s : CPU) := stackRegion (s.reg 2#5) 3840
def saves (s : CPU) := stackRegion (s.reg 2#5) 112
def children (s : CPU) := stackRegion (s.reg 2#5 - 112#64) 3728

def parameters (start s : CPU) (size : Nat) : BorrowScope where
  shared p := Text start p ∨ Constant start p ∨ (whole (s.reg 10#5)).Contains p
  exclusive p := (stack s).Contains p ∨ (whole (s.reg 12#5)).Contains p ∨ (buffers s size).work.Contains p

structure Entry (start cpu : CPU) (size : Nat) : Prop where
  pc : cpu.pc = start.pc
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  available : 3840 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (stack cpu).base 3840
  sourceRAM : RAMWindow (cpu.reg 10#5) 576
  resultRAM : RAMWindow (cpu.reg 12#5) 576
  workRAM : RAMWindow (cpu.reg 11#5) size
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  valid : (buffers cpu size).Valid
  extent : cpu.mem.read64 (cpu.reg 11#5) = BitVec.ofNat 64 size
  canonical : isCanonical cpu.mem (cpu.reg 10#5)
  placed : Placed start cpu.mem
  tables : Tables start cpu.mem
  stackInput : (stack cpu).Disjoint (whole (cpu.reg 10#5))
  stackOutput : (stack cpu).Disjoint (whole (cpu.reg 12#5))
  stackWork : (stack cpu).Disjoint (buffers cpu size).work
  readConstants : ∀ p, Constant start p → cpu.mem.canRead p 1 = true
  readInput : ∀ p, (whole (cpu.reg 10#5)).Contains p → cpu.mem.canRead p 1 = true
  readExclusive : ∀ p, (parameters start cpu size).exclusive p → cpu.mem.canRead p 1 = true
  writeExclusive : ∀ p, (parameters start cpu size).exclusive p → cpu.mem.canWrite p 1 = true
  separated : ∀ p, (parameters start cpu size).exclusive p → ¬Constant start p ∧ ¬Text start p

structure Invocation (base : Addr) where
  start : CPU
  cpu : CPU
  size : Nat
  pc : start.pc = base
  entry : Entry start cpu size
  -- Nested calls run with the caller's permissions. The frame still uses only
  -- the local write set defined by parameters.
  ambient : BorrowScope
  cover : ∀ p, Text start p → ambient.protected p
  immutable : ∀ p, Constant start p → ¬ambient.exclusive p
  permissions : ScopedPermissions ambient cpu.mem

variable {base : Addr}

def Invocation.scope (c : Invocation base) := parameters c.start c.cpu c.size

def Invocation.layout (c : Invocation base) :=
  (buffers c.cpu c.size).layout (tableBase c.start) (children c.cpu)

theorem children_eq (s : CPU) : children s = Crypto.HMACSHA256.regionSlice (stack s) 0 3728 := by
  unfold stack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  apply congrArg (fun p => Region.mk p 3728)
  change (s.reg 2#5) - 112#64 - 3728#64 = (s.reg 2#5) - 3840#64
  bv_omega

theorem saves_eq (s : CPU) : saves s = Crypto.HMACSHA256.regionSlice (stack s) 3728 112 := by
  unfold stack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.room (c : Invocation base) : 3728 ≤ ((c.cpu.reg 2#5) - 112#64).toNat := by
  have h := c.entry.available
  rw [BitVec.toNat_sub_of_le (by change 112 ≤ (c.cpu.reg 2#5).toNat; omega)]
  change 3728 ≤ (c.cpu.reg 2#5).toNat - 112
  omega

theorem Invocation.stackValid (c : Invocation base) : (stack c.cpu).Valid :=
  stackRegion_valid _ _ c.entry.available

theorem Invocation.child_inside (c : Invocation base) (p : Addr) (hit : (children c.cpu).Contains p) :
    (stack c.cpu).Contains p := by
  rw [children_eq] at hit
  exact regionSlice_inside _ 0 3728 c.stackValid (by exact of_decide_eq_true rfl) p hit

theorem Invocation.save_inside (c : Invocation base) (p : Addr) (hit : (saves c.cpu).Contains p) :
    (stack c.cpu).Contains p := by
  rw [saves_eq] at hit
  exact regionSlice_inside _ 3728 112 c.stackValid (by exact of_decide_eq_true rfl) p hit

theorem Invocation.layoutValid (c : Invocation base) (fit : needed ≤ c.size) : c.layout.Valid :=
  Buffers.toLayout c.entry.valid fit c.entry.tables.valid
    (fun p h => c.entry.stackInput p ⟨c.child_inside p h.1,h.2⟩)
    (fun p h => c.entry.stackOutput p ⟨c.child_inside p h.1,h.2⟩)
    (fun p h => c.entry.stackWork p ⟨c.child_inside p h.1,h.2⟩)

theorem Invocation.owns (c : Invocation base) (fit : needed ≤ c.size) (p : Addr) (hit : Writable c.layout p) :
    c.scope.exclusive p := by
  rcases hit with stk | ⟨i,dst,w⟩
  · exact .inl (c.child_inside p stk)
  · exact .inr (Slot.writable c.entry.valid fit (c.layoutValid fit) dst p w)

theorem Invocation.slotRAM (c : Invocation base) (fit : needed ≤ c.size) (i : Slot) :
    RAMWindow (i.address c.layout) 576 := by
  by_cases src : i = .input
  · subst i; rw [input_address]; exact c.entry.sourceRAM
  by_cases dst : i = .result
  · subst i; rw [output_address]; exact c.entry.resultRAM
  let k := (Argument.data i).offset
  have room : 8 + k + 576 ≤ c.size := by
    have max : k ≤ 2304 := by cases i <;> decide
    unfold needed at fit
    omega
  have eq : i.address c.layout = c.cpu.reg 11#5 + BitVec.ofNat 64 (8+k) := by
    cases i <;> first | contradiction | simp [k, Slot.address, Argument.address, Argument.base,
      Argument.offset, layout, Buffers.layout, buffers, BitVec.add_assoc]
  rw [eq]
  exact c.entry.workRAM.offset room (by decide)

theorem Invocation.resources (c : Invocation base) (fit : needed ≤ c.size) :
    Resources c.start c.ambient c.layout c.cpu := by
  have e := c.entry
  refine ⟨e.placed,c.layoutValid fit,rfl,fun i => ⟨i.valid (c.layoutValid fit),
    Buffers.slot_aligned e.valid fit _ _ i,c.slotRAM fit i⟩,?_,e.tables,
    fun p hit => ⟨e.readConstants p hit,c.immutable p hit⟩,?_,
    fun p hit => e.readExclusive p (.inl (c.child_inside p hit)),?_,
    c.cover,c.permissions⟩
  · change RAMWindow (children c.cpu).base 3728
    rw [children_eq]
    exact e.stackRAM.offset (k := 0) (by decide) (by decide)
  · intro i p hit
    by_cases src : i = .input
    · subst i
      rw [Slot.region,input_address] at hit
      exact e.readInput p hit
    exact e.readExclusive p (c.owns fit p (.inr ⟨i,src,hit⟩))
  · intro p hit
    exact ⟨e.writeExclusive p (c.owns fit p hit),e.separated p (c.owns fit p hit)⟩

end Crypto.BlsFinalExponentiation.RISCV64

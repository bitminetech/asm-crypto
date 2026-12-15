import Proofs.BlsFinalExponentiation.X86Body

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Mul (whole isCanonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Mul.X86_64 (Read Write)

def buffers (s : Cpu) (size : Nat) : Buffers :=
  ⟨s.regs.get .rdi,s.regs.get .rdx,⟨s.regs.get .rsi,size⟩⟩

def stack (s : Cpu) := stackRegion (s.regs.get .rsp) 3624
def saves (s : Cpu) := stackRegion (s.regs.get .rsp) 48
def children (s : Cpu) : Region := ⟨s.regs.get .rsp - 3624#64,3568⟩

variable [FeatureProfile]

def parameters (s : Cpu) (size : Nat) : BorrowScope where
  shared p := (∃ i, (text s i).Contains p) ∨ Constant s p ∨
    (returnSlot s).Contains p ∨ (whole (buffers s size).src).Contains p
  exclusive p := (stack s).Contains p ∨ (whole (buffers s size).dst).Contains p ∨
    (buffers s size).work.Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  size : Nat
  pc : cpu.rip = base
  live : cpu.ms = none
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  available : 3624 ≤ (cpu.regs.get .rsp).toNat
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  linkValid : (returnSlot cpu).Valid
  valid : (buffers cpu size).Valid
  extent : cpu.mem.readSize .q (cpu.regs.get .rsi) = BitVec.ofNat 64 size
  canonical : isCanonical (byteView cpu.mem) (cpu.regs.get .rdi)
  placed : Placed cpu cpu authority
  code : ∀ i, (text cpu i).Valid
  tables : Tables cpu cpu.mem
  stackInput : (stack cpu).Disjoint (whole (cpu.regs.get .rdi))
  stackOutput : (stack cpu).Disjoint (whole (cpu.regs.get .rdx))
  stackWork : (stack cpu).Disjoint (buffers cpu size).work
  readConstants : ∀ p, Constant cpu p → X86.canonical p = true ∧ authority.readable p
  readInput : Read (whole (cpu.regs.get .rdi)) authority
  readLink : Read (returnSlot cpu) authority
  readExclusive : ∀ p, (parameters cpu size).exclusive p → X86.canonical p = true ∧ authority.readable p
  writeExclusive : ∀ p, (parameters cpu size).exclusive p → X86.canonical p = true ∧ authority.writable p
  separated : ∀ p, (parameters cpu size).exclusive p → ¬(parameters cpu size).shared p
  permissions : ScopedAuthority (parameters cpu size) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p

variable {base : Val}

def Invocation.layout (c : Invocation base) :=
  (buffers c.cpu c.size).layout (tableBase c.cpu) (children c.cpu)

theorem children_eq (s : Cpu) : children s = Crypto.HMACSHA256.regionSlice (stack s) 0 3568 := by
  simp [children, stack, stackRegion,Crypto.HMACSHA256.regionSlice]

theorem saves_eq (s : Cpu) : saves s = Crypto.HMACSHA256.regionSlice (stack s) 3576 48 := by
  unfold stack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.room (c : Invocation base) : 3560 ≤ (c.cpu.regs.get .rsp - 56#64 - 8#64).toNat := by
  have h := c.available
  rw [BitVec.sub_sub]
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ (c.cpu.regs.get .rsp).toNat; omega)]
  change 3560 ≤ (c.cpu.regs.get .rsp).toNat - 64
  omega

theorem Invocation.stackValid (c : Invocation base) : (stack c.cpu).Valid :=
  stackRegion_valid _ _ c.available

theorem Invocation.child_inside (c : Invocation base) (p : Val) (hit : (children c.cpu).Contains p) :
    (stack c.cpu).Contains p := by
  rw [children_eq] at hit
  exact regionSlice_inside _ 0 3568 c.stackValid (by exact of_decide_eq_true rfl) p hit

theorem Invocation.save_inside (c : Invocation base) (p : Val) (hit : (saves c.cpu).Contains p) :
    (stack c.cpu).Contains p := by
  rw [saves_eq] at hit
  exact regionSlice_inside _ 3576 48 c.stackValid (by exact of_decide_eq_true rfl) p hit

theorem Invocation.layoutValid (c : Invocation base) (fit : needed ≤ c.size) : c.layout.Valid :=
  Buffers.toLayout c.valid fit c.tables.valid
    (fun p h => c.stackInput p ⟨c.child_inside p h.1,h.2⟩)
    (fun p h => c.stackOutput p ⟨c.child_inside p h.1,h.2⟩)
    (fun p h => c.stackWork p ⟨c.child_inside p h.1,h.2⟩)

theorem Invocation.owns (c : Invocation base) (fit : needed ≤ c.size) (p : Val) (hit : Changed c.layout p) :
    (parameters c.cpu c.size).exclusive p := by
  rcases hit with stk | ⟨i,dst,w⟩
  · exact .inl (c.child_inside p stk)
  · exact .inr (Slot.writable c.valid fit (c.layoutValid fit) dst p w)

theorem Invocation.resources (c : Invocation base) (fit : needed ≤ c.size) :
    Resources c.cpu c.authority c.layout c.cpu := by
  refine ⟨c.placed,c.code,c.layoutValid fit,rfl,Buffers.slot_aligned c.valid fit _ _,c.tables,
    c.readConstants,?_,fun p hit => c.readExclusive p (.inl (c.child_inside p hit)),?_,c.wx⟩
  · intro i p hit
    by_cases src : i = .input
    · subst i
      rw [Slot.region,input_address] at hit
      exact c.readInput p hit
    exact c.readExclusive p (c.owns fit p (.inr ⟨i,src,hit⟩))
  · intro p hit
    have away := c.separated p (c.owns fit p hit)
    exact ⟨c.writeExclusive p (c.owns fit p hit),fun k => away (.inr (.inl k)),
      fun i k => away (.inl ⟨i,k⟩)⟩

end Crypto.BlsFinalExponentiation.X86_64

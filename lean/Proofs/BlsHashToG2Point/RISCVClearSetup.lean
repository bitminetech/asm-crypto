import Proofs.BlsHashToG2Point.ClearSpace
import Proofs.BlsClearCofactor.RISCVResources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.ClearCall

open Crypto.BlsClearCofactor.RISCV64
open Crypto.BlsClearCofactor (Slot Buffers locations Site Callee)
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

structure Setup (l : Layout) (base : BitVec 64) (s : CPU) : Prop where
  room : Room l (s.reg 2) 2976
  src : s.reg 10 = l.addr .sum
  temp : s.reg 11 = l.addr .clear
  dst : s.reg 12 = l.point
  data : Canonical s.mem (l.addr .sum)

  bufferRead : ∀ p, l.buffer p → s.mem.canRead p 1 = true
  bufferWrite : ∀ p, l.buffer p → s.mem.canWrite p 1 = true
  stackWrite : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true
  bufferRAM : ∀ i, RAMWindow (l.slot i).base 288
  apart : ∀ p, (stack s).Contains p ∨ l.buffer p →
    ¬ (codeBytes s p ∨ (∃ k t, t.pc = target s.pc k ∧ cofactorStatic (target s.pc k) t p k))
  pc : s.pc = base
  aligned : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  stackRAM : RAMWindow (stack s).base 2976
  program : Program (scopeAt s) s s
  baseEven : s.pc.toNat % 2 = 0
  padding : Suffix s.mem s.pc riscvInstructions #[0x13,0x00]
  tables : ∀ k (t : CPU), t.pc = target s.pc k →
    (∀ p, cofactorStatic (target s.pc k) t p k → t.mem.cells p = s.mem.cells p) →
    Tables (target s.pc k) t k
  pools : ∀ k (t : CPU), t.pc = target s.pc k →
    ∀ p, cofactorPools (target s.pc k) t p k → s.mem.canRead p 1 = true
  readStack : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true

variable {l : Layout} {base : BitVec 64} {s : CPU}
namespace Setup
variable (h : Setup l base s)
include h

theorem slot_eq (i : Slot) : slot s i = l.slot i := by
  unfold slot loc
  rw [h.src,h.temp,h.dst]
  rfl

theorem inside (i : Slot) {p : BitVec 64} (hit : (slot s i).Contains p) :
    l.buffer p := by
  rw [h.slot_eq] at hit
  exact h.room.valid.in_buffer i hit

theorem exclusive (p : BitVec 64) (e : (scopeAt s).exclusive p) :
    (stack s).Contains p ∨ l.buffer p := by
  rcases e with stk | ⟨i,_,hit⟩
  · exact .inl stk
  · exact .inr (h.inside i hit)

theorem separated (p : BitVec 64) (e : (scopeAt s).exclusive p) : ¬(scopeAt s).shared p := by
  intro sh
  have out := h.apart p (h.exclusive p e)
  rcases sh with im | lit | arg
  · exact out (.inl im)
  · exact out (.inr lit)
  · rcases e with stk | ⟨i,neq,hit⟩
    · exact h.room.no_buffer stk (h.inside .input arg)
    · rw [h.slot_eq] at hit arg
      exact h.room.valid.cofactor.apart i .input neq p ⟨hit,arg⟩

end Setup

noncomputable def invoke (h : Setup l base s) : Resources base where
  cpu := s
  pc := h.pc
  aligned := h.aligned
  returnAligned := h.returnAligned
  layout := by rw [h.src,h.temp,h.dst]; exact h.room.valid.cofactor
  available := h.room.available
  stackApart := by intro i; rw [h.slot_eq]; exact h.room.clear_slot i
  stackRAM := h.stackRAM
  slotRAM := by intro i; rw [h.slot_eq]; exact h.bufferRAM i
  program := h.program
  baseEven := h.baseEven
  padding := h.padding
  separate := h.separated
  tables := h.tables
  reads := fun i p hit => h.bufferRead p (h.inside i hit)
  pools := h.pools
  readStack := h.readStack
  writes := by
    intro p e
    rcases e with stk | ⟨i,_,hit⟩
    · exact h.stackWrite p stk
    · exact h.bufferWrite p (h.inside i hit)
  canonical := by change Canonical s.mem (s.reg 10); rw [h.src]; exact h.data

#print axioms Setup.slot_eq
#print axioms Setup.inside
#print axioms Setup.exclusive
#print axioms Setup.separated

end Crypto.BlsHashToG2Point.RISCV64.ClearCall

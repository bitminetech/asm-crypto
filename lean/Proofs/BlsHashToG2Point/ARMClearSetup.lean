import Proofs.BlsHashToG2Point.ClearSpace
import Proofs.BlsClearCofactor.ARMResources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.ClearCall

open Crypto.BlsClearCofactor.ARM64
open Crypto.BlsClearCofactor (Slot Buffers locations Site Callee)
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

structure Setup (l : Layout) (base : BitVec 64) (s : Arm64.State) : Prop where
  room : Room l (s.sp) 2912
  src : s.readReg64 .x0 = l.addr .sum
  temp : s.readReg64 .x1 = l.addr .clear
  dst : s.readReg64 .x2 = l.point
  data : Canonical s.mem (l.addr .sum)

  bufferRead : ∀ p, l.buffer p → s.mem.canRead p 1 = true
  bufferWrite : ∀ p, l.buffer p → s.mem.canWrite p 1 = true
  stackWrite : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true
  apart : ∀ p, (stack s).Contains p ∨ l.buffer p →
    ¬ ((∃ i, (imageRegion base i).Contains p) ∨ constants base p)
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  alignedBase : base.toNat % 8 = 0
  alignedReturn : (s.readReg64 .lr).toNat % 4 = 0
  code : ∀ i, (imageAt base i).CodeLoaded s.mem
  codeValid : ∀ i, (imageRegion base i).Valid
  tables : LinkedTables base s.mem
  pools : ∀ p, constants base p → s.mem.canRead p 1 = true
  readStack : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true

variable {l : Layout} {base : BitVec 64} {s : Arm64.State}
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

theorem exclusive (p : BitVec 64) (e : (scopeAt base s).exclusive p) :
    (stack s).Contains p ∨ l.buffer p := by
  rcases e with stk | ⟨i,_,hit⟩
  · exact .inl stk
  · exact .inr (h.inside i hit)

theorem separated (p : BitVec 64) (e : (scopeAt base s).exclusive p) : ¬(scopeAt base s).shared p := by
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
  live := h.live
  aligned := h.aligned
  alignedBase := h.alignedBase
  alignedReturn := h.alignedReturn
  layout := by rw [h.src,h.temp,h.dst]; exact h.room.valid.cofactor
  available := h.room.available
  stackApart := by intro i; rw [h.slot_eq]; exact h.room.clear_slot i
  code := h.code
  codeValid := h.codeValid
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
  canonical := by change Canonical s.mem (s.readReg64 .x0); rw [h.src]; exact h.data

#print axioms Setup.slot_eq
#print axioms Setup.inside
#print axioms Setup.exclusive
#print axioms Setup.separated

end Crypto.BlsHashToG2Point.ARM64.ClearCall

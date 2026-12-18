import Proofs.BlsHashToG2Point.ClearSpace
import Proofs.BlsClearCofactor.X86Resources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.ClearCall

open Crypto.BlsClearCofactor.X86_64
open Crypto.BlsClearCofactor (Slot Buffers locations Site Callee)
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

structure Setup (l : Layout) (base : BitVec 64) (auth : Authority) (s : Cpu) : Prop where
  room : Room l (s.regs.get .rsp) 2744
  src : s.regs.get .rdi = l.addr .sum
  temp : s.regs.get .rsi = l.addr .clear
  dst : s.regs.get .rdx = l.point
  data : Canonical (byteView s.mem) (l.addr .sum)

  bufferRead : ∀ p, l.buffer p → canonical p = true ∧ auth.readable p
  bufferWrite : ∀ p, l.buffer p → canonical p = true ∧ auth.writable p
  stackWrite : ∀ p, (stack s).Contains p → canonical p = true ∧ auth.writable p
  apart : ∀ p, (stack s).Contains p ∨ l.buffer p →
    ¬ ((image base).Contains p ∨ (∃ k t, t.rip = target base k ∧ cofactorStatic (target base k) t p k) ∨ (entryLink s).Contains p)
  pc : s.rip = base
  live : s.ms = none
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  linkValid : (entryLink s).Valid
  returnCanonical : canonical (link s) = true
  targets : ∀ k, canonical (target base k) = true
  links : ∀ n : Site, canonical (atIndex base (n.val+1)) = true
  code : loaded instructions base s
  codeValid : (image base).Valid
  executeCode : ∀ i < byteLength instructions,
    canonical (base+BitVec.ofNat 64 i) = true ∧ auth.executable (base+BitVec.ofNat 64 i)
  tables : ∀ k (t : Cpu), t.rip = target base k →
    (∀ p, cofactorStatic (target base k) t p k → t.mem.read p = s.mem.read p) →
    Tables (target base k) t auth k
  readStack : CanRead (stack s) auth
  readLink : CanRead (entryLink s) auth

variable {l : Layout} {base : BitVec 64} {auth : Authority} {s : Cpu}
namespace Setup
variable (h : Setup l base auth s)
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
  rcases sh with im | lit | link | arg
  · exact out (.inl im)
  · exact out (.inr (.inl lit))
  · exact out (.inr (.inr link))
  · rcases e with stk | ⟨i,neq,hit⟩
    · exact h.room.no_buffer stk (h.inside .input arg)
    · rw [h.slot_eq] at hit arg
      exact h.room.valid.cofactor.apart i .input neq p ⟨hit,arg⟩

end Setup

noncomputable def invoke (h : Setup l base auth s) : Resources base where
  cpu := s
  authority := auth
  pc := h.pc
  live := h.live
  aligned := h.aligned
  layout := by rw [h.src,h.temp,h.dst]; exact h.room.valid.cofactor
  available := h.room.available
  stackApart := by intro i; rw [h.slot_eq]; exact h.room.clear_slot i
  linkValid := h.linkValid
  returnCanonical := h.returnCanonical
  targets := h.targets
  links := h.links
  code := h.code
  codeValid := h.codeValid
  executeCode := h.executeCode
  separate := h.separated
  tables := h.tables
  reads := fun i p hit => h.bufferRead p (h.inside i hit)
  readStack := h.readStack
  readLink := h.readLink
  writes := by
    intro p e
    rcases e with stk | ⟨i,_,hit⟩
    · exact h.stackWrite p stk
    · exact h.bufferWrite p (h.inside i hit)
  canonicalInput := by change Canonical (byteView s.mem) (s.regs.get .rdi); rw [h.src]; exact h.data

#print axioms Setup.slot_eq
#print axioms Setup.inside
#print axioms Setup.exclusive
#print axioms Setup.separated

end Crypto.BlsHashToG2Point.X86_64.ClearCall

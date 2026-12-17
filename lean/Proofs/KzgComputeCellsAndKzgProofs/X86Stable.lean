import Proofs.KzgComputeCellsAndKzgProofs.X86Initial
import Proofs.KzgComputeCellsAndKzgProofs.X86Invocation
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrInverse.X86_64 (framed)

variable {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat}
    {c : Invocation rom profile base s size}

def savesArea (s : Cpu) := regionSlice (localFrame s) 16 48

theorem saves_inside (c : Invocation rom profile base s size) :
    ∀ p, (savesArea s).Contains p → (localFrame s).Contains p :=
  Crypto.HMACSHA256.regionSlice_inside _ _ _ c.local_valid (by change 16 + 48 ≤ 64; decide)

structure Intact (c : Invocation rom profile base s size) (u : Cpu) : Prop where
  shared : ∀ p, (scope rom profile base s size).shared p → u.mem.read p = s.mem.read p
  saved : ∀ p, (savesArea s).Contains p → u.mem.read p = (framed s).mem.read p

def OutputSame (c : Invocation rom profile base s size) (u : Cpu) : Prop :=
  ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).out.Contains p) → u.mem.read p = s.mem.read p

theorem Intact.fixed (h : Intact c u) : SameImage rom profile base s u := by
  intro r listed p hit
  have eq := h.shared p (.inr (.inr ⟨r,listed,hit⟩))
  exact eq

theorem Intact.transport (h : Intact c u)
    (eq : ∀ p, (scope rom profile base s size).protected p → v.mem.read p = u.mem.read p) :
    Intact c v :=
  ⟨fun p h₁ => (eq p (.inl h₁)).trans (h.shared p h₁),
   fun p h₁ => (eq p (.inr (.inl (c.local_inside p (saves_inside c p h₁))))).trans (h.saved p h₁)⟩

theorem OutputSame.transport (h : OutputSame c u)
    (eq : ∀ p, (scope rom profile base s size).protected p → v.mem.read p = u.mem.read p) :
    OutputSame c v := fun p hit => (eq p (.inr (.inr (.inr hit)))).trans (h p hit)

structure Idle (c : Invocation rom profile base s size) (u : Cpu) : Prop extends Intact c u where

theorem Idle.transport (h : Idle c u)
    (eq : ∀ p, (scope rom profile base s size).protected p → v.mem.read p = u.mem.read p) : Idle c v := by
  exact ⟨h.toIntact.transport eq⟩

theorem Idle.enter (h : Idle c u) (fit : required ≤ size)
    (stack : u.regs.get .rsp = localStack s) (link : X86.canonical (u.mem.readSize .q (u.regs.get .rsp)) = true) (live : u.ms = none) :
    AtCall c u :=
  ⟨fit,h.fixed,stack,link,live⟩

#print axioms Idle.enter

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

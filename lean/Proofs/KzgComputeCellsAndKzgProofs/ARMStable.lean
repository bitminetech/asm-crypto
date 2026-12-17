import Proofs.KzgComputeCellsAndKzgProofs.ARMInitial
import Proofs.KzgComputeCells.ARMReadable
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
open Crypto.Kzg.ComputeCells.ARM64 (Readable)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}

def savesArea (s : State) := localFrame s

theorem saves_inside (c : Invocation rom base s size) :
    ∀ p, (savesArea s).Contains p → (localFrame s).Contains p :=
  fun _ h => h

structure Intact (c : Invocation rom base s size) (u : State) : Prop where
  shared : ∀ p, (scope rom base s size).shared p → u.mem.cells p = s.mem.cells p
  saved : ∀ p, (savesArea s).Contains p → u.mem.cells p = (frameMem s 96).cells p

def OutputSame (c : Invocation rom base s size) (u : State) : Prop :=
  ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).out.Contains p) → u.mem.cells p = s.mem.cells p

theorem Intact.fixed (h : Intact c u) : SameImage rom base s u := by
  intro r listed p hit
  have eq := h.shared p (.inr (.inr ⟨r,listed,hit⟩))
  exact ⟨eq, by simp only [Arm64.Memory.perm, eq]⟩

theorem Intact.transport (h : Intact c u)
    (eq : ∀ p, (scope rom base s size).protected p → v.mem.cells p = u.mem.cells p) :
    Intact c v :=
  ⟨fun p h₁ => (eq p (.inl h₁)).trans (h.shared p h₁),
   fun p h₁ => (eq p (.inr (.inl (c.local_inside p (saves_inside c p h₁))))).trans (h.saved p h₁)⟩

theorem OutputSame.transport (h : OutputSame c u)
    (eq : ∀ p, (scope rom base s size).protected p → v.mem.cells p = u.mem.cells p) :
    OutputSame c v := fun p hit => (eq p (.inr (.inr (.inr hit)))).trans (h p hit)

structure Idle (c : Invocation rom base s size) (u : State) : Prop extends Intact c u where
  read : ∀ p, (scope rom base s size).protected p → u.mem.canRead p 1 = true
  write : ∀ p, (scope rom base s size).exclusive p → u.mem.canWrite p 1 = true

theorem Idle.transport (h : Idle c u)
    (eq : ∀ p, (scope rom base s size).protected p → v.mem.cells p = u.mem.cells p) : Idle c v := by
  refine ⟨h.toIntact.transport eq,fun p hit => Readable.same (eq p hit) (h.read p hit),?_⟩
  intro p hit
  simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,eq p (.inr hit)]
    using h.write p hit

theorem Idle.enter (h : Idle c u) (fit : required ≤ size)
    (stack : u.sp = localStack s) (link : (u.readReg64 .lr).toNat % 4 = 0) (live : u.status = .Running) :
    AtCall c u :=
  ⟨fit,h.fixed,stack,link,live,h.read,h.write⟩

#print axioms Idle.enter

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

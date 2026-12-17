import Proofs.KzgComputeCellsAndKzgProofs.X86Edges
import Proofs.KzgComputeCellsAndKzgProofs.X86Outside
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

open X86
open Crypto.Kzg.FrPow.X86_64 (abiPlatform same_cell_of_read)
open Crypto.X86_64 (byteView read64_write64 byteView_read64 MemoryEffect)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (KeepsBorrowed)

variable {profile : Profile} {base : Val} {s u v out : Cpu} {size tick : Nat}
    {c : Invocation rom profile base s size}

structure Preserved (c : Invocation rom profile base s size) (u v : Cpu) : Prop where
  scratch : ∀ p, (buffers s size).scratch.Contains p → v.mem.read p = u.mem.read p
  output : ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).out.Contains p) → v.mem.read p = u.mem.read p

theorem Preserved.same (q : Preserved c u v) (h : OutputSame c u) : OutputSame c v :=
  fun p hit => (q.output p hit).trans (h p hit)

theorem Preserved.trans (q : Preserved c u v) (r : Preserved c v out) : Preserved c u out :=
  ⟨fun p hit => (r.scratch p hit).trans (q.scratch p hit),
   fun p hit => (r.output p hit).trans (q.output p hit)⟩

theorem Preserved.of_cells (c : Invocation rom profile base s size)
    (eq : ∀ p, (scope rom profile base s size).protected p → v.mem.read p = u.mem.read p) : Preserved c u v :=
  ⟨fun p hit => eq p (.inr (.inr (.inl hit))),fun p hit => eq p (.inr (.inr (.inr hit)))⟩

structure Anchor (s u : Cpu) : Prop where
  platform : abiPlatform u = abiPlatform s

theorem Anchor.after (h : Anchor s u) (r : Resume s u v) : Resume s s v :=
  ⟨r.stack,r.live,r.platform.trans h.platform⟩

def childLink (s : Cpu) := regionSlice (localFrame s) 0 8

theorem child_link_base (s : Cpu) : (childLink s).base = localStack s := by
  simp [childLink,localFrame,localStack,regionSlice,stackRegion]

theorem Idle.through (h : Idle c u)
    (cells : KeepsBorrowed (scope rom profile base s size) v.mem.read out.mem.read)
    (value : Val) (mem : v.mem = u.mem.writeSize .q (localStack s) value) :
    Idle c out ∧ Preserved c u out ∧ out.mem.readSize .q (localStack s) = value := by
  rw [mem] at cells
  have valid : (childLink s).Valid := regionSlice_valid _ _ _ c.local_valid (by change 0 + 8 ≤ 64;decide)
  have inside (p : Val) (hit : (childLink s).Contains p) : (frame s).Contains p :=
    c.local_inside p (regionSlice_inside _ _ _ c.local_valid (by change 0 + 8 ≤ 64; decide) _ hit)
  have same (p : Val) (held : (scope rom profile base s size).protected p) (off : ¬(childLink s).Contains p) :
      out.mem.read p = u.mem.read p := by
    apply (cells p held).trans
    apply (MemoryEffect.write .q (localStack s) value).frame
    rintro ⟨j,hj,rfl⟩
    apply off
    rw [← child_link_base]
    exact caller_region_contains_offset _ valid _ hj
  refine ⟨⟨⟨?_,?_⟩⟩,⟨?_,?_⟩,?_⟩
  · exact fun p hit => (same p (.inl hit)
      (fun l => c.mapping.apart p hit (.inl (inside p l)))).trans (h.shared p hit)
  · exact fun p hit => (same p (.inr (.inl (c.local_inside p (saves_inside c p hit))))
      (fun l => regionSlices_disjoint (localFrame s) 0 8 16 48 c.local_valid (by decide)
        (by change 16 + 48 ≤ 64;decide) p ⟨l,hit⟩)).trans (h.saved p hit)
  · exact fun p hit => same p (.inr (.inr (.inl hit)))
      (fun l => c.mapping.stackStorage p ⟨inside p l,hit⟩)
  · exact fun p hit => same p (.inr (.inr (.inr hit)))
      (fun l => hit.elim (fun a => c.mapping.stackOutput p ⟨inside p l,a⟩) (fun a => c.mapping.stackProof p ⟨inside p l,a⟩))
  · refine Eq.trans ?_ (read64_write64 u.mem (localStack s) value)
    rw [byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply same_cell_of_read
    apply cells
    apply Or.inr
    apply Or.inl
    apply inside
    rw [← child_link_base]
    exact caller_region_contains_offset _ valid _ j.isLt

end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

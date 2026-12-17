import Proofs.KzgComputeCellsAndKzgProofs.ARMEdges
import Proofs.KzgComputeCellsAndKzgProofs.ARMOutside
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v out : State} {size tick : Nat}
    {c : Invocation rom base s size}

structure Preserved (c : Invocation rom base s size) (u v : State) : Prop where
  scratch : ∀ p, (buffers s size).scratch.Contains p → v.mem.cells p = u.mem.cells p
  output : ∀ p, ((buffers s size).output.Contains p ∨ (buffers s size).out.Contains p) → v.mem.cells p = u.mem.cells p

theorem Preserved.same (q : Preserved c u v) (h : OutputSame c u) : OutputSame c v :=
  fun p hit => (q.output p hit).trans (h p hit)

theorem Preserved.trans (q : Preserved c u v) (r : Preserved c v out) : Preserved c u out :=
  ⟨fun p hit => (r.scratch p hit).trans (q.scratch p hit),
   fun p hit => (r.output p hit).trans (q.output p hit)⟩

theorem Preserved.of_cells (c : Invocation rom base s size)
    (eq : ∀ p, (scope rom base s size).protected p → v.mem.cells p = u.mem.cells p) : Preserved c u v :=
  ⟨fun p hit => eq p (.inr (.inr (.inl hit))),fun p hit => eq p (.inr (.inr (.inr hit)))⟩

structure Anchor (s u : State) : Prop where
  thread : u.tpidrEl0 = s.tpidrEl0
  vectors : u.vregs = s.vregs
  fpsr : u.fpsr = s.fpsr
  x18 : u.readReg64 .x18 = s.readReg64 .x18

theorem Anchor.after (h : Anchor s u) (r : Resume s u v) : Resume s s v :=
  ⟨r.stack,r.live,r.thread.trans h.thread,r.vectors.trans h.vectors,r.fpsr.trans h.fpsr,r.x18.trans h.x18⟩

theorem Anchor.projected (h : Anchor s v) (proj : CPUProjection v = CPUProjection out) : Anchor s out :=
  ⟨(congrArg Arm64.State.tpidrEl0 proj).symm.trans h.thread,
   (congrArg Arm64.State.vregs proj).symm.trans h.vectors,(congrArg Arm64.State.fpsr proj).symm.trans h.fpsr,
   ((project proj).2.2.2 _).trans h.x18⟩

theorem Invocation.aligned (c : Invocation rom base s size) (off : Nat) (ok : off % 4 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  have m := c.image.align
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

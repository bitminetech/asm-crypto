import Proofs.KzgComputeCellsAndKzgProofs.RISCVEdges
import Proofs.KzgComputeCellsAndKzgProofs.RISCVOutside
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

variable {base : Addr} {s u v out : CPU} {size tick : Nat}
    {c : Invocation rom base s size}

structure Preserved (c : Invocation rom base s size) (u v : CPU) : Prop where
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

structure Anchor (s u : CPU) : Prop where
  gp : u.reg 3#5 = s.reg 3#5
  tp : u.reg 4#5 = s.reg 4#5

theorem Anchor.after (h : Anchor s u) (r : Resume s u v) : Resume s s v :=
  ⟨r.stack,r.gp.trans h.gp,r.tp.trans h.tp⟩

theorem Invocation.aligned (c : Invocation rom base s size) (off : Nat) (ok : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have m := c.image.align
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

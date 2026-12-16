import Proofs.KzgComputeCells.RISCVMap
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {base : Addr} {s u : CPU} {n : Nat}

def localStack (s : CPU) := s.reg 2#5 - 112#64
def localFrame (s : CPU) := stackRegion (s.reg 2#5) 112

structure Parent (s : CPU) (n : Nat) : Prop where
  enough : 736 ≤ (s.reg 2#5).toNat
  ready : (buffers s n).Ready

theorem Parent.local_inside (h : Parent s n) :
    ∀ p, (localFrame s).Contains p → (frame s).Contains p := by
  have q := stack_child (used := 0) (depth := 112) h.enough (by decide)
  simpa [localFrame,frame] using q

structure ParseArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = parseBase base
  stack : u.reg 2#5 = localStack s
  input : u.reg 10#5 = (buffers s n).input.base
  count : u.reg 11#5 = countAddress base
  poly : u.reg 12#5 = (buffers s n).poly.base

namespace ParseArgs
variable (args : ParseArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.Kzg.BlobToPoly.RISCV64.stackArea u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 336).Contains p → _
  rw [args.stack]
  exact stack_child (used := 112) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.Kzg.BlobToPoly.RISCV64.stackArea u).Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 336).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 112) h.enough (by decide)

theorem input_area : Crypto.Kzg.BlobToPoly.RISCV64.inputArea u 4096 = (buffers s n).input := by
  unfold Crypto.Kzg.BlobToPoly.RISCV64.inputArea
  rw [args.input]
  all_goals rfl

theorem count_area : Crypto.Kzg.BlobToPoly.RISCV64.countArea u = countArea base := by
  unfold Crypto.Kzg.BlobToPoly.RISCV64.countArea
  rw [args.count]
  all_goals rfl

theorem output_area : Crypto.Kzg.BlobToPoly.RISCV64.outputArea u 4096 = (buffers s n).poly := by
  unfold Crypto.Kzg.BlobToPoly.RISCV64.outputArea
  rw [args.poly]
  all_goals rfl

theorem delegate (h : Parent s n) :
    Delegated (scope base s n) (Crypto.Kzg.BlobToPoly.RISCV64.scope (parseBase base) u 4096) := by
  constructor
  · intro p shared
    rcases shared with ⟨i,code⟩ | pool | radix | input | count
    · exact .inl (.inr ⟨Crypto.Kzg.BlobToPoly.RISCV64.imageArea (parseBase base) i,(.inr (.inr (.inl ⟨i,rfl⟩))),code⟩)
    · exact .inl (.inr ⟨Crypto.Kzg.BlobToPoly.RISCV64.poolArea (parseBase base),(.inr (.inr (.inr (.inl rfl)))),pool⟩)
    · exact .inl (.inr ⟨Crypto.Kzg.BlobToPoly.RISCV64.radixArea (parseBase base),(.inr (.inr (.inr (.inr (.inl rfl))))),radix⟩)
    · exact .inl (.inl (args.input_area ▸ input : (buffers s n).input.Contains p))
    · rw [args.count_area] at count
      exact .inl (.inr ⟨countArea base,(.inr (.inl rfl)),count⟩)
  · intro p owned
    rcases owned with st | poly
    · exact .inl (args.inside h p st)
    · rw [args.output_area] at poly
      exact .inr (.inl (h.ready.poly_inside p poly))

end ParseArgs

structure CoeffArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = coeffBase base
  stack : u.reg 2#5 = localStack s
  poly : u.reg 10#5 = (buffers s n).poly.base
  inverseRoots : u.reg 11#5 = (buffers s n).inverseRoots.base

namespace CoeffArgs
variable (args : CoeffArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.Kzg.EvalToCoeff.RISCV64.frame u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 592).Contains p → _
  rw [args.stack]
  exact stack_child (used := 112) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.Kzg.EvalToCoeff.RISCV64.frame u).Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 592).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 112) h.enough (by decide)

theorem poly_area : Crypto.Kzg.EvalToCoeff.RISCV64.poly u = (buffers s n).poly := by
  unfold Crypto.Kzg.EvalToCoeff.RISCV64.poly
  rw [args.poly]
  all_goals rfl

theorem table_area : Crypto.Kzg.EvalToCoeff.RISCV64.table u = (buffers s n).inverseRoots := by
  unfold Crypto.Kzg.EvalToCoeff.RISCV64.table
  rw [args.inverseRoots]
  all_goals rfl

theorem classify (p : Address) (hit : Crypto.Kzg.EvalToCoeff.RISCV64.fixedRegion (coeffBase base) u p) :
    (∃ r, Fixed base s r ∧ r.Contains p) := by
  rcases hit with code | rev | ⟨i,root⟩ | ⟨r,listed,mem⟩
  · exact ⟨Crypto.Kzg.EvalToCoeff.RISCV64.codeRegion (coeffBase base), (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), code⟩
  · exact ⟨Crypto.Kzg.EvalToCoeff.RISCV64.reversalRegion (coeffBase base), (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))), rev⟩
  · exact ⟨Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (Crypto.Kzg.EvalToCoeff.RISCV64.rootsBase (coeffBase base)) i, (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,rfl⟩)))))))), root⟩
  · rw [coeff_fixed base s u] at listed
    exact ⟨r,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl listed))))))))),mem⟩

theorem delegate (h : Parent s n) :
    Delegated (scope base s n) (Crypto.Kzg.EvalToCoeff.RISCV64.scope (coeffBase base) u) := by
  constructor
  · intro p shared
    exact .inl (.inr (args.classify p shared))
  · intro p owned
    rcases owned with st | table | poly
    · exact .inl (args.inside h p st)
    · rw [args.table_area] at table
      exact .inr (.inl (h.ready.inverseRoots_inside p table))
    · rw [args.poly_area] at poly
      exact .inr (.inl (h.ready.poly_inside p poly))

end CoeffArgs

structure ExtendArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = extendBase base
  stack : u.reg 2#5 = localStack s
  poly : u.reg 10#5 = (buffers s n).poly.base
  values : u.reg 11#5 = (buffers s n).values.base
  forwardRoots : u.reg 12#5 = (buffers s n).forwardRoots.base
  output : u.reg 13#5 = (buffers s n).output.base

namespace ExtendArgs
variable (args : ExtendArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.Kzg.ExtendedCells.RISCV64.frame u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 592).Contains p → _
  rw [args.stack]
  exact stack_child (used := 112) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.Kzg.ExtendedCells.RISCV64.frame u).Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 592).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 112) h.enough (by decide)

theorem coeff_area : Crypto.Kzg.ExtendedCells.RISCV64.coeff u = (buffers s n).poly := by
  unfold Crypto.Kzg.ExtendedCells.RISCV64.coeff
  rw [args.poly]
  all_goals rfl

theorem poly_area : Crypto.Kzg.ExtendedCells.RISCV64.poly u = (buffers s n).values := by
  unfold Crypto.Kzg.ExtendedCells.RISCV64.poly
  rw [args.values]
  all_goals rfl

theorem table_area : Crypto.Kzg.ExtendedCells.RISCV64.table u = (buffers s n).forwardRoots := by
  unfold Crypto.Kzg.ExtendedCells.RISCV64.table
  rw [args.forwardRoots]
  all_goals rfl

theorem output_area : Crypto.Kzg.ExtendedCells.RISCV64.output u = (buffers s n).output := by
  unfold Crypto.Kzg.ExtendedCells.RISCV64.output
  rw [args.output]
  all_goals rfl

theorem classify (p : Address) (hit : Crypto.Kzg.ExtendedCells.RISCV64.fixedRegion (extendBase base) u p) :
    (∃ r, Fixed base s r ∧ r.Contains p) ∨ (Crypto.Kzg.ExtendedCells.RISCV64.coeff u).Contains p := by
  rcases hit with code | rev | ⟨i,root⟩ | ⟨r,listed,mem⟩
  · exact .inl ⟨Crypto.Kzg.ExtendedCells.RISCV64.codeRegion (extendBase base), (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))), code⟩
  · exact .inl ⟨Crypto.Kzg.ExtendedCells.RISCV64.reversalRegion (extendBase base), (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))), rev⟩
  · exact .inl ⟨Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (Crypto.Kzg.ExtendedCells.RISCV64.rootsBase (extendBase base)) i, (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,rfl⟩)))))))))))), root⟩
  · rw [extend_fixed base s u] at listed
    rcases List.mem_append.mp listed with good | last
    · exact .inl ⟨r,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr good)))))))))))),mem⟩
    · rw [List.mem_singleton.mp last] at mem
      exact .inr mem

theorem delegate (h : Parent s n) :
    Delegated (scope base s n) (Crypto.Kzg.ExtendedCells.RISCV64.scope (extendBase base) u) := by
  constructor
  · intro p shared
    rcases args.classify p shared with yes | coeff
    · exact .inl (.inr yes)
    · rw [args.coeff_area] at coeff
      exact .inr (.inr (.inl (h.ready.poly_inside p coeff)))
  · intro p owned
    rcases owned with st | table | poly | out
    · exact .inl (args.inside h p st)
    · rw [args.table_area] at table
      exact .inr (.inl (h.ready.forwardRoots_inside p table))
    · rw [args.poly_area] at poly
      exact .inr (.inl (h.ready.values_inside p poly))
    · rw [args.output_area] at out
      exact .inr (.inr out)

end ExtendArgs

end Crypto.Kzg.ComputeCells.RISCV64

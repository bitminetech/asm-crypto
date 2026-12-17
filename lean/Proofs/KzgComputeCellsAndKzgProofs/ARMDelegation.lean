import Proofs.KzgComputeCellsAndKzgProofs.ARMMap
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

variable {base : Word} {s u : State} {n : Nat}

def localStack (s : State) := s.sp - 96#64
def localFrame (s : State) := stackRegion (s.sp) 96

structure Parent (s : State) (n : Nat) : Prop where
  enough : 2560 ≤ (s.sp).toNat
  ready : (buffers s n).Ready

theorem Parent.local_inside (h : Parent s n) :
    ∀ p, (localFrame s).Contains p → (frame s).Contains p := by
  have q := stack_child (used := 0) (depth := 96) h.enough (by decide)
  simpa [localFrame,frame] using q

structure ParseArgs (base : Word) (s u : State) (n : Nat) : Prop where
  pc : u.pc = parseBase base
  stack : u.sp = localStack s
  input : u.readReg64 .x0 = (buffers s n).input.base
  count : u.readReg64 .x1 = countAddress base
  poly : u.readReg64 .x2 = (buffers s n).poly.base

namespace ParseArgs
variable (args : ParseArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.Kzg.BlobToPoly.ARM64.frameArea u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.sp) 224).Contains p → _
  rw [args.stack]
  exact stack_child (used := 96) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.Kzg.BlobToPoly.ARM64.frameArea u).Disjoint (localFrame s) := by
  change (stackRegion (u.sp) 224).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 96) h.enough (by decide)

theorem input_area : Crypto.Kzg.BlobToPoly.ARM64.inputArea u 4096 = (buffers s n).input := by
  unfold Crypto.Kzg.BlobToPoly.ARM64.inputArea
  rw [args.input]
  all_goals rfl

theorem count_area : Crypto.Kzg.BlobToPoly.ARM64.countArea u = countArea base := by
  unfold Crypto.Kzg.BlobToPoly.ARM64.countArea
  rw [args.count]
  all_goals rfl

theorem output_area : Crypto.Kzg.BlobToPoly.ARM64.outputArea u 4096 = (buffers s n).poly := by
  unfold Crypto.Kzg.BlobToPoly.ARM64.outputArea
  rw [args.poly]
  all_goals rfl

theorem classify (r : Region) (hit : r ∈ Crypto.Kzg.BlobToPoly.ARM64.fixedRegions (parseBase base) u) :
    Fixed rom base s r := by
  rw [parse_fixed base s u args.count] at hit
  exact (.inr (.inl hit))

theorem delegate (h : Parent s n) :
    Delegated (scope rom base s n) (Crypto.Kzg.BlobToPoly.ARM64.scope (parseBase base) u 4096) := by
  constructor
  · intro p shared
    rcases shared with input | shared
    · rw [args.input_area] at input
      exact .inl (.inl input)
    obtain ⟨r,listed,mem⟩ := shared
    rcases args.classify (rom := rom) r listed with yes
    · exact .inl (.inr (.inr ⟨r,yes,mem⟩))
  · intro p owned
    rcases owned with st | poly
    · exact .inl (args.inside h p st)
    · rw [args.output_area] at poly
      exact .inr (.inl (h.ready.poly_inside p poly))

end ParseArgs

structure CoeffArgs (base : Word) (s u : State) (n : Nat) : Prop where
  pc : u.pc = coeffBase base
  stack : u.sp = localStack s
  poly : u.readReg64 .x0 = (buffers s n).poly.base
  inverseRoots : u.readReg64 .x1 = (buffers s n).inverseRoots.base

namespace CoeffArgs
variable (args : CoeffArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.Kzg.EvalToCoeff.ARM64.frame u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.sp) 464).Contains p → _
  rw [args.stack]
  exact stack_child (used := 96) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.Kzg.EvalToCoeff.ARM64.frame u).Disjoint (localFrame s) := by
  change (stackRegion (u.sp) 464).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 96) h.enough (by decide)

theorem poly_area : Crypto.Kzg.EvalToCoeff.ARM64.poly u = (buffers s n).poly := by
  unfold Crypto.Kzg.EvalToCoeff.ARM64.poly
  rw [args.poly]
  all_goals rfl

theorem table_area : Crypto.Kzg.EvalToCoeff.ARM64.table u = (buffers s n).inverseRoots := by
  unfold Crypto.Kzg.EvalToCoeff.ARM64.table
  rw [args.inverseRoots]
  all_goals rfl

theorem classify (r : Region) (hit : r ∈ Crypto.Kzg.EvalToCoeff.ARM64.fixedRegions (coeffBase base) u) :
    Fixed rom base s r := by
  rw [coeff_fixed base s u args.pc] at hit
  exact (.inr (.inr (.inl hit)))

theorem delegate (h : Parent s n) :
    Delegated (scope rom base s n) (Crypto.Kzg.EvalToCoeff.ARM64.scope (coeffBase base) u) := by
  constructor
  · intro p shared
    obtain ⟨r,listed,mem⟩ := shared
    exact .inl (.inr (.inr ⟨r,args.classify (rom := rom) r listed,mem⟩))
  · intro p owned
    rcases owned with st | table | poly
    · exact .inl (args.inside h p st)
    · rw [args.table_area] at table
      exact .inr (.inl (h.ready.inverseRoots_inside p table))
    · rw [args.poly_area] at poly
      exact .inr (.inl (h.ready.poly_inside p poly))

end CoeffArgs


end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

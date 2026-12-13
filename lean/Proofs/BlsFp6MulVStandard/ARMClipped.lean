import Proofs.BlsFp6MulVStandard.ARMPath
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFp6MulVStandard.ARM64

open Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Mul.ARM64
  (view view_mem view_scoped code_view restrict_byte_read restrict_byte_write readFp6_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read restricted_write restricted_read64)

def wrapperRegion (s : Arm64.State) : Region := ⟨s.pc, 252⟩
def fp2Region (s : Arm64.State) := Crypto.BlsFp2MulNrStandard.ARM64.wrapperRegion (fp2Base s)
def scalarRegion (s : Arm64.State) (hi : Bool) := Crypto.BlsFp2MulNrStandard.ARM64.scalarRegion (fp2Base s) hi

def scope (s : Arm64.State) : BorrowScope where
  shared q := (wrapperRegion s).Contains q ∨ (fp2Region s).Contains q ∨
    (∃ hi, (scalarRegion s hi).Contains q) ∨ (∃ hi, (pool s hi).Contains q) ∨
    (fullRegion (input s)).Contains q
  exclusive q := (stack s).Contains q ∨ (fullRegion (output s)).Contains q

structure Call (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  inv : Invocation cpu
  loaded : (wrapper base).CodeLoaded cpu.mem
  codeExtent : (wrapperRegion cpu).Valid
  stackCode : (stack cpu).Disjoint (wrapperRegion cpu)
  outCode : (fullRegion (output cpu)).Disjoint (wrapperRegion cpu)
  outFp2 : (fullRegion (output cpu)).Disjoint (fp2Region cpu)
  outScalar : ∀ hi, (fullRegion (output cpu)).Disjoint (scalarRegion cpu hi)
  outPool : ∀ hi, (fullRegion (output cpu)).Disjoint (pool cpu hi)
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0

private theorem inWindow (r : Region) (valid : r.Valid) (off : Nat) (fit : off + 8 ≤ r.bytes) :
    ∀ i < 8, r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by omega)

private theorem readView {sc : BorrowScope} {m : Arm64.Memory} {r : Region}
    (valid : r.Valid) (owned : ∀ q, r.Contains q → sc.protected q) (grant : Readable m r) :
    Readable (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m) r := by
  intro off fit
  exact (restricted_read (fun i hi => owned _ (inWindow r valid off fit i hi))).trans (grant off fit)

private theorem writeView {sc : BorrowScope} {m : Arm64.Memory} {r : Region}
    (valid : r.Valid) (owned : ∀ q, r.Contains q → sc.exclusive q) (grant : Writable m r) :
    Writable (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m) r := by
  intro off fit
  exact (restricted_write (fun i hi => owned _ (inWindow r valid off fit i hi))).trans (grant off fit)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem clippedBoundary (s : Arm64.State) (b : Boundary s) : Boundary (view (scope s) s) :=
  { b with
    readStack := readView b.stackValid (fun _ h => .inr (.inl h)) b.readStack
    writeStack := writeView b.stackValid (fun _ h => .inl h) b.writeStack
    readInput := readView b.inputValid (fun _ h => .inl (.inr (.inr (.inr (.inr h))))) b.readInput
    writeOutput := writeView b.outputValid (fun _ h => .inr h) b.writeOutput
    poolWords := fun hi => by simpa only [view_mem, readWords, restricted_read64] using b.poolWords hi
    canonical := by simpa only [view_mem, readFp6_view] using b.canonical }

private def clippedInvocation (s : Arm64.State) (a : Invocation s) : Invocation (view (scope s) s) :=
  { a with
    boundary := clippedBoundary s a.boundary
    childLoaded := code_view a.childLoaded (fun i hi =>
      .inl (.inr (.inl (caller_region_contains_offset _ a.childExtent i hi))))
    scalarLoaded := fun hi => by
      cases hi
      · exact code_view (a.scalarLoaded false) (fun i small =>
          .inl (.inr (.inr (.inl ⟨false, caller_region_contains_offset _ (a.scalarExtent false) i small⟩))))
      · exact code_view (a.scalarLoaded true) (fun i small =>
          .inl (.inr (.inr (.inl ⟨true, caller_region_contains_offset _ (a.scalarExtent true) i small⟩))))
    readInput := fun q h => restrict_byte_read (.inl (.inr (.inr (.inr (.inr h))))) (a.readInput q h)
    readPool := fun hi q h => restrict_byte_read (.inl (.inr (.inr (.inr (.inl ⟨hi, h⟩))))) (a.readPool hi q h)
    readFrame := fun q h => restrict_byte_read (.inr (.inl h)) (a.readFrame q h)
    writeFrame := fun q h => restrict_byte_write (.inl h) (a.writeFrame q h) }

noncomputable def clipped {base : Word} (c : Call base) : Call base :=
  { c with
    cpu := view (scope c.cpu) c.cpu
    inv := clippedInvocation c.cpu c.inv
    loaded := code_view c.loaded (fun i small => by
      have addr : (wrapper base).base + BitVec.ofNat 64 i =
          (wrapperRegion c.cpu).base + BitVec.ofNat 64 i :=
        congrArg (· + BitVec.ofNat 64 i) c.pc.symm
      rw [addr]
      exact .inl (.inl (caller_region_contains_offset _ c.codeExtent i small))) }

end Crypto.BlsFp6MulVStandard.ARM64

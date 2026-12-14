import Proofs.BlsFp2Sqrt.RISCVInvocation
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsFp6Mul.RISCV64
  (view view_mem restrictMem restricted_read8 restricted_read64 restricted_scope
    restricted_read restricted_write restricted_exec)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

private theorem clip_read {borrow : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : borrow.protected p) (allow : m.canRead p 1 = true) :
    (restrictMem borrow m).canRead p 1 = true := by
  refine (restricted_read (n := 1) ?_).trans allow
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using inside

private theorem clip_write {borrow : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : borrow.exclusive p) (allow : m.canWrite p 1 = true) :
    (restrictMem borrow m).canWrite p 1 = true := by
  refine (restricted_write (n := 1) ?_).trans allow
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using inside

theorem readLimbs_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  simp only [view_mem, readLimbs, restricted_read64]

theorem resources_code_held {base : Addr} (c : Resources base) (i : Image) (j : Nat)
    (fits : j < byteLength (codeBytes i) + 2) :
    (scope base c.cpu).protected (codeBase base i + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i, caller_region_contains_offset (codeArea base i) (c.placed i).window.noWrap j fits⟩)

theorem view_input (sc : BorrowScope) (s : CPU) :
    inputValue (view sc s) = inputValue s := by
  change BlsFp2Add.Element.mk (readLimbs (view sc s).mem (inputArea s).base).bytes
    (readLimbs (view sc s).mem ((inputArea s).base + 48#64)).bytes = _
  rw [readLimbs_view, readLimbs_view]; rfl

noncomputable def clipped {base : Addr} (c : Resources base) : Invocation base :=
  { c with
    cpu := view (scope base c.cpu) c.cpu
    encoded := fun i j h => by
      change UInt8.ofBitVec ((view (scope base c.cpu) c.cpu).mem.read8
        (codeBase base i + BitVec.ofNat 64 j)) = _
      simpa only [view_mem, restricted_read8] using c.encoded i j h
    placed := fun i =>
      ⟨(c.placed i).window,
        (restricted_exec (resources_code_held c i)).trans (c.placed i).executable,
        (c.placed i).packed⟩
    readInput := fun p h => clip_read (.inl (.inr (.inr ⟨h, fun w => c.outputInput p ⟨w, h⟩⟩))) (c.readInput p h)
    writeOutput := fun ok p h => clip_write (.inr h)
      (c.writeOutput (by simpa only [accepted, view_input] using ok) p h)
    readStack := fun p h => clip_read (.inr (.inl h)) (c.readStack p h)
    writeStack := fun p h => clip_write (.inl h) (c.writeStack p h)
    readConstants := fun p h => clip_read (.inl (.inr (.inl h))) (c.readConstants p h)
    exponentValue := by simpa only [readLimbs_view] using c.exponentValue
    halfValue := by simpa only [readLimbs_view] using c.halfValue
    inversePower := by simpa only [readLimbs_view] using c.inversePower
    oneValue := by simpa only [readLimbs_view] using c.oneValue
    directModulus := by simpa only [readLimbs_view] using c.directModulus
    modulusValue := by simpa only [readLimbs_view] using c.modulusValue
    inverseValue := by simpa only [view_mem, restricted_read64] using c.inverseValue
    canonicalInput := by
      change (readLimbs (view (scope base c.cpu) c.cpu).mem (inputArea c.cpu).base).value < _ ∧
        (readLimbs (view (scope base c.cpu) c.cpu).mem ((inputArea c.cpu).base + 48#64)).value < _
      simpa only [readLimbs_view] using c.canonicalInput
    permissions := restricted_scope _ _ }

end Crypto.BlsFp2Sqrt.RISCV64

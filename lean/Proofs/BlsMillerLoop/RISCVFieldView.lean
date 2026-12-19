import Proofs.BlsMillerLoop.RISCVFieldReady
import Proofs.BlsMillerLoop.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_read restricted_write
  restricted_read8 restricted_exec restore_replay)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {b : Buffers} {k : Stack} {s t start : CPU} {m : Arm64.Memory} {outer sc : BorrowScope}
  {es : Trace} {p : Word}

theorem view_read (h : s.mem.canRead p 1 = true) (held : sc.protected p) :
    (view sc s).mem.canRead p 1 = true := by
  rw [view_mem,restricted_read]
  · exact h
  intro i hi
  have : i = 0 := by omega
  subst i
  simpa using held

theorem view_write (h : s.mem.canWrite p 1 = true) (held : sc.exclusive p) :
    (view sc s).mem.canWrite p 1 = true := by
  rw [view_mem,restricted_write]
  · exact h
  intro i hi
  have : i = 0 := by omega
  subst i
  simpa using held


open Crypto.BlsFp12Square.RISCV64 (fetchImage fetchSuffix)

def SquareSuffix (s : CPU) (m : Arm64.Memory) : Prop :=
  ∀ rotate j, (fits : j < (fetchSuffix rotate).size) →
    m.read8 ((fetchImage rotate).address s + BitVec.ofNat 64 (byteLength (fetchImage rotate).bytes + j)) =
      (fetchSuffix rotate)[j].toBitVec

theorem SquareTable.suffix (t : SquareTable b k s m) (same : Preserves b k m s.mem)
    (bytes : SquareSuffix s m) : SquareSuffix s s.mem := by
  intro rotate j fit
  have size : (fetchSuffix rotate).size = 2 := by cases rotate <;> rfl
  have valid := (t.code (fetchImage rotate)).valid
  have h := (t.code (fetchImage rotate)).stable same _
    (caller_region_contains_offset _ valid (byteLength (fetchImage rotate).bytes + j)
      (by change _ < byteLength (fetchImage rotate).bytes + 2;omega))
  exact (Crypto.ARM64.Imported.read8_of_cell _ h).trans (bytes rotate j fit)

noncomputable def squareView (s : CPU) := view (BlsFp12Square.RISCV64.scope s) s

theorem SquareTable.mapping (t : SquareTable b k s m) (pc : s.pc = squareBase start.pc)
    (mapped : Mapped start s) (place : Placement start outer) (suffix : SquareSuffix s s.mem) :
    BlsFp12Square.RISCV64.Mapped s (squareView s) ∧
    ∀ i : BlsFp12Square.RISCV64.Image, ChunkCodePlacement i.bytes (i.address s) (squareView s).mem := by
  have exec (i : BlsFp12Square.RISCV64.Image) :
      (squareView s).mem.canExec (i.address s) (byteLength i.bytes + 2) = true := by
    rw [squareView,view_mem,restricted_exec]
    · rw [square_address pc];exact mapped.exec (.square i)
    intro j hj
    exact .inl (.inl ⟨i,caller_region_contains_offset _ (t.code i).valid _ hj⟩)
  refine ⟨⟨?_,exec,?_ ,?_⟩,?_⟩
  · intro i j hj
    change UInt8.ofBitVec ((squareView s).mem.read8 (i.address s + BitVec.ofNat 64 j)) = _
    rw [squareView,view_mem,restricted_read8,square_address pc]
    exact mapped.image (.square i) j hj
  · intro i
    rw [square_address pc]
    exact mapped.even (.square i)
  · intro rotate j fit
    rw [squareView,view_mem,restricted_read8]
    exact suffix rotate j fit
  · intro i
    exact ⟨by rw [square_address pc];exact place.code (.square i),exec i,
      (child_verified (.square i) (by intro bad;cases bad)).packed⟩

theorem restore_square {base : Word} {c : BlsFp12Square.RISCV64.Invocation base}
    (path : BlsFp12Square.RISCV64.Native c s es t) (actual : CPU) (seen : s = view sc actual) :
    ∃ out, BlsFp12Square.RISCV64.FullPath c.cpu actual es out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual,.nil _,seen,fun _ _ => rfl⟩
  | @segment i _ _ _ _ run =>
    obtain ⟨out,replay,h,frame⟩ := restore_replay run actual seen
    exact ⟨out,.segment (i := i) replay,h,frame⟩
  | append _ _ first last =>
    obtain ⟨mid,left,viewed,keep⟩ := first actual seen
    obtain ⟨out,right,equal,frame⟩ := last mid viewed
    exact ⟨out,left.append right,equal,fun p h => (frame p h).trans (keep p h)⟩

noncomputable def lineView (s : CPU) := view (BlsFp12MulLineStandard.RISCV64.scope s) s

theorem LineTable.mapping (t : LineTable b k s m) (pc : s.pc = lineBase start.pc)
    (mapped : Mapped start s) (place : Placement start outer) :
    BlsFp12MulLineStandard.RISCV64.Mapped s (lineView s) ∧
    ∀ i : BlsFp12MulLineStandard.RISCV64.Image, ChunkCodePlacement i.bytes (i.address s) (lineView s).mem := by
  have exec (i : BlsFp12MulLineStandard.RISCV64.Image) :
      (lineView s).mem.canExec (i.address s) (byteLength i.bytes + 2) = true := by
    rw [lineView,view_mem,restricted_exec]
    · rw [line_address pc];exact mapped.exec (.line i)
    intro j hj
    exact .inl (.inl ⟨i,caller_region_contains_offset _ (t.code i).valid _ hj⟩)
  refine ⟨⟨?_,exec,?_ ⟩,?_⟩
  · intro i j hj
    change UInt8.ofBitVec ((lineView s).mem.read8 (i.address s + BitVec.ofNat 64 j)) = _
    rw [lineView,view_mem,restricted_read8,line_address pc]
    exact mapped.image (.line i) j hj
  · intro i
    rw [line_address pc]
    exact mapped.even (.line i)
  · intro i
    exact ⟨by rw [line_address pc];exact place.code (.line i),exec i,
      (child_verified (.line i) (by intro bad;cases bad)).packed⟩

theorem restore_line {base : Word} {c : BlsFp12MulLineStandard.RISCV64.Invocation base}
    (path : BlsFp12MulLineStandard.RISCV64.Native c s es t) (actual : CPU) (seen : s = view sc actual) :
    ∃ out, BlsFp12MulLineStandard.RISCV64.FullPath c.cpu actual es out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual,.nil _,seen,fun _ _ => rfl⟩
  | @segment i _ _ _ _ run =>
    obtain ⟨out,replay,h,frame⟩ := restore_replay run actual seen
    exact ⟨out,.segment (i := i) replay,h,frame⟩
  | append _ _ first last =>
    obtain ⟨mid,left,viewed,keep⟩ := first actual seen
    obtain ⟨out,right,equal,frame⟩ := last mid viewed
    exact ⟨out,left.append right,equal,fun p h => (frame p h).trans (keep p h)⟩

#print axioms view_read
#print axioms view_write
#print axioms SquareTable.suffix
#print axioms SquareTable.mapping
#print axioms restore_square
#print axioms LineTable.mapping
#print axioms restore_line

end Crypto.BlsMillerLoop.RISCV64

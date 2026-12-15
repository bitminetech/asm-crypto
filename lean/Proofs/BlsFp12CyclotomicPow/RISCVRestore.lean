import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp12CyclotomicPow.RISCVMul

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

namespace Crypto.BlsFp12MulStandard.RISCV64.Ambient.Pow

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)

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

open Crypto.BlsFp6Mul.RISCV64 (view_regs view_pc)
private theorem image_in_scope {base : Addr} (c : Call base) (i : Image) (off : Nat)
    (fits : off < byteLength i.bytes + 2) :
    (scope c.cpu).protected (i.address c.cpu + BitVec.ofNat 64 off) :=
  .inl (.inl ⟨i, caller_region_contains_offset (i.region c.cpu) (c.placement i).window.noWrap off fits⟩)

noncomputable def clipped {base : Addr} (c : Call base) : Invocation base :=
  { c with
    ambient := scope c.cpu
    ambientIncludes := fun _ h => h
    ambientConstantReadOnly := fun p h w => c.separated p w (.inr (.inl h))
    cpu := view (scope c.cpu) c.cpu
    mapped := {
      code := fun i j h => by
        change UInt8.ofBitVec ((view (scope c.cpu) c.cpu).mem.read8
          (i.address c.cpu + BitVec.ofNat 64 j)) = _
        simpa only [view_mem, restricted_read8] using c.mapped.code i j h
      exec := fun i => (restricted_exec (m := c.cpu.mem) (image_in_scope c i)).trans (c.mapped.exec i)
      aligned := c.mapped.aligned
      suffix := fun rotate j fits => by
        change (view (scope c.cpu) c.cpu).mem.read8 ((fetchImage rotate).address c.cpu +
          BitVec.ofNat 64 (byteLength (fetchImage rotate).bytes + j)) = _
        rw [view_mem,restricted_read8]
        exact c.mapped.suffix rotate j fits }
    placement := fun i =>
      ⟨(c.placement i).window,
        (restricted_exec (m := c.cpu.mem) (image_in_scope c i)).trans (c.placement i).executable,
        (c.placement i).packed⟩
    readInput := fun p h => clip_read (.inl (.inr (.inr (.inl h)))) (c.readInput p h)
    readOther := fun p h => clip_read (.inl (.inr (.inr (.inr h)))) (c.readOther p h)
    readOutput := fun p h => clip_read (.inr (.inl h)) (c.readOutput p h)
    writeOutput := fun p h => clip_write (.inl h) (c.writeOutput p h)
    readStack := fun p h => clip_read (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => clip_write (.inr h) (c.writeStack p h)
    readConstants := fun p h => clip_read (.inl (.inr (.inl h))) (c.readConstants p h)
    arithmeticMatch := by simpa only [readLimbs_view] using c.arithmeticMatch
    arithmeticInverse := by simpa only [view_mem, restricted_read64] using c.arithmeticInverse
    localMatch := by simpa only [readLimbs_view] using c.localMatch
    inputCanonical := by
      intro i
      change (coefficients (layout c.cpu) (view (scope c.cpu) c.cpu).mem .input i).canonical
      simpa only [coefficients, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.readFp2,
        Crypto.BlsFpNeg.ARM64.readWords, view_mem, restricted_read64] using c.inputCanonical i

    otherCanonical := by
      intro i
      change (coefficients (layout c.cpu) (view (scope c.cpu) c.cpu).mem .other i).canonical
      simpa only [coefficients, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.readFp2,
        Crypto.BlsFpNeg.ARM64.readWords, view_mem, restricted_read64] using c.otherCanonical i
    permissions := restricted_scope _ _ }
private theorem input_view (sc : BorrowScope) (s : CPU) : inputValue (view sc s) = inputValue s := by
  change Crypto.BlsFp12Mul.element (view sc s).mem ((layout s).base .input) = _
  simp only [inputValue, Crypto.BlsFp12Mul.element, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.readFp2,
    Crypto.BlsFpNeg.ARM64.readWords, view_mem, restricted_read64]

private theorem other_view (sc : BorrowScope) (s : CPU) : otherValue (view sc s) = otherValue s := by
  change Crypto.BlsFp12Mul.element (view sc s).mem ((layout s).base .other) = _
  simp only [otherValue, Crypto.BlsFp12Mul.element, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.readFp2,
    Crypto.BlsFpNeg.ARM64.readWords, view_mem, restricted_read64]

private theorem output_view (sc : BorrowScope) (s t : CPU) :
    outputValue (view sc s) (view sc t) = outputValue s t := by
  change Crypto.BlsFp12Mul.values (view sc t).mem ((layout s).base .result) = _
  simp only [outputValue, Crypto.BlsFp12Mul.values, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.readFp2,
    Crypto.BlsFpNeg.ARM64.readWords, view_mem, restricted_read64]

private theorem rebase {base : Addr} (c : Call base) {s t : CPU} {events : List (List Access)}
    (path : FullPath (clipped c).cpu s events t) : FullPath c.cpu s events t := by
  induction path with
  | nil => exact .nil _
  | @segment i _ _ _ run =>
    have addr : i.address (clipped c).cpu = i.address c.cpu := by
      cases i with
      | wrapper => rfl
      | multiply i => exact multiply_image (s := anchor (clipped c).cpu riscvMulDelta) (origin := c.cpu) rfl i
      | subtract i => exact subtract_image (s := anchor (clipped c).cpu riscvSubDelta) (origin := c.cpu) rfl i
      | add i => exact add_image (s := anchor (clipped c).cpu riscvAddDelta) (origin := c.cpu) rfl i
      | rotate i => cases i with
        | wrapper => rfl
        | child j => cases j <;> rfl
    exact .segment (addr ▸ run)
  | append _ _ first last => exact .append first last


private theorem full {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) {raw : CPU} (small : s = view (scope c.cpu) raw) :
    ∃ out, FullPath c.cpu raw events out ∧ t = view (scope c.cpu) out ∧
      ∀ p, ¬(scope c.cpu).exclusive p → out.mem.cells p = raw.mem.cells p := by
  induction path generalizing raw with
  | nil => exact ⟨_,.nil _,small,fun _ _ => rfl⟩
  | segment _ run =>
    obtain ⟨out,replay,seen,keep⟩ := Crypto.BlsFp6Mul.RISCV64.restore_replay run raw small
    exact ⟨_,.segment replay,seen,keep⟩
  | append _ _ first last =>
    obtain ⟨_,front,agree,ka⟩ := first small
    obtain ⟨_,back,seen,kb⟩ := last agree
    exact ⟨_,.append front back,seen,fun p h => (kb p h).trans (ka p h)⟩

structure Outcome {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu) (otherValue c.cpu)
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  regs : Kept c.cpu out
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem recover {base : Addr} (c : Call base) {out : CPU} {events}
    (path : Native (clipped c) (clipped c).cpu events out) (result : SerialResult (clipped c) out) :
    ∃ raw, FullPath c.cpu c.cpu events raw ∧ Outcome c raw := by
  obtain ⟨serial,whole,seen,unchanged⟩ := full path (raw := c.cpu) rfl
  have reg (r : Reg) : serial.reg r = out.reg r := by rw [seen]; rfl
  have value : outputValue c.cpu serial = reference (inputValue c.cpu) (otherValue c.cpu) := by
    have small := result.value
    rw [seen] at small
    change outputValue (view (scope c.cpu) c.cpu) (view (scope c.cpu) serial) =
      reference (inputValue (view (scope c.cpu) c.cpu)) (otherValue (view (scope c.cpu) c.cpu)) at small
    rwa [output_view, input_view, other_view] at small
  refine ⟨_,rebase c whole,value,?_,(reg _).trans result.stack,fun r h => (reg _).trans (result.regs r h),?_⟩
  · have ret := result.returns
    rw [seen] at ret
    exact ret
  · intro p x y
    exact unchanged p (fun h => h.elim y x)

end Crypto.BlsFp12MulStandard.RISCV64.Ambient.Pow

import Proofs.BlsSimpleSwu.RISCVWalk

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)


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

theorem readLimbs_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  simp only [view_mem, readLimbs, restricted_read64]

open Crypto.BlsFp6Mul.RISCV64 (view_regs view_pc)

variable {base : Addr}

theorem image_view (sc : BorrowScope) (s : CPU) (i : Image) :
    i.address (view sc s) = i.address s := by
  cases i with
  | curve j =>
    cases j with
    | wrapper => rfl
    | multiply i => cases i <;> rfl
    | add i => cases i <;> rfl
  | square i => cases i <;> rfl
  | multiply i => cases i <;> rfl
  | add i => cases i <;> rfl
  | negate i => cases i <;> rfl
  | _ => rfl

theorem literal_view (sc : BorrowScope) (s : CPU) (k : Literal) :
    literalArea (view sc s) k = literalArea s k := by
  cases k with
  | curve op => cases op <;> rfl
  | square op => cases op <;> rfl
  | multiply op => cases op <;> rfl
  | _ => rfl

theorem scope_view (sc : BorrowScope) (s : CPU) : scope (view sc s) = scope s := by
  simp only [scope,codeArea,image_view,literal_view]
  rfl

theorem pair_view (sc : BorrowScope) (s : CPU) (p : Addr) :
    readPair (view sc s).mem p = readPair s.mem p := by
  simp only [readPair,BlsFp6Neg.readFp2,BlsFpNeg.ARM64.readWords,view_mem,restricted_read64]

theorem parameter_view (sc : BorrowScope) (s : CPU) : parameter (view sc s) = parameter s :=
  pair_view sc s _

theorem constants_view (sc : BorrowScope) (s : CPU) (h : Constants s s.mem) :
    Constants (view sc s) (view sc s).mem := by
  constructor <;> intros <;> simp only [literal_view,readLimbs_view,pair_view]
  · exact h.one
  · exact h.coeffA
  · exact h.coeffB
  · exact h.coeffZ
  · exact h.square _
  · exact h.multiply _
  · exact h.curve _
  · exact h.half
  · exact h.inverseExponent
  · exact h.invExponent
  · exact h.invOne
  · apply h.directModulus; assumption
  · rw [view_mem,restricted_read64]; apply h.mulInverse; assumption
  · exact h.exponent
  · exact h.rootOne

private theorem image_in_scope (c : Resources base) (i : Image) (off : Nat)
    (fits : off < byteLength i.bytes + 2) :
    (scope c.cpu).protected (i.address c.cpu + BitVec.ofNat 64 off) :=
  .inl (.inr (.inl ⟨i, caller_region_contains_offset _ (c.validCode i) off fits⟩))

noncomputable def clipped (c : Resources base) : Invocation base := by
  let sc := scope c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    encoded := ?_
    placed := ?_
    alignedCode := by intro i; rw [image_view]; exact c.alignedCode i
    validCode := by intro i; rw [codeArea,image_view]; exact c.validCode i
    alignedReturn := c.alignedReturn
    stackAvailable := c.stackAvailable
    stackAligned := c.stackAligned
    stackRAM := c.stackRAM
    inputWindow := c.inputWindow
    outputWindow := c.outputWindow
    literals := by intro k; rw [literal_view]; exact c.literals k
    stackOutput := c.stackOutput
    separated := by rw [scope_view]; exact c.separated
    readInput := fun p h => clip_read (borrow := sc) (.inl (.inl h)) (c.readInput p h)
    writeOutput := fun p h => clip_write (borrow := sc) (.inl h) (c.writeOutput p h)
    readFrame := fun p h => clip_read (borrow := sc) (.inr (.inr h)) (c.readFrame p h)
    writeFrame := fun p h => clip_write (borrow := sc) (.inr h) (c.writeFrame p h)
    readLiteral := ?_
    constants := constants_view sc _ c.constants
    canonical := by rw [parameter_view]; exact c.canonical
    permissions := by rw [scope_view]; exact restricted_scope _ _
  }
  · intro i; rw [image_view]
    intro j h
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (i.address c.cpu + BitVec.ofNat 64 j)) = _
    simpa only [view_mem,restricted_read8] using c.encoded i j h
  · intro i; rw [image_view]
    exact ⟨(c.placed i).window,(restricted_exec (image_in_scope c i)).trans (c.placed i).executable,
      (c.placed i).packed⟩
  · intro k; rw [literal_view]
    exact fun p h => clip_read (borrow := sc) (.inl (.inr (.inr ⟨k,h⟩))) (c.readLiteral k p h)

theorem clipped_cpu (c : Resources base) : (clipped c).cpu = view (scope c.cpu) c.cpu := rfl

theorem SamePublic.project {a b : Resources base} (same : SamePublic a.cpu b.cpu) :
    SamePublic (clipped a).cpu (clipped b).cpu := by
  refine ⟨same.pc,same.stack,same.inputAddress,same.outputAddress,same.link,?_⟩
  rw [clipped_cpu,clipped_cpu,parameter_view,parameter_view,same.value]

#print axioms readLimbs_view
#print axioms image_view
#print axioms literal_view
#print axioms scope_view
#print axioms pair_view
#print axioms parameter_view
#print axioms constants_view
#print axioms clipped_cpu
#print axioms SamePublic.project

end Crypto.BlsSimpleSwu.RISCV64

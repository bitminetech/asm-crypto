import Proofs.BlsFpMul.ARMReplay
import Proofs.Poly1305.ARM64Scheduling
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters RegisterFrame)

def imageRegion (base : Address) : Region := ⟨base, 1804⟩
def resultAddr (s : Arm64.State) := s.readReg64 .x0
def leftAddr (s : Arm64.State) := s.readReg64 .x1
def rightAddr (s : Arm64.State) := s.readReg64 .x2
def fieldRegion (base : Address) : Region := ⟨base, 48⟩
def stackRegion (s : Arm64.State) : Region := ⟨frameAddress s, 32⟩
def modulusRegion (base : Address) : Region := ⟨base + BitVec.ofNat 64 arm64ModulusOffset, 56⟩

def mulScope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (modulusRegion base).Contains p ∨
    (((fieldRegion (leftAddr s)).Contains p ∨ (fieldRegion (rightAddr s)).Contains p) ∧
      ¬(fieldRegion (resultAddr s)).Contains p)
  exclusive p := (fieldRegion (resultAddr s)).Contains p ∨ (stackRegion s).Contains p

structure Invocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  codeLoaded : (image base).CodeLoaded cpu.mem
  codeExtent : (imageRegion base).Valid
  constantsExtent : (modulusRegion base).Valid
  constantsMatch : tableInput cpu.mem (modulusRegion base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((modulusRegion base).base + 48#64) = BitVec.ofNat 64 negInverse
  valid : (tableInput cpu.mem (rightAddr cpu)).value < modulus
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  stackExtent : (stackRegion cpu).Valid
  codeDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (imageRegion base)
  constantsDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (modulusRegion base)
  leftAlias : resultAddr cpu = leftAddr cpu ∨ (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  rightAlias : resultAddr cpu = rightAddr cpu ∨ (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  stackCode : (stackRegion cpu).Disjoint (imageRegion base)
  stackConstants : (stackRegion cpu).Disjoint (modulusRegion base)
  stackLeft : (stackRegion cpu).Disjoint (fieldRegion (leftAddr cpu))
  stackRight : (stackRegion cpu).Disjoint (fieldRegion (rightAddr cpu))
  stackOutput : (stackRegion cpu).Disjoint (fieldRegion (resultAddr cpu))
  alignedResult : (resultAddr cpu).toNat % 8 = 0
  alignedLeft : (leftAddr cpu).toNat % 8 = 0
  alignedRight : (rightAddr cpu).toNat % 8 = 0
  alignedStack : (frameAddress cpu &&& 15#64) = 0#64
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  readLeft : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readRight : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (modulusRegion base).Contains p → cpu.mem.canRead p 1 = true
  writeResult : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (mulScope base cpu) cpu.mem

def Invocation.Environment {base : Address} (c : Invocation base) :=
  BorrowEnvironment (mulScope base c.cpu) (fun _ => True)

private theorem read_limbs (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (reads : ∀ p, r.Contains p → m.canRead p 1 = true) (size : 48 ≤ r.bytes) :
    TableReads m r.base := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using caller_region_read m r valid reads 0 8 (by omega)
  · exact caller_region_read m r valid reads 8 8 (by omega)
  · exact caller_region_read m r valid reads 16 8 (by omega)
  · exact caller_region_read m r valid reads 24 8 (by omega)
  · exact caller_region_read m r valid reads 32 8 (by omega)
  · exact caller_region_read m r valid reads 40 8 (by omega)

private theorem apart_of_disjoint (a b : Region) (validA : a.Valid) (validB : b.Valid)
    (disjoint : a.Disjoint b) : apart a.base a.bytes b.base b.bytes := by
  intro i inRange
  exact caller_outside_delta _ validA _ (fun hit =>
    disjoint _ ⟨hit, caller_region_contains_offset _ validB _ inRange⟩)

theorem Invocation.operands {base : Address} (c : Invocation base) : Operands c.cpu := by
  have tbl : tableAddress c.cpu = (modulusRegion base).base := by simp [tableAddress, c.pc, modulusRegion]
  refine ⟨read_limbs _ _ c.leftExtent c.readLeft (by change 48 ≤ 48; decide), ?_, c.valid, ?_, ?_, ?_, ?_, ?_,
    c.alignedStack, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off member
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact caller_region_read _ _ c.rightExtent c.readRight _ 8 (by change _ ≤ 48; decide)
  · rw [tbl]; exact read_limbs _ _ c.constantsExtent c.readConstants (by change 48 ≤ 56; decide)
  · rw [tbl]; exact caller_region_read _ _ c.constantsExtent c.readConstants 48 8 (by change 48 + 8 ≤ 56; decide)
  · rw [tbl]; exact c.inverseMatch
  · rw [tbl]; exact c.constantsMatch
  · intro i
    exact caller_region_write _ _ c.resultExtent c.writeResult _ _ (by have := i.isLt; change i.val * 8 + 8 ≤ 48; omega)
  · intro i
    exact caller_region_read _ _ c.stackExtent c.readStack _ _ (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  · intro i
    exact caller_region_write _ _ c.stackExtent c.writeStack _ _ (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  · exact apart_of_disjoint _ _ c.stackExtent c.leftExtent c.stackLeft
  · exact apart_of_disjoint _ _ c.stackExtent c.rightExtent c.stackRight
  · rw [tbl]; exact apart_of_disjoint _ _ c.stackExtent c.constantsExtent c.stackConstants
  · exact apart_of_disjoint _ _ c.resultExtent c.stackExtent (fun p h => c.stackOutput p h.symm)

theorem reference_bytes (result left right : Words)
    (numeric : result.value = referenceValue left.value right.value) :
    result.bytes = referenceBytes left.bytes right.bytes := by
  rw [referenceBytes, Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFpNeg.ofLE_words, ← numeric,
    ← Crypto.BlsFpNeg.ofLE_words]
  exact (EthLib.Base.ByteOrder.toLE_ofLE result.bytes).symm

structure MulResult {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  fieldValue : (tableInput out.mem (resultAddr c.cpu)).bytes =
    referenceBytes (tableInput c.cpu.mem (leftAddr c.cpu)).bytes (tableInput c.cpu.mem (rightAddr c.cpu)).bytes
  returns : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (mulScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    ¬(stackRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def run (s : Arm64.State) := runDecoded code s

def untouchedSaved (r : Nat) : Bool := decide (r = 18 ∨ (23 ≤ r ∧ r ≤ 30))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8500000 in
theorem untouched (s : Arm64.State) : RegisterFrame untouchedSaved s (run s) := by
  apply Crypto.AES128CTR.ARM64.decoded_register_frame
  decide +kernel

private theorem resultByteHeld {base : Address} (c : Invocation base) (i : Fin 6) (j : Fin 8) :
    (mulScope base c.cpu).protected (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 48
    have := i.isLt
    have := j.isLt
    omega)

theorem result_words {base : Address} (c : Invocation base) {serialState out : Arm64.State} (result : Words)
    (same : SameCellsOn (mulScope base c.cpu).protected serialState.mem out.mem)
    (memory : serialState.mem = Crypto.BlsFpNeg.ARM64.writeWords (frameMemory c.cpu) (resultAddr c.cpu) result) :
    tableInput out.mem (resultAddr c.cpu) = result := by
  have word (i : Fin 6) : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) = nthWord result i.val := by
    have agree : out.mem.read64 _ = serialState.mem.read64 _ :=
      read64_eq_of_cells _ (fun j => (same _ (resultByteHeld c i j)).symm)
    rw [agree, memory, Crypto.BlsFpNeg.ARM64.writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  have h4 := word 4
  have h5 := word 5
  cases result
  simp [tableInput, Crypto.BlsFpNeg.ARM64.readWords, nthWord] at h0 h1 h2 h3 h4 h5 ⊢
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem untouched_or_saved (s : Arm64.State) (r : Fin 13)
    (r19 : (run s).readReg64 .x19 = s.readReg64 .x19)
    (r20 : (run s).readReg64 .x20 = s.readReg64 .x20)
    (r21 : (run s).readReg64 .x21 = s.readReg64 .x21)
    (r22 : (run s).readReg64 .x22 = s.readReg64 .x22) :
    nonvolatile (run s) r = nonvolatile s r := by
  obtain ⟨i, bound⟩ := r
  interval_cases i
  all_goals first | exact r19 | exact r20 | exact r21 | exact r22 |
    exact (untouched s).regs _ (by simp only [Fin.val_mk]; decide)

end Crypto.BlsFpMul.ARM64

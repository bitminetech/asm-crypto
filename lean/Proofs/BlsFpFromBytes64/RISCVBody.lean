import Proofs.BlsFpFromBytes64.RISCVInitialTrace
import Proofs.BlsFpFromBytes64.RISCVMulMemory
import Proofs.BlsFpFromBytes64.RISCVAddPath

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree read_field_written fieldRegion)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_valid regionSlice_inside)

def afterLow (s : CPU) : CPU :=
  Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (entered .low (initialized s))

def afterHigh (s : CPU) : CPU :=
  Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (entered .high (afterLow s))

def afterSum (s : CPU) : CPU := Crypto.AES128CTR.RISCV64.runDecoded addCode (entered .sum (afterHigh s))

def bodyTrace (s : CPU) : List (List Access) :=
  (((observations initialCode s ++ multiplyTrace .low (initialized s)) ++ multiplyTrace .high (afterLow s)) ++
    observations (callCode .sum) (afterHigh s)) ++ observations addCode (entered .sum (afterHigh s))

theorem fields_agree {m n : Arm64.Memory} (r : Region) (size : r.bytes = 48) (valid : r.Valid)
    (same : ∀ p, r.Contains p → m.cells p = n.cells p) :
    readLimbs m r.base = readLimbs n r.base := by
  have region : fieldRegion r.base = r := by rcases r with ⟨base, bytes⟩; simp [fieldRegion, ← size]
  change readWords m r.base = readWords n r.base
  exact read_field_agree _ (by rwa [region]) (by rwa [region])

theorem input_operands {base : Addr} (c : Invocation base) :
    readLimbs (initialized c.cpu).mem (childLeft c.cpu .low).base =
      lowWords (captured c.cpu).mem (input c.cpu).base ∧
    readLimbs (initialized c.cpu).mem (childLeft c.cpu .high).base =
      highWords (captured c.cpu).mem (input c.cpu).base := by
  have low : (childLeft c.cpu .low).base = (localArea c.cpu).base := rfl
  have high : (childLeft c.cpu .high).base = (localArea c.cpu).base + 48#64 := by
    unfold childLeft localArea Crypto.HMACSHA256.regionSlice
    rw [BitVec.add_assoc]
    rfl
  constructor
  · rw [(initialized_facts c).memory, low]
    exact encoded_low _ _ _
  · rw [(initialized_facts c).memory, high]
    exact encoded_high _ _ _

theorem products_preserve_left {base : Addr} (c : Invocation base) {t u v : CPU} {i j : Stage}
    (fixed : Pointers c.cpu t) {words : Words} (run : MultiplyPath c i t u v words)
    (apart : (childOutput c.cpu i).Disjoint (childLeft c.cpu j)) :
    readLimbs v.mem (childLeft c.cpu j).base = readLimbs t.mem (childLeft c.cpu j).base := by
  apply fields_agree _ (child_left_size c.cpu j) (child_left_valid c j)
  intro p present
  exact multiplication_preserves c fixed run p
    (fun h => child_frame_left c j p ⟨h, present⟩) (fun h => apart p ⟨h, present⟩)

structure BodyResult {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  value : (readLimbs s.mem (output c.cpu).base).value = representative (reference (inputAt c.cpu.mem (input c.cpu).base))
  status : s.reg 10#5 = 0
  pc : s.pc = base + 704#64
  stack : s.reg 2 = (localArea c.cpu).base
  frame : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (captured c.cpu).mem.cells p
  lowPC : (afterLow c.cpu).pc = base + 678#64
  highPC : (afterHigh c.cpu).pc = base + 694#64
  lowPointers : Pointers c.cpu (afterLow c.cpu)
  highPointers : Pointers c.cpu (afterHigh c.cpu)

private theorem saved_after_load {base : Addr} (c : Invocation base) {p : Addr} (saved : (savedArea c.cpu).Contains p) :
    (initialized c.cpu).mem.cells p = (captured c.cpu).mem.cells p := by
  let used := Crypto.HMACSHA256.regionSlice (stack c.cpu) 80 96
  have valid : used.Valid := regionSlice_valid _ 80 96 c.stackValid (by change _ ≤ 336; decide)
  have apart : used.Disjoint (savedArea c.cpu) :=
    regionSlices_disjoint _ 80 96 224 104 c.stackValid (by decide) (by change _ ≤ 336; decide)
  have delta := Crypto.ARM64.Imported.caller_outside_delta used valid p (fun h => apart p ⟨h, saved⟩)
  rw [(initialized_facts c).memory]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 _ delta

private theorem saved_after_mul {base : Addr} (c : Invocation base) {t u v : CPU} {words : Words}
    (i : Stage) (mul : i.callee = .mul) (fixed : Pointers c.cpu t)
    (run : MultiplyPath c i t u v words) {p : Addr} (saved : (savedArea c.cpu).Contains p) :
    v.mem.cells p = t.mem.cells p := by
  apply multiplication_preserves c fixed run p
  · intro h
    exact regionSlices_disjoint _ 0 80 224 104 c.stackValid (by decide) (by change _ ≤ 336; decide) p ⟨h, saved⟩
  · intro h
    cases i
    · exact regionSlices_disjoint _ 176 48 224 104 c.stackValid (by decide) (by change _ ≤ 336; decide) p ⟨h, saved⟩
    · exact regionSlices_disjoint _ 80 48 224 104 c.stackValid (by decide) (by change _ ≤ 336; decide) p ⟨h, saved⟩
    · cases mul

attribute [local irreducible] initialized entered Crypto.Poly1305.RISCV64.execute Crypto.AES128CTR.RISCV64.runDecoded

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem body_run {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (bodyTrace c.cpu) (afterSum c.cpu) ∧ BodyResult c (afterSum c.cpu) := by
  let t := initialized c.cpu
  let v := afterLow c.cpu
  let w := afterHigh c.cpu
  let sumEntry := entered .sum w
  let out := afterSum c.cpu
  have initial := initialized_facts c
  have prelim := initialized_path_exact c
  have ptr : Pointers c.cpu t := ⟨initial.stack.trans (local_area_base c.cpu), initial.destination⟩
  have pc0 : t.pc = base + BitVec.ofNat 64 Stage.low.setupOffset := by rw [initial.pc, c.pc]; rfl
  obtain ⟨lo, first, low⟩ := multiply_path c .low rfl prelim ptr pc0
  change Path c.cpu t _ v at first
  change MultiplyPath c .low t (entered .low t) v lo at low
  have start0 := prelim.append first
  have pc1 : v.pc = base + BitVec.ofNat 64 Stage.high.setupOffset := low.pc
  obtain ⟨hi, second, high⟩ := multiply_path c .high rfl start0 low.pointers pc1
  change Path c.cpu v _ w at second
  change MultiplyPath c .high v (entered .high v) w hi at high
  have start1 := start0.append second
  have apartHigh : (childOutput c.cpu .low).Disjoint (childLeft c.cpu .high) :=
    fun p h => regionSlices_disjoint _ 128 48 176 48 c.stackValid (by decide) (by change _ ≤ 336; decide) p h.symm
  have apartLow : (childOutput c.cpu .high).Disjoint (childLeft c.cpu .sum) :=
    regionSlices_disjoint _ 80 48 176 48 c.stackValid (by decide) (by change _ ≤ 336; decide)
  have highSource := products_preserve_left c ptr low apartHigh
  have lowProduct := (multiplication_store c ptr low).result
  have highProduct := (multiplication_store c low.pointers high).result
  have leftWord : readLimbs w.mem (childLeft c.cpu .sum).base = lo := by
    rw [products_preserve_left c low.pointers high apartLow]
    exact lowProduct
  have rightWord : readLimbs w.mem (childRight base c.cpu .sum).base = hi := highProduct
  have pc2 : w.pc = base + BitVec.ofNat 64 Stage.sum.setupOffset := high.pc
  have addCall := entered_effect .sum base w pc2
  have addHead := call_path (start1.keeps_placed (original_placed c)) .sum (by rw [c.pc]; exact pc2)
  change Path c.cpu w _ sumEntry at addHead
  have beforeSum := start1.append addHead
  obtain ⟨dst, src1, src2⟩ := child_pointers high.pointers addCall
  change sumEntry.reg 12#5 = (output c.cpu).base at dst
  change sumEntry.reg 10#5 = (childLeft c.cpu .sum).base at src1
  change sumEntry.reg 11#5 = (childRight base c.cpu .sum).base at src2
  have initWords := input_operands c
  have leftOperand : readLimbs (entered .low t).mem (childLeft c.cpu .low).base =
      lowWords (captured c.cpu).mem (input c.cpu).base := by
    rw [low.call.memory]
    exact initWords.1
  have rightOperand : readLimbs (entered .high v).mem (childLeft c.cpu .high).base =
      highWords (captured c.cpu).mem (input c.cpu).base := by
    rw [high.call.memory, highSource]
    exact initWords.2
  have lowRadix : (readLimbs (entered .low t).mem (childRight base c.cpu .low).base).value = radixSquared := by
    change (readLimbs (entered .low t).mem (tableRegion base .radixSquared).base).value = radixSquared
    have called := prelim.append (call_path (prelim.keeps_placed (original_placed c)) .low (by rw [c.pc]; exact pc0))
    rw [keep_table_limbs c called]
    exact c.squaredValue
  have highRadix : (readLimbs (entered .high v).mem (childRight base c.cpu .high).base).value = radixCubed := by
    change (readLimbs (entered .high v).mem (tableRegion base .radixCubed).base).value = radixCubed
    have called := start0.append (call_path (start0.keeps_placed (original_placed c)) .high (by rw [c.pc]; exact pc1))
    rw [keep_table_limbs c called]
    exact c.cubedValue
  have lowValue := low.value
  rw [leftOperand, lowRadix] at lowValue
  have highValue := high.value
  rw [rightOperand, highRadix] at highValue
  have a : readLimbs sumEntry.mem (sumEntry.reg 10#5) = lo := by rw [src1, addCall.memory]; exact leftWord
  have b : readLimbs sumEntry.mem (sumEntry.reg 11#5) = hi := by rw [src2, addCall.memory]; exact rightWord
  have al : lo.value < modulus := by rw [lowValue]; exact Nat.mod_lt _ (by decide +kernel)
  have bl : hi.value < modulus := by rw [highValue]; exact Nat.mod_lt _ (by decide +kernel)
  obtain ⟨addRun, result⟩ := execute_add c beforeSum high.pointers addCall
    (by rwa [← a] at al) (by rwa [← b] at bl)
  have aSub : Crypto.BlsFpSub.RISCV64.readLimbs sumEntry.mem (sumEntry.reg 10#5) = lo := a
  have bSub : Crypto.BlsFpSub.RISCV64.readLimbs sumEntry.mem (sumEntry.reg 11#5) = hi := b
  have value : (readLimbs out.mem (output c.cpu).base).value =
      representative (reference (inputAt c.cpu.mem (input c.cpu).base)) := by
    rw [show out.mem = _ from result.memory, dst,
      show readLimbs _ _ = readWords _ _ from rfl, read_field_written, aSub, bSub,
      Crypto.BlsFpAdd.residues_reference _ _ al bl, Crypto.BlsFpAdd.reference,
      Crypto.BlsFpNeg.ofLE_words, Crypto.BlsFpNeg.ofLE_words, lowValue, highValue, ← captured_input c]
    exact words_correct _ _
  have ret : out.pc = base + 704#64 := by
    change (Crypto.AES128CTR.RISCV64.runDecoded addCode sumEntry).pc = _
    have linkAt : sumEntry.reg 1#5 = base + 704#64 := addCall.link
    rw [result.pc, linkAt]
    exact Crypto.Poly1305.RISCV64.align_link _ (resume_aligned c .sum)
  refine ⟨beforeSum.append addRun, ⟨value, result.status, ret, ?_, ?_, low.pc, high.pc, low.pointers, high.pointers⟩⟩
  · change (Crypto.AES128CTR.RISCV64.runDecoded addCode sumEntry).reg 2#5 = _
    have stack : sumEntry.reg 2#5 = w.reg 2#5 := addCall.stack
    have returnedSP : w.reg 2#5 = c.cpu.reg 2#5 - 256#64 := high.pointers.stack
    rw [result.stack, stack, returnedSP]
    exact (local_area_base c.cpu).symm
  · intro p saved
    rw [show out.mem = _ from result.memory, dst]
    have valid : (fieldRegion (output c.cpu).base).Valid := c.outputValid
    have outside : ¬(fieldRegion (output c.cpu).base).Contains p := by
      intro h
      exact c.stackOutput p ⟨regionSlice_inside _ 224 104 c.stackValid (by change _ ≤ 336; decide) p saved, h⟩
    rw [Crypto.BlsFp2Mul.coefficient_write_outside _ _ _ valid _ outside, addCall.memory]
    exact (saved_after_mul c .high rfl low.pointers high saved).trans
      ((saved_after_mul c .low rfl ptr low saved).trans (saved_after_load c saved))

end Crypto.BlsFpFromBytes64.RISCV64

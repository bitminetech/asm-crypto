import Proofs.BlsFp2MulStandard.ARMProducts
import Proofs.BlsFp2Mul.ARMOutput
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsFp2MulStandard.ARM64

open Image
open Crypto.BlsFp2Mul.ARM64 hiding code resultRegion modulusAddress squareAddress OutputBoundary OutputResult
  ImaginaryStage imaginaryStageProgram storesOutput imaginary_stage compute_outputs realCode maskSquared mask_squared
  compute_real realProgram storeReduced store_reduced loadModulus modulus_address middle_linear
open Crypto.Baseline (Region)
open Crypto.BlsFp2Mul (finishWide imaginaryWide imaginary_exact realWide subtractWords maskCorrection correct_subtraction)
open Crypto.ARM64.Imported (runDecoded caller_outside_delta caller_region_contains_offset trace_read_write_reg64)
open Crypto.Poly1305.ARM64 (run_append localInstruction sequential)
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (modulus)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)

def storeReduced (off : Nat) : List Arm64.Instr :=
  [stp .x15 .x16 .x2 off, stp .x17 .x19 .x2 (off + 16), stp .x20 .x21 .x2 (off + 32)]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
theorem store_reduced (s : Arm64.State) (off : Nat)
    (grants : WriteWords s.mem (s.readReg64 .x2 + BitVec.ofNat 64 off) 6) :
    let out := runDecoded (storeReduced off) s
    out.mem = writeWords s.mem (s.readReg64 .x2 + BitVec.ofNat 64 off) (atLane s 6) 6 ∧ Stores s out := by
  have h0 := grants 0 (by decide)
  have h1 := grants 1 (by decide)
  have h2 := grants 2 (by decide)
  have h3 := grants 3 (by decide)
  have h4 := grants 4 (by decide)
  have h5 := grants 5 (by decide)
  simp [BitVec.add_assoc, Arm64.Reg.x2, Arm64.State.readReg64] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [storeReduced, atLane, lane, wideRegisters, indices,
      runDecoded, stp, writeWords, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.readReg64, BitVec.ofNat_add, BitVec.add_assoc, h0, h1, h2, h3, h4, h5,
      Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21]

def loadModulus : List Arm64.Instr :=
  [.adr false .x27 (BitVec.ofNat 64 (arm64ModulusOffset - 509*4))]

theorem modulus_address (s : Arm64.State) :
    (runDecoded loadModulus s).readReg64 .x27 = s.pc + BitVec.ofNat 64 (arm64ModulusOffset - 509*4) ∧
      (runDecoded loadModulus s).mem = s.mem ∧ (runDecoded loadModulus s).sp = s.sp ∧
      (runDecoded loadModulus s).status = s.status ∧
      (runDecoded loadModulus s).readReg64 .x2 = s.readReg64 .x2 ∧
      (runDecoded loadModulus s).readReg64 .lr = s.readReg64 .lr := by
  simp (config := {decide := true}) [loadModulus, runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg,
    Crypto.ARM64.Imported.trace_read_write_reg64, Arm64.Reg.x27, Arm64.Reg.x2, Arm64.Reg.lr,
    arm64ModulusOffset]

def maskSquared : List Arm64.Instr :=
  [.condSelect .W64 .CSINV .x22 .xzr .xzr .CS,
   .adr false .x1 (BitVec.ofNat 64 (arm64ModulusSquaredOffset - 859*4))]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 16000000 in
theorem mask_squared (s : Arm64.State) :
    let out := runDecoded maskSquared s
    out.readReg64 .x22 = (if !s.pstate.c then BitVec.allOnes 64 else 0) ∧
    out.readReg64 .x1 = s.pc + BitVec.ofNat 64 (arm64ModulusSquaredOffset - 858*4) ∧
    wideWords out 0 = wideWords s 0 ∧ Stable s out := by
  cases c : s.pstate.c <;>
    refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [maskSquared, runDecoded, Arm64.execInstWithSvc, Arm64.execCondSelect,
      Arm64.ConditionHolds, Arm64.State.readReg, Arm64.State.writeReg, trace_read_write_reg64,
      c, BitVec.add_assoc, wideWords, wideRegisters, arm64ModulusSquaredOffset, Arm64.Reg.x0,
      Arm64.Reg.x1, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20,
      Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x27, Arm64.Reg.lr]

def realCode : List Arm64.Instr :=
  (((stackLoadWide 0 ++ stackSubtractWide 96) ++ maskSquared) ++ addMaskedSquared) ++
    (redcCode ++ (subtractModulus ++ selectReduced))

attribute [local irreducible] runDecoded

private theorem stable_stack_words {s t : Arm64.State} (h : Stable s t) (off : Nat) :
    stackWords t off = stackWords s off := by simp only [stackWords, h.memory, h.stack]

private theorem stable_stack_read {s t : Arm64.State} (h : Stable s t) (off : Nat)
    (grant : StackReadable s off) : StackReadable t off := by
  unfold StackReadable
  rwa [h.memory, h.stack]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8500000 in
theorem compute_real (s : Arm64.State) (align : s.sp &&& 15#64 = 0#64)
    (constant : Constants s) (a b : Nat)
    (product0 : pack (stackWords s 0) = a) (product1 : pack (stackWords s 96) = b)
    (first : StackReadable s 0) (second : StackReadable s 96)
    (aSmall : a < modulus * modulus) (bSmall : b < modulus * modulus)
    (pSquared : Word) (pool : ReadWords s.mem pSquared 12)
    (value : pack (readWords s.mem pSquared 12) = modulus * modulus)
    (maskPC : (runDecoded (stackSubtractWide 96) (runDecoded (stackLoadWide 0) s)).pc +
      BitVec.ofNat 64 (arm64ModulusSquaredOffset - 858*4) = pSquared) :
    let out := runDecoded realCode s
    pack (wideWords out 6) = finishWide
      (if b ≤ a then a - b else a + modulus * modulus - b) ∧ Stable s out := by
  let loaded := runDecoded (stackLoadWide 0) s
  let diff := runDecoded (stackSubtractWide 96) loaded
  let mask := runDecoded maskSquared diff
  let corrected := runDecoded addMaskedSquared mask
  obtain ⟨words, frame0⟩ := load_wide s 0 align first
  have words : wideWords loaded 0 = stackWords s 0 := words
  obtain ⟨raw, borrow, frame1⟩ := subtract_wide loaded 96 (frame0.stack ▸ align)
    (stable_stack_read frame0 96 second)
  let rawDiff := subtractWords (wideWords loaded 0) (stackWords loaded 96) false
  have raw : wideWords diff 0 = rawDiff.1 := raw
  have borrow : diff.pstate.c = !rawDiff.2 := borrow
  obtain ⟨maskValue, poolPtr, sameWords, frame2⟩ := mask_squared diff
  have maskValue : mask.readReg64 .x22 = (if rawDiff.2 then BitVec.allOnes 64 else 0) := by
    simpa only [borrow, Bool.not_not] using maskValue
  have poolPtr : mask.readReg64 .x1 = pSquared := poolPtr.trans maskPC
  have untilMask := (frame0.trans frame1).trans frame2
  have poolReadable : ReadWords mask.mem (mask.readReg64 .x1) 12 := by
    rw [poolPtr, untilMask.memory]
    exact pool
  obtain ⟨added, frame3⟩ := add_masked mask rawDiff.2 maskValue poolReadable
  have added : wideWords corrected 0 = (Crypto.Kzg.FrMul.addWords (wideWords mask 0)
    (maskCorrection rawDiff.2 (readWords mask.mem (mask.readReg64 .x1) 12)) false).1 := added
  have result : pack (wideWords corrected 0) = if b ≤ a then a-b else a + modulus*modulus - b := by
    rw [added, sameWords, raw, poolPtr, untilMask.memory]
    have full := correct_subtraction (wideWords loaded 0) (stackWords loaded 96) (readWords s.mem pSquared 12)
      rfl (readWords_length _ _ _) (readWords_length _ _ _)
      (by rwa [words, product0]) (by rwa [stable_stack_words frame0, product1]) value
    have leftVal : pack (wideWords loaded 0) = a := (congrArg pack words).trans product0
    have rightVal : pack (stackWords loaded 96) = b := (congrArg pack (stable_stack_words frame0 96)).trans product1
    rw [← leftVal, ← rightVal]
    exact full
  have bound : pack (wideWords corrected 0) < 2 * modulus * modulus := by
    rw [result, Nat.mul_assoc]
    split <;> omega
  have preserved := untilMask.trans frame3
  obtain ⟨answer, final⟩ := reduction_canonical corrected (preserved.constants constant) bound
  change pack (wideWords (runDecoded realCode s) 6) = _ ∧ _
  simp only [realCode, run_append] at answer final ⊢
  exact ⟨answer.trans (congrArg finishWide result), preserved.trans final⟩

def realProgram := realCode

private def keepDestination (n : Nat) : Bool := decide (n = 2)

private theorem imaginary_keeps_destination :
    imaginaryProgram.all (preservesRegisters keepDestination) = true := by decide +kernel

private theorem real_keeps_destination :
    realProgram.all (preservesRegisters keepDestination) = true := by decide +kernel

def resultRegion (s : Arm64.State) : Region := wordRegion (s.readReg64 .x2) 12

def modulusAddress (s : Arm64.State) : Word :=
  s.pc + BitVec.ofNat 64 (arm64ModulusOffset - 509*4)

def squareAddress (s : Arm64.State) : Word :=
  s.pc + BitVec.ofNat 64 (arm64ModulusSquaredOffset - 509*4)

structure OutputBoundary (s : Arm64.State) : Prop where
  running : s.status = .Running
  aligned : s.sp &&& 15#64 = 0#64
  work : (workRegion s).Valid
  result : (resultRegion s).Valid
  apart : (workRegion s).Disjoint (resultRegion s)
  grants : WriteWords s.mem (s.readReg64 .x2) 12
  scratch : ReadWords s.mem s.sp 36
  modulusRead : ReadWords s.mem (modulusAddress s) 7
  modulusValue : pack (readWords s.mem (modulusAddress s) 6) = modulus
  inverseValue : s.mem.read64 (modulusAddress s + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  modulusValid : (wordRegion (modulusAddress s) 7).Valid
  modulusSeparate : (wordRegion (modulusAddress s) 7).Disjoint (resultRegion s)
  squareRead : ReadWords s.mem (squareAddress s) 12
  squareValue : pack (readWords s.mem (squareAddress s) 12) = modulus * modulus
  squareValid : (wordRegion (squareAddress s) 12).Valid
  squareSeparate : (wordRegion (squareAddress s) 12).Disjoint (resultRegion s)

structure OutputResult (s t : Arm64.State) (real imaginary : Nat) where
  later : Nat → Word
  earlier : Nat → Word
  memory : t.mem = writeWords (writeWords s.mem (s.readReg64 .x2 + 48#64) earlier 6)
    (s.readReg64 .x2) later 6
  realValue : pack (readWords t.mem (s.readReg64 .x2) 6) = real
  imaginaryValue : pack (readWords t.mem (s.readReg64 .x2 + 48#64) 6) = imaginary
  stack : t.sp = s.sp
  status : t.status = s.status
  link : t.readReg64 .lr = s.readReg64 .lr

private theorem table_to_words (s : Arm64.State) :
    tableWords s = readWords s.mem (s.readReg64 .x27) 6 := by
  simp [tableWords, readWords, range_six]

private theorem canRead_written (m : Arm64.Memory) (base dst : Word) (n : Nat)
    (w : Nat → Word) (grant : ReadWords m base n) :
    ReadWords (writeWords m dst w 6) base n := by
  intro i hi
  exact writeWords_canRead _ _ _ _ _ _ (grant i hi)

private theorem footprint_of_imaginary (s : Arm64.State) (b : OutputBoundary s) {base : Word} {n : Nat}
    (valid : (wordRegion base n).Valid) (apart : (wordRegion base n).Disjoint (resultRegion s))
    (w : Nat → Word) :
    readWords (writeWords s.mem (s.readReg64 .x2 + 48#64) w 6) base n = readWords s.mem base n := by
  have validOut : (wordRegion (s.readReg64 .x2 + 48#64) 6).Valid :=
    slice_valid (resultRegion s) 48 48 b.result (by change _ ≤ 96; decide) (by decide)
  apply readWords_other _ _ _ _ _ _ valid validOut
  intro p both
  exact apart p ⟨both.1, slice_inside (resultRegion s) 48 48 b.result (by change _ ≤ 96; decide) (by decide) p both.2⟩


structure ImaginaryStage (s t : Arm64.State) (value : Nat) where
  words : Nat → Word
  memory : t.mem = writeWords s.mem (s.readReg64 .x2 + 48#64) words 6
  numeric : pack ((List.range 6).map words) = value
  stack : t.sp = s.sp
  status : t.status = s.status
  destination : t.readReg64 .x2 = s.readReg64 .x2
  link : t.readReg64 .lr = s.readReg64 .lr
  constants : t.readReg64 .x27 = modulusAddress s

def imaginaryStageProgram : List Arm64.Instr := (loadModulus ++ imaginaryProgram) ++ storeReduced 48

def storesOutput : List Arm64.Instr :=
  (imaginaryStageProgram ++ realProgram) ++ storeReduced 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 18000000 in
theorem middle_linear :
    imaginaryStageProgram.all localInstruction = true ∧
    imaginaryStageProgram.all sequential = true ∧ imaginaryStageProgram.length = 325 := by
  decide +kernel

private theorem output_steps (s : Arm64.State) :
    runDecoded storesOutput s =
      runDecoded (storeReduced 0) (runDecoded realProgram (runDecoded imaginaryStageProgram s)) := by
  simp only [storesOutput, run_append]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem imaginary_stage (s : Arm64.State) (b : OutputBoundary s) (a0 a1 b0 b1 : Nat)
    (h0 : pack (stackWords s 0) = a0*b0) (h1 : pack (stackWords s 96) = a1*b1)
    (h2 : pack (stackWords s 192) = (a0+a1)*(b0+b1))
    (ha0 : a0 < modulus) (ha1 : a1 < modulus) (hb0 : b0 < modulus) (hb1 : b1 < modulus) :
    Nonempty (ImaginaryStage s (runDecoded imaginaryStageProgram s) (finishWide (imaginaryWide a0 a1 b0 b1))) := by
  let table := runDecoded loadModulus s
  let imaginary := runDecoded imaginaryProgram table
  let intermediate := runDecoded (storeReduced 48) imaginary
  obtain ⟨tablePtr, tableMem, tableSP, tableStatus, tableDst, tableLink⟩ := modulus_address s
  have tablePtr : table.readReg64 .x27 = modulusAddress s := tablePtr
  have tableMem : table.mem = s.mem := tableMem
  have tableSP : table.sp = s.sp := tableSP
  have tableStatus : table.status = s.status := tableStatus
  have tableDst : table.readReg64 .x2 = s.readReg64 .x2 := tableDst
  have tableLink : table.readReg64 .lr = s.readReg64 .lr := tableLink
  have const : Constants table := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply readWords_grants_from_table
      intro i hi
      rw [tablePtr, tableMem]
      exact b.modulusRead i (by omega)
    · rw [tablePtr, tableMem]
      exact b.modulusRead 6 (by decide)
    · rw [tablePtr, tableMem]
      exact b.inverseValue
    · rw [table_to_words, tablePtr, tableMem]
      exact b.modulusValue
  have tableStackWords (off : Nat) : stackWords table off = stackWords s off := by
    simp only [stackWords, tableMem, tableSP]
  have readFrame (off : Nat) (h : off+12 ≤ 36) :
      StackReadable table (8*off) := by
    unfold StackReadable
    rw [tableMem, tableSP]
    exact sub_read b.scratch h
  have nonnegative : a0*b0 + a1*b1 ≤ (a0+a1)*(b0+b1) := by
    have exp : (a0+a1)*(b0+b1) = a0*b0 + a1*b1 + (a0*b1+a1*b0) := by ring
    omega
  have imaginaryBound : imaginaryWide a0 a1 b0 b1 < 2 * modulus * modulus := by
    rw [imaginary_exact, Nat.mul_assoc]
    have l := Nat.mul_lt_mul_of_lt_of_lt ha0 hb1
    have r := Nat.mul_lt_mul_of_lt_of_lt ha1 hb0
    omega
  obtain ⟨imValue, imFrame⟩ := compute_imaginary table (tableSP ▸ b.aligned) const
    (a0*b0) (a1*b1) ((a0+a1)*(b0+b1)) ((congrArg pack (tableStackWords 0)).trans h0)
    ((congrArg pack (tableStackWords 96)).trans h1) ((congrArg pack (tableStackWords 192)).trans h2)
    nonnegative imaginaryBound (readFrame 0 (by decide))
    (readFrame 12 (by decide)) (readFrame 24 (by decide))
  have imFrame : Stable table imaginary := imFrame
  have imMem := imFrame.memory.trans tableMem
  have imDst : imaginary.readReg64 .x2 = s.readReg64 .x2 := ((decoded_register_frame keepDestination imaginaryProgram table
    imaginary_keeps_destination).regs 2 rfl).trans tableDst
  have imSP := imFrame.stack.trans tableSP
  have imStatus := imFrame.status.trans tableStatus
  have imLink := imFrame.link.trans tableLink
  have imWrite : WriteWords imaginary.mem (imaginary.readReg64 .x2 + 48#64) 6 := by
    rw [imMem, imDst]
    exact sub_write (offset := 6) b.grants (by decide)
  obtain ⟨storeIm, afterStore⟩ := store_reduced imaginary 48 imWrite
  have tempMem : intermediate.mem = writeWords s.mem (s.readReg64 .x2 + 48#64) (atLane imaginary 6) 6 := by
    have value : intermediate.mem = _ := storeIm
    rwa [imMem, imDst] at value
  have tempSP : intermediate.sp = s.sp := afterStore.stack.trans imSP
  have tempStatus : intermediate.status = s.status := afterStore.status.trans imStatus
  have tempReg (r : BitVec 5) : intermediate.readReg64 (.gpr r) = imaginary.readReg64 (.gpr r) := by
    have kept : intermediate.regs = imaginary.regs := afterStore.regs
    simp only [Arm64.State.readReg64, kept]
  have tempDst := (tempReg 2).trans imDst
  have tempLink := (tempReg 30).trans imLink
  have tempTable := (tempReg 27).trans (imFrame.table.trans tablePtr)
  simp only [imaginaryStageProgram, run_append]
  refine ⟨⟨atLane imaginary 6, tempMem, ?_, tempSP, tempStatus, tempDst, tempLink, tempTable⟩⟩
  rw [(read_at_lane imaginary).2.2]
  exact imValue

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8500000 in
theorem compute_outputs (s : Arm64.State) (b : OutputBoundary s) (a0 a1 b0 b1 : Nat)
    (h0 : pack (stackWords s 0) = a0*b0) (h1 : pack (stackWords s 96) = a1*b1)
    (h2 : pack (stackWords s 192) = (a0+a1)*(b0+b1))
    (ha0 : a0 < modulus) (ha1 : a1 < modulus) (hb0 : b0 < modulus) (hb1 : b1 < modulus) :
    Nonempty (OutputResult s (runDecoded storesOutput s)
      (finishWide (realWide a0 a1 b0 b1)) (finishWide (imaginaryWide a0 a1 b0 b1))) := by
  let intermediate := runDecoded imaginaryStageProgram s
  let real := runDecoded realProgram intermediate
  let out := runDecoded (storeReduced 0) real
  obtain ⟨before⟩ := imaginary_stage s b a0 a1 b0 b1 h0 h1 h2 ha0 ha1 hb0 hb1
  have tempMem : intermediate.mem = writeWords s.mem (s.readReg64 .x2 + 48#64) before.words 6 := before.memory
  have tempSP : intermediate.sp = s.sp := before.stack
  have tempStatus : intermediate.status = s.status := before.status
  have tempDst : intermediate.readReg64 .x2 = s.readReg64 .x2 := before.destination
  have tempLink : intermediate.readReg64 .lr = s.readReg64 .lr := before.link
  have tempTable : intermediate.readReg64 .x27 = modulusAddress s := before.constants
  have tempConst : Constants intermediate := by
    have readable := canRead_written s.mem (modulusAddress s) (s.readReg64 .x2 + 48#64) 7
      before.words b.modulusRead
    refine ⟨readWords_grants_from_table (by rw [tempTable, tempMem]; exact fun i hi => readable i (by omega)),
      by rw [tempTable, tempMem]; exact readable 6 (by decide), ?_, ?_⟩
    · rw [tempTable, tempMem, ← b.inverseValue]
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro i
      have here := caller_region_contains_offset _ b.modulusValid (48+i.val) (by change _ < 56; have := i.isLt; omega)
      apply writeWords_outside
      apply caller_outside_delta _ (slice_valid (resultRegion s) 48 48 b.result (by change _ ≤ 96; decide) (by decide))
      intro hit
      exact b.modulusSeparate _ ⟨by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using here,
        slice_inside (resultRegion s) 48 48 b.result (by change _ ≤ 96; decide) (by decide) _ hit⟩
    · have prefixValid : (wordRegion (modulusAddress s) 6).Valid := by
        have full := b.modulusValid
        change (modulusAddress s).toNat + 56 ≤ 2^64 at full
        change (modulusAddress s).toNat + 48 ≤ 2^64
        omega
      have apart : (wordRegion (modulusAddress s) 6).Disjoint (resultRegion s) := by
        intro p ⟨left, right⟩
        apply b.modulusSeparate p ⟨?_, right⟩
        change (modulusAddress s).toNat ≤ p.toNat ∧ p.toNat < (modulusAddress s).toNat + 48 at left
        change (modulusAddress s).toNat ≤ p.toNat ∧ p.toNat < (modulusAddress s).toNat + 56
        exact ⟨left.1, by have := left.2; omega⟩
      rw [table_to_words, tempTable, tempMem, footprint_of_imaginary s b prefixValid apart, b.modulusValue]
  have secondStack (off : Nat) (fits : off+96 ≤ 288) :
      stackWords intermediate off = stackWords s off := by
    simp only [stackWords, tempMem, tempSP]
    apply footprint_of_imaginary s b
    · exact slice_valid (workRegion s) off 96 b.work fits (by decide)
    · intro q both
      exact b.apart _ ⟨slice_inside (workRegion s) off 96 b.work fits (by decide) _ both.1, both.2⟩
  have tempScratch := canRead_written s.mem s.sp (s.readReg64 .x2 + 48#64) 36 before.words b.scratch
  have readable0 : StackReadable intermediate 0 := by
    unfold StackReadable
    rw [tempMem, tempSP]
    exact sub_read (offset := 0) tempScratch (by decide)
  have readable1 : StackReadable intermediate 96 := by
    unfold StackReadable
    rw [tempMem, tempSP]
    exact sub_read (offset := 12) tempScratch (by decide)
  have aligned : intermediate.sp &&& 15#64 = 0#64 := tempSP ▸ b.aligned
  have tempPC : intermediate.pc = s.pc + BitVec.ofNat 64 (4*325) := by
    have h := middle_linear
    have ready : (runDecoded imaginaryStageProgram s).status = .Running :=
      tempStatus.trans b.running
    have count : imaginaryStageProgram.length = 325 := h.2.2
    have pc := block_straight imaginaryStageProgram s h.1 h.2.1 ready
    rw [count] at pc
    exact pc
  have setupPC : (runDecoded (stackSubtractWide 96) (runDecoded (stackLoadWide 0) intermediate)).pc +
      BitVec.ofNat 64 (arm64ModulusSquaredOffset - 858*4) = squareAddress s := by
    obtain ⟨_, phase⟩ := load_wide intermediate 0 aligned readable0
    have regs : StackReadable (runDecoded (stackLoadWide 0) intermediate) 96 := by
      unfold StackReadable
      rwa [phase.memory, phase.stack]
    obtain ⟨_, _, diff⟩ := subtract_wide (runDecoded (stackLoadWide 0) intermediate) 96 (phase.stack ▸ aligned) regs
    have lin := real_prefix_linear
    have alive : (runDecoded (stackLoadWide 0 ++ stackSubtractWide 96) intermediate).status = .Running := by
      rw [run_append, diff.status, phase.status, tempStatus, b.running]
    have cur := block_straight _ _ lin.1 lin.2.1 alive
    rw [run_append, lin.2.2, tempPC] at cur
    rw [cur, squareAddress, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have p2Read : ReadWords intermediate.mem (squareAddress s) 12 := by
    rw [tempMem]
    exact canRead_written _ _ _ _ _ b.squareRead
  have p2Value : pack (readWords intermediate.mem (squareAddress s) 12) = modulus * modulus := by
    rw [tempMem, footprint_of_imaginary s b b.squareValid b.squareSeparate, b.squareValue]
  obtain ⟨realValue, realFrame⟩ := compute_real intermediate aligned tempConst (a0*b0) (a1*b1)
    ((congrArg pack (secondStack 0 (by decide))).trans h0)
    ((congrArg pack (secondStack 96 (by decide))).trans h1) readable0 readable1
    (Nat.mul_lt_mul_of_lt_of_lt ha0 hb0) (Nat.mul_lt_mul_of_lt_of_lt ha1 hb1) _ p2Read p2Value setupPC
  have realFrame : Stable intermediate real := realFrame
  have realDst : real.readReg64 .x2 = s.readReg64 .x2 := ((decoded_register_frame keepDestination realProgram intermediate
    real_keeps_destination).regs 2 rfl).trans tempDst
  have realWrite : WriteWords real.mem (real.readReg64 .x2 + BitVec.ofNat 64 0) 6 := by
    rw [realFrame.memory, tempMem, realDst]
    intro i hi
    rw [writeWords_canWrite]
    simpa using b.grants i (by omega)
  obtain ⟨stored, endFrame⟩ := store_reduced real 0 realWrite
  have finalMem : out.mem = writeWords (writeWords s.mem (s.readReg64 .x2 + 48#64) before.words 6)
      (s.readReg64 .x2) (atLane real 6) 6 := by
    have value : out.mem = _ := stored
    simpa only [realFrame.memory, tempMem, realDst, BitVec.add_zero] using value
  have finalRegs : out.regs = real.regs := endFrame.regs
  rw [output_steps]
  refine ⟨⟨atLane real 6, before.words, finalMem, ?_, ?_,
    endFrame.stack.trans (realFrame.stack.trans tempSP),
    endFrame.status.trans (realFrame.status.trans tempStatus), ?_⟩⟩
  · change pack (readWords out.mem (s.readReg64 .x2) 6) = _
    rw [finalMem, readWords_written _ _ _ _ (by decide), (read_at_lane real).2.2]
    exact realValue
  · change pack (readWords out.mem (s.readReg64 .x2 + 48#64) 6) = _
    have sourceValid : (wordRegion (s.readReg64 .x2 + 48#64) 6).Valid :=
      slice_valid (resultRegion s) 48 48 b.result (by change _ ≤ 96; decide) (by decide)
    have targetValid : (wordRegion (s.readReg64 .x2) 6).Valid := by
      have extent := b.result
      change (s.readReg64 .x2).toNat + 96 ≤ 2^64 at extent
      change (s.readReg64 .x2).toNat + 48 ≤ 2^64
      omega
    have separate : (wordRegion (s.readReg64 .x2 + 48#64) 6).Disjoint (wordRegion (s.readReg64 .x2) 6) := by
      intro p ⟨high, low⟩
      apply slices_disjoint (resultRegion s) 0 48 48 48 b.result
        (by decide) (by change _ ≤ 96; decide) (by decide) (by decide) p
      exact ⟨by simpa only [slice, resultRegion, wordRegion, BitVec.add_zero] using low, high⟩
    rw [finalMem, readWords_other _ _ _ _ _ _ sourceValid targetValid separate,
      readWords_written _ _ _ _ (by decide)]
    exact before.numeric
  · change out.readReg64 .lr = _
    simpa only [Arm64.Reg.lr, Arm64.State.readReg64, finalRegs] using realFrame.link.trans tempLink

end Crypto.BlsFp2MulStandard.ARM64

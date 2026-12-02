import Proofs.AES128CTR.ARM64MixRow

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canRead_write64 canWrite_write64 write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open Crypto.Keccak256.ARM64 (decodeChunk)

def mixRowControl : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x10 .x10 8#12 false, .addSubImm .W64 .SUBS .xzr .x10 64#12 false,
   .bCond .CC (-124#64)]

set_option maxRecDepth 4096 in
theorem mix_row_control_bound :
    ((mixInstructions.drop (0x8c / 4)).take 3).mapM decodeChunk = some mixRowControl := by
  decide +kernel

def mixLoopRegisters (s : Arm64.State) (i : Fin 10) : BitVec 64 := mixRowRegisters s i.castSucc

structure MixLoopFrame (s out : Arm64.State) : Prop where
  regs : mixLoopRegisters out = mixLoopRegisters s
  link : out.readReg64 .lr = s.readReg64 .lr
  stack : out.sp = s.sp
  status : out.status = s.status

theorem MixLoopFrame.trans {a b c : Arm64.State} (ab : MixLoopFrame a b) (bc : MixLoopFrame b c) : MixLoopFrame a c :=
  ⟨bc.regs.trans ab.regs, bc.link.trans ab.link, bc.stack.trans ab.stack, bc.status.trans ab.status⟩

theorem MixLoopFrame.buffer {s out : Arm64.State} (frame : MixLoopFrame s out) : mixBuffer out = mixBuffer s :=
  congrFun frame.regs 0

theorem MixLoopFrame.mode {s out : Arm64.State} (frame : MixLoopFrame s out) : mixColumnMode out = mixColumnMode s := by
  have register : out.readReg64 .x2 = s.readReg64 .x2 := congrFun frame.regs 2
  rw [mixColumnMode, mixColumnMode, register]

theorem MixLoopFrame.masks {s out : Arm64.State} (frame : MixLoopFrame s out) (masks : RowMasks s) : RowMasks out :=
  ⟨(congrFun frame.regs 3).trans masks.right4, (congrFun frame.regs 4).trans masks.left12,
    (congrFun frame.regs 5).trans masks.right8, (congrFun frame.regs 6).trans masks.left8,
    (congrFun frame.regs 7).trans masks.right12, (congrFun frame.regs 8).trans masks.left4⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem mix_row_control_effect (s : Arm64.State) (i : Fin 8)
    (index : mixRowIndex s = BitVec.ofNat 64 (8 * i.val)) :
    let out := runDecoded mixRowControl s
    mixRowIndex out = BitVec.ofNat 64 (8 * (i.val + 1)) ∧ out.mem = s.mem ∧ MixLoopFrame s out ∧
      out.pc = (if i.val = 7 then s.pc + 12#64 else s.pc - 116#64) := by
  fin_cases i <;> simp [mixRowIndex, Arm64.State.readReg64, Arm64.RegFile.read] at index
  all_goals refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try funext j
  all_goals
    simp (config := {decide := true}) [mixRowControl, mixRowIndex, mixLoopRegisters, mixRowRegisters, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.setPState, Arm64.ConditionHolds, addWithCarry64_add, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x10,
      index, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals fin_cases j <;> rfl

def mixIteration (s : Arm64.State) : Arm64.State := runDecoded mixRowControl (runMixRow s)

set_option maxRecDepth 4096 in
theorem mix_iteration_effect (s : Arm64.State) (i : Fin 8)
    (index : mixRowIndex s = BitVec.ofNat 64 (8 * i.val)) (access : MixRowAccess s) :
    let out := mixIteration s
    let columns := mixColumnMode s
    let value := mixRowResult (s.mem.read64 (mixRowAddress s)) columns
    let mem := if columns then s.mem.write64 (mixRowScratch s) value.2 else s.mem
    out.mem = mem.write64 (mixRowAddress s) value.1 ∧
      mixRowIndex out = BitVec.ofNat 64 (8 * (i.val + 1)) ∧ MixLoopFrame s out ∧
      out.pc = (if i.val = 7 then s.pc + 128#64 else s.pc) := by
  let row := runMixRow s
  obtain ⟨mem, frame, pc⟩ := mix_row_effect s access
  have rowIndex : mixRowIndex row = mixRowIndex s := congrFun frame.regs 10
  obtain ⟨next, keptMem, kept, endPC⟩ := mix_row_control_effect row i (rowIndex.trans index)
  have rowFrame : MixLoopFrame s row :=
    ⟨funext fun j => congrFun frame.regs j.castSucc, frame.link, frame.stack, frame.status⟩
  refine ⟨keptMem.trans mem, next, rowFrame.trans kept, ?_⟩
  change (runDecoded mixRowControl row).pc = _
  rw [endPC, pc]
  by_cases final : i.val = 7 <;> simp [final, BitVec.sub_eq_add_neg, BitVec.add_assoc]

def planeAddress (base : BitVec 64) (i : Fin 8) : BitVec 64 := base + BitVec.ofNat 64 (8 * i.val)

structure MixPlaneSeparation (data scratch : BitVec 64) : Prop where
  dataOutside : ∀ i j k : Fin 8,
    8 ≤ ((planeAddress data i + BitVec.ofNat 64 k.val) - planeAddress scratch j).toNat
  scratchOutside : ∀ i j k : Fin 8,
    8 ≤ ((planeAddress scratch i + BitVec.ofNat 64 k.val) - planeAddress data j).toNat

structure MixLoopAccess (s : Arm64.State) : Prop where
  masks : RowMasks s
  aligned : s.spAligned = true
  dataRead : ∀ i : Fin 8, s.mem.canRead (planeAddress (mixBuffer s) i) 8 = true
  dataWrite : ∀ i : Fin 8, s.mem.canWrite (planeAddress (mixBuffer s) i) 8 = true
  scratchWrite : mixColumnMode s = true → ∀ i : Fin 8, s.mem.canWrite (planeAddress s.sp i) 8 = true
  separate : mixColumnMode s = true → MixPlaneSeparation (mixBuffer s) s.sp

def rowResultAt (s : Arm64.State) (i : Nat) : BitVec 64 × BitVec 64 :=
  mixRowResult (s.mem.read64 (mixBuffer s + BitVec.ofNat 64 (8 * i))) (mixColumnMode s)

def mixPrefixMemory (s : Arm64.State) : Nat → Arm64.Memory
  | 0 => s.mem
  | n + 1 =>
    let prior := mixPrefixMemory s n
    let value := rowResultAt s n
    let memory := if mixColumnMode s then prior.write64 (s.sp + BitVec.ofNat 64 (8 * n)) value.2 else prior
    memory.write64 (mixBuffer s + BitVec.ofNat 64 (8 * n)) value.1

theorem mix_prefix_grants (s : Arm64.State) (count : Nat) (p : BitVec 64) (n : Nat) :
    (s.mem.canRead p n = true → (mixPrefixMemory s count).canRead p n = true) ∧
    (mixPrefixMemory s count).canWrite p n = s.mem.canWrite p n := by
  induction count with
  | zero => exact ⟨id, rfl⟩
  | succ k ih =>
    by_cases mode : mixColumnMode s = true
    · simp only [mixPrefixMemory, mode, if_true, canWrite_write64, ih.2, and_true]
      intro read
      exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (ih.1 read))
    · simp only [mixPrefixMemory, mode, Bool.false_eq_true, if_false, canWrite_write64, ih.2, and_true]
      intro read
      exact canRead_write64 _ _ _ _ _ (ih.1 read)

private theorem outside_plane (p base : BitVec 64) (i : Fin 8) (outside : 64 ≤ (p - base).toNat) :
    8 ≤ (p - planeAddress base i).toNat := by
  have length : (BitVec.ofNat 64 (8 * i.val)).toNat = 8 * i.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have before : BitVec.ofNat 64 (8 * i.val) ≤ p - base := by
    rw [BitVec.le_def, length]
    have := i.isLt
    omega
  rw [planeAddress, ← BitVec.sub_sub, BitVec.toNat_sub_of_le before, length]
  have := i.isLt
  omega

theorem mix_prefix_outside (s : Arm64.State) (count : Nat) (bound : count ≤ 8) (p : BitVec 64)
    (data : 64 ≤ (p - mixBuffer s).toNat) (scratch : mixColumnMode s = true → 64 ≤ (p - s.sp).toNat) :
    (mixPrefixMemory s count).cells p = s.mem.cells p := by
  induction count with
  | zero => rfl
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let mem := mixPrefixMemory s n
    let staged := if mixColumnMode s then mem.write64 (planeAddress s.sp i) (rowResultAt s n).2 else mem
    change (staged.write64 (planeAddress (mixBuffer s) i) (rowResultAt s n).1).cells p = _
    rw [write64_cells_outside _ _ _ _ (outside_plane p _ i data)]
    by_cases mode : mixColumnMode s = true
    · simp only [staged, mode, if_true]
      rw [write64_cells_outside _ _ _ _ (outside_plane p _ i (scratch mode)), ih (by omega)]
    · simpa [staged, mode] using ih (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem different_plane_offsets : ∀ i j k : Fin 8, i ≠ j →
    8 ≤ ((BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k.val) - BitVec.ofNat 64 (8 * j.val)).toNat := by
  decide +kernel

private theorem different_planes (base : BitVec 64) (i j k : Fin 8) (apart : i ≠ j) :
    8 ≤ ((planeAddress base i + BitVec.ofNat 64 k.val) - planeAddress base j).toNat := by
  unfold planeAddress
  rw [BitVec.add_assoc base, ← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]
  exact different_plane_offsets i j k apart

private theorem read64_write_same (m : Arm64.Memory) (p value : BitVec 64) :
    (m.write64 p value).read64 p = value := by
  simpa [writeWords] using writeWords_word m p (fun _ => value) 1 0 (by decide) (by decide)

private theorem read64_write_apart (m : Arm64.Memory) (p q value : BitVec 64)
    (apart : ∀ k : Fin 8, 8 ≤ (p + BitVec.ofNat 64 k.val - q).toNat) :
    (m.write64 q value).read64 p = m.read64 p := by
  apply read64_eq_of_cells
  exact fun k => write64_cells_outside _ _ _ _ (apart k)

set_option maxRecDepth 4096 in
theorem mix_prefix_data (s : Arm64.State) (access : MixLoopAccess s) (count : Nat) (bound : count ≤ 8) (i : Fin 8) :
    (mixPrefixMemory s count).read64 (planeAddress (mixBuffer s) i) =
      if i.val < count then (rowResultAt s i.val).1 else s.mem.read64 (planeAddress (mixBuffer s) i) := by
  induction count with
  | zero => simp [mixPrefixMemory]
  | succ n ih =>
    let j : Fin 8 := ⟨n, by omega⟩
    let memory := mixPrefixMemory s n
    let staged := if mixColumnMode s then memory.write64 (planeAddress s.sp j) (rowResultAt s n).2 else memory
    change (staged.write64 (planeAddress (mixBuffer s) j) (rowResultAt s n).1).read64 _ = _
    by_cases same : i = j
    · subst i
      rw [read64_write_same, if_pos (Nat.lt_succ_self n)]
    · rw [read64_write_apart _ _ _ _ (fun k => different_planes _ i j k same)]
      have stage : staged.read64 (planeAddress (mixBuffer s) i) = memory.read64 (planeAddress (mixBuffer s) i) := by
        by_cases mode : mixColumnMode s = true
        · simp only [staged, mode, if_true]
          exact read64_write_apart _ _ _ _ (fun k => (access.separate mode).dataOutside i j k)
        · simp [staged, mode]
      rw [stage, ih (by omega)]
      have unequal : i.val ≠ n := fun eq => same (Fin.ext eq)
      simp only [show (i.val < n + 1) ↔ (i.val < n) by omega]

set_option maxRecDepth 4096 in
theorem mix_prefix_scratch (s : Arm64.State) (access : MixLoopAccess s) (mode : mixColumnMode s = true)
    (count : Nat) (bound : count ≤ 8) (i : Fin 8) :
    (mixPrefixMemory s count).read64 (planeAddress s.sp i) =
      if i.val < count then (rowResultAt s i.val).2 else s.mem.read64 (planeAddress s.sp i) := by
  induction count with
  | zero => simp [mixPrefixMemory]
  | succ n ih =>
    let j : Fin 8 := ⟨n, by omega⟩
    let memory := mixPrefixMemory s n
    let staged := if mixColumnMode s then memory.write64 (planeAddress s.sp j) (rowResultAt s n).2 else memory
    change (staged.write64 (planeAddress (mixBuffer s) j) (rowResultAt s n).1).read64 _ = _
    rw [read64_write_apart _ _ _ _ (fun k => (access.separate mode).scratchOutside i j k)]
    change (if mixColumnMode s = true then memory.write64 (planeAddress s.sp j) (rowResultAt s n).2 else memory).read64 _ = _
    rw [if_pos mode]
    by_cases same : i = j
    · subst i
      rw [read64_write_same, if_pos (Nat.lt_succ_self n)]
    · rw [read64_write_apart _ _ _ _ (fun k => different_planes _ i j k same), ih (by omega)]
      have unequal : i.val ≠ n := fun eq => same (Fin.ext eq)
      simp only [show (i.val < n + 1) ↔ (i.val < n) by omega]

def runMixRows (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => mixIteration (runMixRows s n)

attribute [local irreducible] mixIteration

set_option maxRecDepth 4096 in
theorem run_mix_rows_effect (s : Arm64.State) (access : MixLoopAccess s) (zero : mixRowIndex s = 0#64)
    (count : Nat) (bound : count ≤ 8) :
    let out := runMixRows s count
    out.mem = mixPrefixMemory s count ∧ mixRowIndex out = BitVec.ofNat 64 (8 * count) ∧ MixLoopFrame s out ∧
      out.pc = (if count = 8 then s.pc + 128#64 else s.pc) := by
  induction count with
  | zero => exact ⟨rfl, zero, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let prior := runMixRows s n
    obtain ⟨mem, index, frame, pc⟩ := ih (by omega)
    have addr : mixRowAddress prior = planeAddress (mixBuffer s) i := by
      rw [mixRowAddress, frame.buffer, index]
      rfl
    have scratch : mixRowScratch prior = planeAddress s.sp i := by
      rw [mixRowScratch, frame.stack, index]
      rfl
    have grant : MixRowAccess prior := by
      refine ⟨frame.masks access.masks, ?_, ?_, ?_, ?_⟩
      · change ((prior.sp &&& 15#64) == 0#64) = true
        rw [frame.stack]
        exact access.aligned
      · rw [addr, mem]
        exact (mix_prefix_grants s n _ _).1 (access.dataRead i)
      · rw [addr, mem, (mix_prefix_grants s n _ _).2]
        exact access.dataWrite i
      · intro mode
        rw [scratch, mem, (mix_prefix_grants s n _ _).2]
        exact access.scratchWrite (frame.mode.symm.trans mode) i
    have input : prior.mem.read64 (mixRowAddress prior) = s.mem.read64 (planeAddress (mixBuffer s) i) := by
      rw [addr, mem, mix_prefix_data s access n (by omega) i]
      simp [i]
    obtain ⟨mixed, next, afterFrame, finalPC⟩ := mix_iteration_effect prior i index grant
    refine ⟨?_, next, frame.trans afterFrame, ?_⟩
    · change (mixIteration prior).mem = _
      rw [mixed, frame.mode, input, addr, scratch, mem]
      rfl
    · change (mixIteration prior).pc = _
      rw [finalPC, pc, if_neg (by omega : n ≠ 8)]
      change (if n = 7 then s.pc + 128#64 else s.pc) = _
      by_cases last : n = 7
      · subst n
        rfl
      · simp [last, show n + 1 ≠ 8 by omega]

def skipFinalColumns : Arm64.Instr := .cbz .W64 false .x2 144#64

set_option maxRecDepth 4096 in
theorem skip_final_columns_bound :
    mixInstructions[0x98 / 4]?.bind decodeChunk = some skipFinalColumns := by
  decide +kernel

theorem skip_final_columns_effect (s : Arm64.State) :
    runDecoded [skipFinalColumns] s = s.setPC (s.pc + (if mixColumnMode s then 4#64 else 144#64)) := by
  by_cases mode : s.readReg64 .x2 = 0#64 <;>
    simp [runDecoded, skipFinalColumns, mixColumnMode, Arm64.execInstWithSvc, Arm64.State.readReg,
      Arm64.State.setPC, Arm64.State.advancePC, mode]

def completeMixColumns (s : Arm64.State) : Arm64.State :=
  let branched := runDecoded [skipFinalColumns] s
  if mixColumnMode s then runDecoded storeColumnsCode (runDecoded finishColumnsCode branched) else branched

def finishColumnValues (s : Arm64.State) : Planes 64 :=
  xorPlanes (planeFrom s s.sp) (timesX (planeFrom s (mixBuffer s)))

attribute [local irreducible] finishColumnsCode storeColumnsCode

set_option maxRecDepth 4096 in
theorem complete_mix_columns_effect (s : Arm64.State)
    (reads : mixColumnMode s = true → ColumnReads s)
    (writes : ∀ i : Fin 8, s.mem.canWrite (planeAddress (mixBuffer s) i) 8 = true) :
    let out := completeMixColumns s
    out.mem = (if mixColumnMode s then writeWords s.mem (mixBuffer s) (fun i => finishColumnValues s (Fin.ofNat 8 i)) 8
      else s.mem) ∧
      mixBuffer out = mixBuffer s ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧ out.readReg64 .x2 = s.readReg64 .x2 ∧
      out.readReg64 .lr = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 144#64 := by
  by_cases mode : mixColumnMode s = true
  · let branched := s.setPC (s.pc + 4#64)
    have original := reads mode
    have loaded : ColumnReads branched := ⟨original.aligned, original.input, original.scratch⟩
    have branch : runDecoded [skipFinalColumns] s = branched := by rw [skip_final_columns_effect, if_pos mode]
    let evaluated := runDecoded finishColumnsCode branched
    obtain ⟨value, mem, sp, status, pc, buffer, key, flag, lr⟩ := finish_columns_effect branched loaded
    have allowed (i : Fin 8) : evaluated.mem.canWrite (mixBuffer evaluated + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [mem, buffer]
      exact writes i
    obtain ⟨outMem, outSP, outStatus, outPC, outBuffer, outKey, outFlag, outLR⟩ := store_columns_effect evaluated allowed
    simp only [completeMixColumns, branch, mode, if_true]
    refine ⟨?_, outBuffer.trans buffer, outKey.trans key, outFlag.trans flag,
      outLR.trans lr, outSP.trans sp, outStatus.trans status, ?_⟩
    · change (runDecoded storeColumnsCode evaluated).mem = _
      rw [outMem, mem, buffer, value]
      rfl
    · change (runDecoded storeColumnsCode evaluated).pc = _
      rw [outPC, pc]
      change s.pc + 4#64 + 108#64 + 32#64 = _
      simp [BitVec.add_assoc]
  · simp only [completeMixColumns, skip_final_columns_effect, mode, Bool.false_eq_true, if_false]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def shiftOnly (s : Arm64.State) : Planes 64 := fun i => shiftRowsPlane (planeFrom s (mixBuffer s) i)

def mixOnly (s : Arm64.State) : Planes 64 := if mixColumnMode s then mixColumns (shiftOnly s) else shiftOnly s

private theorem finish_columns_formula (a : Planes 64) :
    xorPlanes (fun i => rotateOne (a i) ^^^ rotateTwo (a i ^^^ rotateOne (a i)))
      (timesX (fun i => a i ^^^ rotateOne (a i))) = mixColumns a := by
  funext i
  simp only [mixColumns, xorPlanes]
  ac_rfl

attribute [local irreducible] runMixRows completeMixColumns

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem mix_rows_and_columns (s : Arm64.State) (access : MixLoopAccess s) (zero : mixRowIndex s = 0#64)
    (scratchRead : mixColumnMode s = true → ∀ i : Fin 8, s.mem.canRead (planeAddress s.sp i) 8 = true) :
    let rows := runMixRows s 8
    let out := completeMixColumns rows
    planeFrom out (mixBuffer s) = mixOnly s ∧
      out.mem = (if mixColumnMode s then writeWords rows.mem (mixBuffer s) (fun i => mixOnly s (Fin.ofNat 8 i)) 8
        else rows.mem) ∧
      mixBuffer out = mixBuffer s ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧ out.readReg64 .x2 = s.readReg64 .x2 ∧
      out.readReg64 .lr = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 272#64 := by
  let rows := runMixRows s 8
  obtain ⟨mem, _, frame, pc⟩ := run_mix_rows_effect s access zero 8 (by decide)
  have reads (active : mixColumnMode rows = true) : ColumnReads rows := by
    refine ⟨?_, ?_, ?_⟩
    · change ((rows.sp &&& 15#64) == 0#64) = true
      rw [frame.stack]
      exact access.aligned
    · intro i
      rw [mem, frame.buffer]
      exact (mix_prefix_grants s 8 _ _).1 (access.dataRead i)
    · intro i
      rw [mem, frame.stack]
      exact (mix_prefix_grants s 8 _ _).1 (scratchRead (frame.mode.symm.trans active) i)
  have writes (i : Fin 8) : rows.mem.canWrite (planeAddress (mixBuffer rows) i) 8 = true := by
    rw [mem, frame.buffer, (mix_prefix_grants s 8 _ _).2]
    exact access.dataWrite i
  let out := completeMixColumns rows
  obtain ⟨outMem, buffer, key, flag, lr, sp, status, outPC⟩ := complete_mix_columns_effect rows reads writes
  have statePC : out.pc = s.pc + 272#64 := by
    rw [outPC, pc]
    simp [BitVec.add_assoc]
  have data : planeFrom rows (mixBuffer rows) = fun i => (rowResultAt s i.val).1 := by
    funext i
    unfold planeFrom
    rw [mem, frame.buffer]
    exact (mix_prefix_data s access 8 (by decide) i).trans (if_pos i.isLt)
  have computed : planeFrom out (mixBuffer s) = mixOnly s ∧
      out.mem = (if mixColumnMode s then writeWords rows.mem (mixBuffer s) (fun i => mixOnly s (Fin.ofNat 8 i)) 8
        else rows.mem) := by
    by_cases mode : mixColumnMode s = true
    · have scratch : planeFrom rows rows.sp = fun i => (rowResultAt s i.val).2 := by
        funext i
        unfold planeFrom
        rw [mem, frame.stack]
        exact (mix_prefix_scratch s access mode 8 (by decide) i).trans (if_pos i.isLt)
      have final : finishColumnValues rows = mixOnly s := by
        unfold finishColumnValues mixOnly
        rw [data, scratch, if_pos mode]
        simp only [rowResultAt, mixRowResult, mode, if_true]
        exact finish_columns_formula (shiftOnly s)
      have newMem : out.mem = writeWords rows.mem (mixBuffer s) (fun i => mixOnly s (Fin.ofNat 8 i)) 8 := by
        rw [outMem, frame.mode, if_pos mode, frame.buffer, final]
      refine ⟨?_, by simpa [mode] using newMem⟩
      unfold planeFrom
      rw [newMem]
      funext i
      rw [writeWords_word _ _ _ _ _ i.isLt (by decide)]
      exact congrArg (mixOnly s) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    · have unchanged : out.mem = rows.mem := by rw [outMem, frame.mode, if_neg mode]
      refine ⟨?_, by simpa [mode] using unchanged⟩
      have copied : planeFrom out (mixBuffer s) = planeFrom rows (mixBuffer rows) := by
        funext i
        change out.mem.read64 (planeAddress (mixBuffer s) i) = rows.mem.read64 (planeAddress (mixBuffer rows) i)
        rw [unchanged, frame.buffer]
      rw [copied, data]
      simp [rowResultAt, mixRowResult, mixOnly, mode]
      rfl
  exact ⟨computed.1, computed.2, buffer.trans frame.buffer, key.trans (congrFun frame.regs 1),
    flag.trans (congrFun frame.regs 2), lr.trans frame.link, sp.trans frame.stack, status.trans frame.status, statePC⟩

end Crypto.AES128CTR.ARM64

import Proofs.ChaCha20.ARM64XorBlock

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

def sourceBase (cpu : Arm64.State) : Address := cpu.readReg64 .x22
def targetBase (cpu : Arm64.State) : Address := cpu.readReg64 .x23

def sourceLength (cpu : Arm64.State) : Nat := min 64 (remainingBytes cpu)

def selectWidth (cpu : Arm64.State) : CopyWidth :=
  if 64 ≤ remainingBytes cpu then .word else .byte

def transferCount (cpu : Arm64.State) : Nat :=
  if 64 ≤ remainingBytes cpu then 8 else remainingBytes cpu

def initIndex : List Arm64.Instr := [.moveWide .W64 .MOVZ .x9 0#16 0]

def copyStartState (cpu : Arm64.State) : Arm64.State :=
  runDecoded initIndex (runDecoded nextSlice cpu)

def runIteration (cpu : Arm64.State) : Arm64.State :=
  runCopy (selectWidth cpu) (transferCount cpu) (copyStartState (runIterationBlock cpu))

set_option maxRecDepth 16384 in
theorem init_index_decoded :
    checkFragment (xorBodyOffset + 0x60) initIndex = true ∧
    checkFragment (xorBodyOffset + 0x90) initIndex = true := by decide +kernel

theorem xorNV_read {a b : Arm64.State} (same : xorNonvolatile a = xorNonvolatile b) (i : Fin 12) :
    a.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) = b.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) :=
  congrFun same i

theorem xorNV_source {a b : Arm64.State} (h : xorNonvolatile a = xorNonvolatile b) :
    sourceBase a = sourceBase b := xorNV_read h 4

theorem xorNV_target {a b : Arm64.State} (h : xorNonvolatile a = xorNonvolatile b) :
    targetBase a = targetBase b := xorNV_read h 5

theorem xorNV_count {a b : Arm64.State} (h : xorNonvolatile a = xorNonvolatile b) :
    remainingBytes a = remainingBytes b :=
  congrArg BitVec.toNat (xorNV_read h 6)

theorem xorNV_counter {a b : Arm64.State} (h : xorNonvolatile a = xorNonvolatile b) :
    streamCounter a = streamCounter b :=
  congrArg (fun x : Address => UInt32.ofBitVec (x.truncate 32)) (xorNV_read h 3)

def incrementCounterState (cpu : Arm64.State) : Arm64.State :=
  cpu.writeReg32 .x21 (cpu.readReg32 .x21 + 1#32)

set_option maxHeartbeats 2800000 in
theorem choose_chunk (cpu : Arm64.State) :
    let out := copyStartState cpu
    out.sp = cpu.sp ∧ out.mem = cpu.mem ∧ out.status = cpu.status ∧ out.readReg64 .x9 = 0#64 ∧
    out.pc = cpu.pc + (if 64 ≤ remainingBytes cpu then 16#64 else 64#64) ∧
    xorNonvolatile out = xorNonvolatile (incrementCounterState cpu) := by
  let added := (incrementCounterState cpu).advancePC
  let flags := (Arm64.AddWithCarry64 (cpu.readReg64 .x24) 0xffffffffffffffbf#64 true).2
  let tested := (added.setPState flags).advancePC
  have carry : flags.c = decide (64 ≤ remainingBytes cpu) :=
    carry64_sub_ge (cpu.readReg64 .x24) 64#64
  have add : execute (.addSubImm .W32 .ADD .x21 .x21 1#12 false) cpu = added := by
    simp [execute, Arm64.execInstWithSvc, Arm64.evalAddSub, addWithCarry32_add,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg32, added, incrementCounterState]
  have readCount : added.readReg64 .x24 = cpu.readReg64 .x24 := by
    simp (config := { decide := true }) [added, incrementCounterState, Arm64.State.writeReg32,
      Arm64.Reg.x21, Arm64.Reg.x24]
  have test : execute (.addSubImm .W64 .SUBS .xzr .x24 64#12 false) added = tested := by
    simp (config := { decide := true }) [execute, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x24, tested, flags,
      show added.readReg64 (.gpr 24#5) = cpu.readReg64 (.gpr 24#5) from readCount]
  have branch : execute (.bCond .CC 52#64) tested =
      tested.setPC (cpu.pc + (if 64 ≤ remainingBytes cpu then 12#64 else 60#64)) := by
    have pc : tested.pc = cpu.pc + 8#64 := by
      simp [tested, added, flags, incrementCounterState, Arm64.State.writeReg32, Arm64.Reg.x21,
        Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState, BitVec.add_assoc]
    have cbit : tested.pstate.c = flags.c := rfl
    by_cases full : 64 ≤ remainingBytes cpu <;>
      simp [execute, Arm64.execInstWithSvc, Arm64.ConditionHolds, cbit, carry, full, pc,
        Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]
  have pass :
      copyStartState cpu = (((incrementCounterState cpu).writeReg64 .x9 0#64).setPState
        flags).setPC (cpu.pc + (if 64 ≤ remainingBytes cpu then 16#64 else 64#64)) := by
    change execute (.moveWide .W64 .MOVZ .x9 0#16 0)
      (execute (.bCond .CC 52#64)
        (execute (.addSubImm .W64 .SUBS .xzr .x24 64#12 false)
          (execute (.addSubImm .W32 .ADD .x21 .x21 1#12 false) cpu))) = _
    rw [add, test, branch]
    by_cases full : 64 ≤ remainingBytes cpu <;>
      cases cpu <;> simp (config := { decide := true }) [execute, Arm64.execInstWithSvc, tested,
        added, Arm64.Reg.x9, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState,
        Arm64.State.writeReg, Arm64.State.writeReg64, full, BitVec.add_assoc]
  rw [pass]
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩
  · simp (config := { decide := true }) [Arm64.Reg.x9, incrementCounterState, Arm64.State.writeReg32]
  · funext i
    have distinct : ∀ j : Fin 12, BitVec.ofNat 5 (18 + j.val) ≠ 9#5 ∧
        BitVec.ofNat 5 (18 + j.val) ≠ 31#5 := by decide +kernel
    simp [xorNonvolatile, Arm64.Reg.x9, (distinct i).1, (distinct i).2]

theorem increment_source (cpu : Arm64.State) : sourceBase (incrementCounterState cpu) = sourceBase cpu := by
  simp (config := { decide := true }) [sourceBase, incrementCounterState, Arm64.State.writeReg32,
    Arm64.Reg.x22, Arm64.Reg.x21]

theorem increment_target (cpu : Arm64.State) : targetBase (incrementCounterState cpu) = targetBase cpu := by
  simp (config := { decide := true }) [targetBase, incrementCounterState, Arm64.State.writeReg32,
    Arm64.Reg.x23, Arm64.Reg.x21]

theorem increment_count (cpu : Arm64.State) : remainingBytes (incrementCounterState cpu) = remainingBytes cpu := by
  simp (config := { decide := true }) [remainingBytes, incrementCounterState, Arm64.State.writeReg32,
    Arm64.Reg.x24, Arm64.Reg.x21]

theorem increment_counter (cpu : Arm64.State) : streamCounter (incrementCounterState cpu) = streamCounter cpu + 1 := by
  apply UInt32.toBitVec_inj.mp
  simp (config := { decide := true }) [streamCounter, incrementCounterState, Arm64.State.writeReg32,
    Arm64.State.readReg32, Arm64.Reg.x21, UInt32.toBitVec_add, BitVec.truncate_eq_setWidth]

structure IterationEntry (cpu : Arm64.State) : Prop where
  block : IterationBlockEntry cpu
  remaining : 0 < remainingBytes cpu
  sourceRead : ∀ i z, i + z ≤ sourceLength cpu → cpu.mem.canRead (atByte (sourceBase cpu) i) z = true
  targetWrite : ∀ i z, i + z ≤ sourceLength cpu → cpu.mem.canWrite (atByte (targetBase cpu) i) z = true
  streamRead : ∀ i z, i + z ≤ 64 → cpu.mem.canRead (atByte cpu.sp i) z = true
  sourceSeparate : ∀ i < sourceLength cpu, ∀ j < sourceLength cpu,
    atByte (sourceBase cpu) i ≠ atByte (targetBase cpu) j
  scratchSeparate : ∀ i < sourceLength cpu, ∀ j < sourceLength cpu,
    atByte cpu.sp i ≠ atByte (targetBase cpu) j
  unchangedSource : ∀ i < sourceLength cpu,
    32 ≤ (atByte (sourceBase cpu) i - frameBase cpu).toNat ∧
    68 ≤ (atByte (sourceBase cpu) i - cpu.sp).toNat

structure IterationResult (cpu out : Arm64.State) : Prop where
  output : ∀ i, ∀ hi : i < sourceLength cpu,
    out.mem.read8 (atByte (targetBase cpu) i) = cpu.mem.read8 (atByte (sourceBase cpu) i) ^^^
      ((Crypto.Reference.chacha20Block (readBytes cpu.mem (streamKey cpu) 32) (streamCounter cpu)
        (readBytes cpu.mem (streamNonce cpu) 12))[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))).toBitVec
  stack : out.sp = cpu.sp
  status : out.status = cpu.status
  saves : xorNonvolatile out = xorNonvolatile (incrementCounterState cpu)
  pc : out.pc = cpu.pc + (if 64 ≤ remainingBytes cpu then 68#64 else 116#64)
  exterior : ∀ a, 32 ≤ (a - frameBase cpu).toNat → 68 ≤ (a - cpu.sp).toNat →
    sourceLength cpu ≤ (a - targetBase cpu).toNat → out.mem.cells a = cpu.mem.cells a
  readable : ∀ a n, cpu.mem.canRead a n = true → out.mem.canRead a n = true
  writable : ∀ a n, out.mem.canWrite a n = cpu.mem.canWrite a n

private theorem chunk_byte {mem : Arm64.Memory} {base : Address} {bytes : Vector UInt8 64}
    (h : readBytes mem base 64 = bytes) (i : Nat) (hi : i < 64) :
    mem.read8 (atByte base i) = (bytes[i]).toBitVec := by
  have one := congrArg (fun seq : Vector UInt8 64 => (seq[i]'hi).toBitVec) h
  simpa only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, atByte] using one

attribute [local irreducible] runDecoded runBlock runCopy runIterationBlock copyStartState

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
private theorem iteration_details (cpu : Arm64.State) (entry : IterationEntry cpu) :
    let start := copyStartState (runIterationBlock cpu)
    IterationResult cpu (runIteration cpu) ∧ CopyEntry (selectWidth cpu) (transferCount cpu) start := by
  let afterBlock := runIterationBlock cpu
  let start := copyStartState afterBlock
  let width := selectWidth cpu
  let n := transferCount cpu
  let out := runCopy width n start
  have block : IterationBlockResult cpu afterBlock := iteration_block cpu entry.block
  have chunk := choose_chunk afterBlock
  change start.sp = _ ∧ start.mem = _ ∧ start.status = _ ∧ start.readReg64 .x9 = _ ∧
    start.pc = _ ∧ xorNonvolatile start = _ at chunk
  have sp := chunk.1.trans block.stack
  have ms := chunk.2.1
  have ready := chunk.2.2.1.trans block.running
  have saves : xorNonvolatile start = xorNonvolatile (incrementCounterState cpu) := by
    rw [chunk.2.2.2.2.2]
    funext i
    have p := xorNV_read block.saves i
    have c := xorNV_read block.saves (3 : Fin 12)
    simp only [xorNonvolatile, incrementCounterState, Arm64.State.writeReg32, Arm64.Reg.x21,
      reg_write_gpr]
    rw [p]
    change afterBlock.readReg64 (.gpr 21#5) = cpu.readReg64 (.gpr 21#5) at c
    simp only [Arm64.State.readReg32, c]
  have src : sourceAddr start = sourceBase cpu := by
    simp only [sourceAddr, chunk.2.2.2.1, BitVec.add_zero]
    exact (xorNV_source saves).trans (increment_source cpu)
  have dst : targetAddr start = targetBase cpu := by
    simp only [targetAddr, chunk.2.2.2.1, BitVec.add_zero]
    exact (xorNV_target saves).trans (increment_target cpu)
  have ks : streamAddr start = cpu.sp := by simp [streamAddr, chunk.2.2.2.1, sp]
  have guards : width.bytes * n = sourceLength cpu ∧ width.limit start = sourceLength cpu ∧ 0 < n := by
    have same := (xorNV_count saves).trans (increment_count cpu)
    have nonempty := entry.remaining
    by_cases full : 64 ≤ remainingBytes cpu
    · simp [width, n, selectWidth, transferCount, sourceLength, full, Nat.min_eq_left full,
        CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, CopyWidth.limit]
    · have shorter : remainingBytes cpu ≤ 64 := by omega
      simp [width, n, selectWidth, transferCount, sourceLength, full, Nat.min_eq_right shorter,
        CopyWidth.bytes, CopyWidth.memoryWidth, Arm64.MemWidth.bytes, CopyWidth.limit, nonempty]
      exact same
  have copy : CopyEntry width n start := by
    refine ⟨by simpa only [Arm64.State.spAligned, sp] using entry.block.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [chunk.2.2.2.1, guards.1, guards.2.1]
    · rw [guards.2.1]
      exact Nat.min_le_left _ _
    · intro i hi
      have fit : width.bytes * i + width.bytes ≤ sourceLength cpu := by
        rw [← Nat.mul_succ, ← guards.1]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [src, ms]
      exact block.readable _ _ (entry.sourceRead _ _ fit)
    · intro i hi
      have fit : width.bytes * i + width.bytes ≤ sourceLength cpu := by
        rw [← Nat.mul_succ, ← guards.1]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [ks, ms]
      exact block.readable _ _ (entry.streamRead _ _ (fit.trans (Nat.min_le_left _ _)))
    · intro i hi
      have fit : width.bytes * i + width.bytes ≤ sourceLength cpu := by
        rw [← Nat.mul_succ, ← guards.1]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [dst, ms, block.writable]
      exact entry.targetWrite _ _ fit
    · simpa only [src, dst, guards.1] using entry.sourceSeparate
    · simpa only [ks, dst, guards.1] using entry.scratchSeparate
  have effect := copy_effect start copy
  have grants := copy_grants copy
  have inRange := effect.1
  rw [src, ks, dst, guards.1, ms] at inRange
  change IterationResult cpu out ∧ CopyEntry width n start
  refine ⟨⟨?_, effect.2.1.trans sp, effect.2.2.1.trans ready, ?_, ?_, ?_, ?_, ?_⟩, copy⟩
  · intro i hi
    have before := inRange.1 i hi
    have safe := entry.unchangedSource i hi
    have old := read8_of_cell _ (block.exterior _ safe.1 safe.2)
    rw [old] at before
    exact before.trans (congrArg (fun byte => cpu.mem.read8 (atByte (sourceBase cpu) i) ^^^ byte)
      (chunk_byte block.output i (hi.trans_le (Nat.min_le_left _ _))))
  · trans xorNonvolatile start
    · funext i
      exact congrFun effect.2.2.2.1 ⟨i.val, by have := i.isLt; omega⟩
    · exact saves
  · change (runCopy width n start).pc = _
    rw [effect.2.2.2.2.1, if_neg (Nat.ne_of_gt guards.2.2), chunk.2.2.2.2.1, block.returns,
      xorNV_count block.saves]
    split <;> simp [BitVec.add_assoc]
  · intro a offFrame offScratch offTarget
    exact (inRange.2 a offTarget).trans (block.exterior a offFrame offScratch)
  · intro a z h
    apply grants.1
    rw [ms]
    exact block.readable a z h
  · intro a z
    exact (grants.2 a z).trans (by rw [ms, block.writable])

theorem iteration_effect (cpu : Arm64.State) (entry : IterationEntry cpu) :
    IterationResult cpu (runIteration cpu) := (iteration_details cpu entry).1

theorem iteration_copy (cpu : Arm64.State) (entry : IterationEntry cpu) :
    CopyEntry (selectWidth cpu) (transferCount cpu) (copyStartState (runIterationBlock cpu)) :=
  (iteration_details cpu entry).2

end Crypto.ChaCha20.ARM64

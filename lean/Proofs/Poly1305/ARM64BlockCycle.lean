import Proofs.Poly1305.ARM64BlockTail
import Proofs.Poly1305.MessageMemory

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

def remaining (s : Arm64.State) := (s.readReg64 .x2).toNat
def blockAccumulator (s : Arm64.State) := accValue (s.readReg64 .x4) (s.readReg64 .x5) (s.readReg64 .x6)

structure CycleGrants (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  scratchRead : ∀ i w, i + w ≤ 16 → s.mem.canRead (s.sp + BitVec.ofNat 64 i) w = true
  scratchWrite : ∀ i w, i + w ≤ 16 → s.mem.canWrite (s.sp + BitVec.ofNat 64 i) w = true
  sourceRead : ∀ i w, i + w ≤ remaining s →
    s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 i) w = true
  separate : ∀ i < remaining s, 16 ≤ (s.readReg64 .x1 + BitVec.ofNat 64 i - s.sp).toNat

structure BlockRegisters (s : Arm64.State) (pad : Bool) : Prop where
  lowKey : (s.readReg64 .x7).toNat < 2 ^ 60
  highKey : (s.readReg64 .x8).toNat < 2 ^ 60
  scaledKey : (s.readReg64 .x13).toNat = (s.readReg64 .x8).toNat + (s.readReg64 .x8).toNat / 4
  padBit : s.readReg64 .x15 = BitVec.ofNat 64 pad.toNat
  reduced : blockAccumulator s < 4 * radix ^ 2 + radix

structure CycleInput (before ready : Arm64.State) : Prop where
  sp : ready.sp = before.sp
  count : ready.readReg64 .x2 = if 16 ≤ remaining before then before.readReg64 .x2 else 16#64
  source : ready.readReg64 .x1 = if 16 ≤ remaining before then before.readReg64 .x1 else before.sp
  regs : ∀ r ∈ stableBlockRegs, ready.readReg64 r = before.readReg64 r
  inputLo : ready.mem.canRead (ready.readReg64 .x1) 8 = true
  inputHi : ready.mem.canRead (ready.readReg64 .x1 + 8#64) 8 = true
  packed : packWords (ready.mem.read64 (ready.readReg64 .x1)) (ready.mem.read64 (ready.readReg64 .x1 + 8#64)) =
    littleEndian (messageAt before.mem (before.readReg64 .x1) (min (remaining before) 16))
  frame : ∀ p, 16 ≤ (p - before.sp).toNat → ready.mem.cells p = before.mem.cells p
  canRead : ∀ p w, before.mem.canRead p w = true → ready.mem.canRead p w = true
  canWrite : ∀ p w, ready.mem.canWrite p w = before.mem.canWrite p w

def cycleSetup (count : Nat) : List Arm64.Instr :=
  blocksGuard ++ (if count < 16 then prepareTailCode count else [])

def blockCycle (count : Nat) : List Arm64.Instr :=
  cycleSetup count ++ blockInput ++ (blockAdd ++ blockMultiply ++ blockFold) ++ [repeatBlocks]

theorem cycle_setup_allowed (n : Nat) : (cycleSetup n).all localInstruction = true := by
  unfold cycleSetup
  have guard : blocksGuard.all localInstruction = true := by decide +kernel
  simp only [List.all_append, guard, Bool.true_and]
  split
  · exact prepare_tail_allowed _
  · rfl

theorem block_cycle_allowed (n : Nat) : (blockCycle n).all localInstruction = true := by
  simp only [blockCycle, List.all_append, cycle_setup_allowed,
    show blockInput.all localInstruction = true by decide +kernel,
    show blockAdd.all localInstruction = true by decide +kernel,
    show blockMultiply.all localInstruction = true by decide +kernel,
    show blockFold.all localInstruction = true by decide +kernel,
    show [repeatBlocks].all localInstruction = true by decide +kernel, Bool.and_self]

private theorem check_zero_guard : checkStraightLine blocksImage 24 (blocksGuard.take 1) = true := by decide +kernel
private theorem check_block_guard : checkStraightLine blocksImage 28 (blocksGuard.drop 1) = true := by decide +kernel
private theorem check_input : checkStraightLine blocksImage 72 blockInput = true := by decide +kernel
private theorem check_arithmetic : checkStraightLine blocksImage 88 (blockAdd ++ blockMultiply ++ blockFold) = true := by
  decide +kernel
private theorem check_repeat : checkStraightLine blocksImage 200 [repeatBlocks] = true := by decide +kernel

set_option maxHeartbeats 4500000 in
theorem cycle_setup {base : Word} (s : Arm64.State)
    (pc : s.pc = base + 24#64) (code : (blocksImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : CycleGrants s) (nonzero : 0 < remaining s) :
    ∃ ready events, Replay (blocksImage base) s (cycleSetup (remaining s)) events ready ∧
      ready.pc = base + 72#64 ∧ CycleInput s ready := by
  let advanced := runDecoded (blocksGuard.take 1) s
  have notZero : s.readReg64 .x2 ≠ 0#64 := by
    intro zero
    simp [remaining, zero] at nonzero
  have skip : advanced = s.advancePC := blocks_nonzero s notZero
  have nextPC : advanced.pc = base + 28#64 := by
    rw [skip]
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have nextLive : advanced.status = .Running := by rw [skip]; exact live
  obtain ⟨first, before⟩ := fragment_replay check_zero_guard pc code nextLive
  let selected := runDecoded (blocksGuard.drop 1) advanced
  obtain ⟨control, memory, stack, status, regs⟩ := select_full_block advanced
  have reg (r : Arm64.Reg) : selected.readReg64 r = s.readReg64 r := by
    rw [regs r, skip]
    rfl
  have selectMem : selected.mem = s.mem := by rw [memory, skip]; rfl
  have selectSP : selected.sp = s.sp := by rw [stack, skip]; rfl
  have selectLive : selected.status = .Running := status.trans nextLive
  have selectCount : remaining selected = remaining s := congrArg BitVec.toNat (reg .x2)
  have selectPC : selected.pc = base + (if 16 ≤ remaining s then 72#64 else 36#64) := by
    change selected.pc = _ at control
    rw [control, nextPC, show (advanced.readReg64 .x2).toNat = remaining s by rw [skip]; rfl]
    split <;> rw [BitVec.add_assoc] <;> rfl
  obtain ⟨second, middle⟩ := fragment_replay check_block_guard nextPC
    (before.keeps_code (checkStraightLine_permitted check_zero_guard) code) selectLive
  have front : Replay (blocksImage base) s blocksGuard (first ++ second) selected := before.append middle
  have frontCode : (blocksImage base).CodeLoaded selected.mem := by rwa [selectMem]
  by_cases full : 16 ≤ remaining s
  · refine ⟨selected, first ++ second, ?_, by simpa [full] using selectPC,
      ⟨selectSP, ?_, ?_, fun r _ => reg r, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa [cycleSetup, Nat.not_lt_of_ge full] using front
    · simpa [full] using reg .x2
    · simpa [full] using reg .x1
    · rw [selectMem, reg .x1]
      simpa using grants.sourceRead 0 8 (by omega)
    · rw [selectMem, reg .x1]
      exact grants.sourceRead 8 8 full
    · rw [selectMem, reg .x1, Nat.min_eq_right full, packed_full]
    · intro p _
      rw [selectMem]
    · intro p w perm
      rwa [selectMem]
    · intro p w
      rw [selectMem]
  · have short : remaining s < 16 := by omega
    have tailPC : selected.pc = base + 36#64 := by simpa [full] using selectPC
    have align : selected.spAligned = true := by simpa only [Arm64.State.spAligned, selectSP] using grants.aligned
    have write (i w : Nat) (hi : i + w ≤ 16) : selected.mem.canWrite (selected.sp + BitVec.ofNat 64 i) w = true := by
      rw [selectMem, selectSP]
      exact grants.scratchWrite i w hi
    obtain ⟨tail, trace, fetched⟩ := prepare_tail selected tailPC frontCode selectLive align
      (by rwa [show (selected.readReg64 .x2).toNat = remaining s from selectCount])
      (by rwa [show (selected.readReg64 .x2).toNat = remaining s from selectCount])
      (by simpa using write 0 8 (by decide)) (write 8 8 (by decide))
      (fun i hi => by rw [reg .x1, selectSP]; exact grants.separate i (by rwa [← selectCount]))
      (fun i hi => by rw [selectMem, reg .x1]; exact grants.sourceRead i 1 (by
        change i < remaining selected at hi
        rw [← selectCount]
        omega))
      (fun i hi => write i 1 (by omega))
    let ready := runDecoded (prepareTailCode (remaining selected)) selected
    change TailData selected ready (remaining selected) at tail
    change Replay (blocksImage base) selected (prepareTailCode (remaining selected)) trace ready at fetched
    have saw : Replay (blocksImage base) s (cycleSetup (remaining s)) ((first ++ second) ++ trace) ready := by
      simpa [cycleSetup, short, selectCount] using front.append fetched
    have packed : packWords (ready.mem.read64 selected.sp) (ready.mem.read64 (selected.sp + 8#64)) =
        littleEndian (messageAt selected.mem (selected.readReg64 .x1) (remaining selected)) :=
      packed_tail (by rw [selectCount]; omega) tail.bytes
    refine ⟨ready, _, saw, ?_, ⟨tail.sp.trans selectSP, by simp [full, tail.count],
      by simp [full, tail.source, selectSP], fun r hr => (tail.registers r hr).trans (reg r), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [tail.pc, tailPC, BitVec.add_assoc]
      rfl
    · rw [tail.source, selectSP]
      exact tail.canRead _ _ (by rw [selectMem]; simpa using grants.scratchRead 0 8 (by decide))
    · rw [tail.source, selectSP]
      exact tail.canRead _ _ (by rw [selectMem]; exact grants.scratchRead 8 8 (by decide))
    · rw [tail.source, packed, selectMem, reg .x1, selectCount, Nat.min_eq_left short.le]
    · intro p apart
      exact (tail.frame p (by rwa [selectSP])).trans (congrArg (fun m => m.cells p) selectMem)
    · intro p w h
      exact tail.canRead p w (by rwa [selectMem])
    · intro p w
      rw [tail.canWrite, selectMem]

structure CycleResult (before after : Arm64.State) (pad : Bool) : Prop where
  count : remaining after = remaining before - 16
  source : after.readReg64 .x1 =
    (if 16 ≤ remaining before then before.readReg64 .x1 else before.sp) + 16#64
  sp : after.sp = before.sp
  state : after.readReg64 .x0 = before.readReg64 .x0
  link : after.readReg64 .lr = before.readReg64 .lr
  lowKey : after.readReg64 .x7 = before.readReg64 .x7
  highKey : after.readReg64 .x8 = before.readReg64 .x8
  acc : blockAccumulator after = foldedStep (before.readReg64 .x7).toNat (before.readReg64 .x8).toNat
    (blockAccumulator before) (littleEndian (messageAt before.mem (before.readReg64 .x1) (min (remaining before) 16))) pad
  frame : ∀ p, 16 ≤ (p - before.sp).toNat → after.mem.cells p = before.mem.cells p
  canRead : ∀ p w, before.mem.canRead p w = true → after.mem.canRead p w = true
  canWrite : ∀ p w, after.mem.canWrite p w = before.mem.canWrite p w
  registers : BlockRegisters after pad

theorem cycle_result_grants {s t : Arm64.State} {pad : Bool}
    (step : CycleResult s t pad) (grants : CycleGrants s) (hasInput : 0 < remaining t) :
    CycleGrants t := by
  have full : 16 ≤ remaining s := by rw [step.count] at hasInput; omega
  have next : t.readReg64 .x1 = s.readReg64 .x1 + 16#64 := by simpa only [if_pos full] using step.source
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Arm64.State.spAligned, step.sp] using grants.aligned
  · intro i w hi
    rw [step.sp]
    exact step.canRead _ _ (grants.scratchRead i w hi)
  · intro i w hi
    rw [step.sp, step.canWrite]
    exact grants.scratchWrite i w hi
  · intro i w hi
    rw [next, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply step.canRead
    exact grants.sourceRead (16 + i) w (by rw [step.count] at hi; omega)
  · intro i hi
    rw [step.sp, next, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grants.separate (16 + i) (by rw [step.count] at hi; omega)

private theorem finish_cycle (s : Arm64.State) : execute repeatBlocks s = s.setPC (s.pc - 176#64) := by
  simp [execute, repeatBlocks, Arm64.execInstWithSvc, BitVec.sub_eq_add_neg]

private theorem setup_count (s t : Arm64.State) (input : CycleInput s t) :
    (t.readReg64 .x2 - 16#64).toNat = remaining s - 16 := by
  rw [input.count]
  split
  · rename_i full
    exact BitVec.toNat_sub_of_le (by simpa [remaining] using full)
  · rename_i short
    have zero : remaining s - 16 = 0 := by omega
    rw [zero]
    decide

attribute [local irreducible] blockInput blockAdd blockMultiply blockFold selectTail prepareTailCode cycleSetup

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7300000 in
theorem run_block_cycle {base : Word} (s : Arm64.State) (pad : Bool)
    (pc : s.pc = base + 24#64) (code : (blocksImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : CycleGrants s) (keys : BlockRegisters s pad)
    (nonzero : 0 < remaining s) :
    ∃ out events, Replay (blocksImage base) s (blockCycle (remaining s)) events out ∧
      (blocksImage base).CodeLoaded out.mem ∧ out.pc = base + 24#64 ∧ CycleResult s out pad := by
  obtain ⟨ready, trace, setup, atInput, input⟩ := cycle_setup s pc code live grants nonzero
  let loaded := runDecoded blockInput ready
  obtain ⟨w0, w1, nextSrc, nextCount, loadMem, loadLive, loadSp, loadPC⟩ := block_input ready input.inputLo input.inputHi
  have loadedLive : loaded.status = .Running := loadLive.trans setup.done_running
  have loadedPC : loaded.pc = base + 88#64 := by rw [loadPC, atInput, BitVec.add_assoc]; rfl
  have loadedReg (r : Arm64.Reg) (member : r ∈ stableBlockRegs) : loaded.readReg64 r = s.readReg64 r :=
    (block_input_registers ready input.inputLo input.inputHi r member).trans (input.regs r member)
  have loadKey0 := loadedReg .x7 (by simp [stableBlockRegs])
  have loadKey1 := loadedReg .x8 (by simp [stableBlockRegs])
  have loadScale := loadedReg .x13 (by simp [stableBlockRegs])
  have loadAccumulator : blockAccumulator loaded = blockAccumulator s := by
    unfold blockAccumulator
    rw [loadedReg .x4 (by simp [stableBlockRegs]), loadedReg .x5 (by simp [stableBlockRegs]),
      loadedReg .x6 (by simp [stableBlockRegs])]
  have key0 : (loaded.readReg64 .x7).toNat < 2 ^ 60 := by rw [loadKey0]; exact keys.lowKey
  have key1 : (loaded.readReg64 .x8).toNat < 2 ^ 60 := by rw [loadKey1]; exact keys.highKey
  have scale : (loaded.readReg64 .x13).toNat = (loaded.readReg64 .x8).toNat + (loaded.readReg64 .x8).toNat / 4 := by
    rw [loadScale, loadKey1]
    exact keys.scaledKey
  have padding := (loadedReg .x15 (by simp [stableBlockRegs])).trans keys.padBit
  have reduced := block_arithmetic loaded pad padding key0 key1 scale (by rw [← blockAccumulator, loadAccumulator]; exact keys.reduced)
  let computed := runDecoded (blockAdd ++ blockMultiply ++ blockFold) loaded
  obtain ⟨calcPC, calcMem, calcSP, calcLive, calcRegs⟩ := block_arithmetic_frame loaded
  have computedPC : computed.pc = base + 200#64 := by rw [calcPC, loadedPC, BitVec.add_assoc]; rfl
  have computedLive : computed.status = .Running := calcLive.trans loadedLive
  let out := execute repeatBlocks computed
  have outPC : out.pc = base + 24#64 := by
    change (execute repeatBlocks computed).pc = _
    rw [finish_cycle]
    change computed.pc - 176#64 = _
    rw [computedPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have outMem : out.mem = ready.mem := by
    change (execute repeatBlocks computed).mem = ready.mem
    rw [finish_cycle]
    exact calcMem.trans loadMem
  have outSP : out.sp = s.sp := by
    change (execute repeatBlocks computed).sp = s.sp
    rw [finish_cycle]
    exact calcSP.trans (loadSp.trans input.sp)
  have outReg (r : Arm64.Reg) (member : r ∈ blockKept) : out.readReg64 r = loaded.readReg64 r := by
    change (execute repeatBlocks computed).readReg64 r = _
    rw [finish_cycle]
    exact calcRegs r member
  have acc : blockAccumulator out = foldedStep (s.readReg64 .x7).toNat (s.readReg64 .x8).toNat
      (blockAccumulator s) (littleEndian (messageAt s.mem (s.readReg64 .x1) (min (remaining s) 16))) pad := by
    change blockAccumulator (execute repeatBlocks computed) = _
    rw [finish_cycle]
    change blockAccumulator computed = _
    change blockAccumulator computed = _ at reduced
    rw [loadKey0, loadKey1, ← blockAccumulator, loadAccumulator, w0, w1, input.packed] at reduced
    exact reduced
  have bound : blockAccumulator out < 4 * radix ^ 2 + radix := by
    rw [acc, ← input.packed]
    exact foldedStep_bound _ _ _ _ pad keys.reduced (packWords_lt _ _) keys.lowKey keys.highKey
  have readyCode := setup.keeps_code (cycle_setup_allowed _) code
  obtain ⟨loadTrace, loadReplay⟩ := fragment_replay check_input atInput readyCode loadedLive
  have loadCode : (blocksImage base).CodeLoaded loaded.mem := by rwa [loadMem]
  obtain ⟨aluTrace, aluReplay⟩ := fragment_replay check_arithmetic loadedPC loadCode computedLive
  have aluCode : (blocksImage base).CodeLoaded computed.mem := by rwa [calcMem]
  have outLive : out.status = .Running := by
    change (execute repeatBlocks computed).status = .Running
    rw [finish_cycle]
    exact computedLive
  obtain ⟨lastTrace, lastReplay⟩ := fragment_replay check_repeat computedPC aluCode (show out.status = .Running from outLive)
  change Replay (blocksImage base) computed [repeatBlocks] lastTrace out at lastReplay
  have run : Replay (blocksImage base) s (blockCycle (remaining s))
      (trace ++ (loadTrace ++ (aluTrace ++ lastTrace))) out := by
    simpa only [blockCycle, List.append_assoc] using setup.append (loadReplay.append (aluReplay.append lastReplay))
  refine ⟨out, _, run,
    by rwa [outMem], outPC, ⟨?_, ?_, outSP, ?_, ?_, ?_, ?_, acc, ?_, ?_, ?_, ?_⟩⟩
  · change (out.readReg64 .x2).toNat = _
    rw [outReg .x2 (by simp [blockKept]), nextCount]
    exact setup_count s ready input
  · rw [outReg .x1 (by simp [blockKept]), nextSrc, input.source]
  · exact (outReg .x0 (by simp [blockKept])).trans (loadedReg _ (by simp [stableBlockRegs]))
  · exact (outReg .lr (by simp [blockKept])).trans (loadedReg _ (by simp [stableBlockRegs]))
  · exact (outReg .x7 (by simp [blockKept])).trans loadKey0
  · exact (outReg .x8 (by simp [blockKept])).trans loadKey1
  · intro p h
    rw [outMem]
    exact input.frame p h
  · intro p w h
    rw [outMem]
    exact input.canRead p w h
  · intro p w
    rw [outMem]
    exact input.canWrite p w
  · refine ⟨?_, ?_, ?_, ?_, bound⟩
    · rw [outReg .x7 (by simp [blockKept])]
      exact key0
    · rw [outReg .x8 (by simp [blockKept])]
      exact key1
    · rw [outReg .x13 (by simp [blockKept]), outReg .x8 (by simp [blockKept])]
      exact scale
    · rw [outReg .x15 (by simp [blockKept])]
      exact padding

end Crypto.Poly1305.ARM64

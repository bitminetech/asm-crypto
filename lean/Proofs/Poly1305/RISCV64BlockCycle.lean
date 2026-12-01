import Proofs.Poly1305.RISCV64BlockTail
import Proofs.Poly1305.Tag

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported (read8_of_cell)

def cycleSetup (n : Nat) : List Op := blocksGuard ++ (if n < 16 then prepareTailCode n else [])
def blockCycle (n : Nat) : List Op :=
  cycleSetup n ++ blockInput ++ (blockAdd ++ blockMultiply ++ blockFold) ++ [repeatBlocks]

structure BlockRegisters (s : CPU) (pad : Bool) : Prop where
  lowKey : (s.reg 16#5).toNat < 2 ^ 60
  highKey : (s.reg 17#5).toNat < 2 ^ 60
  scaledKey : (s.reg 5#5).toNat = (s.reg 17#5).toNat + (s.reg 17#5).toNat / 4
  padBit : s.mem.read64 (s.reg 2#5 + 16#64) = BitVec.ofNat 64 pad.toNat
  reduced : blockAccumulator s < 4 * radix ^ 2 + radix

def setupKept : List Reg := [1#5, 2#5, 5#5, 10#5, 13#5, 14#5, 15#5, 16#5, 17#5]

structure CycleInput (before ready : CPU) : Prop where
  pc : ready.pc = before.pc + 40#64
  count : ready.reg 12#5 = if 16 ≤ remaining before then before.reg 12#5 else 16#64
  source : ready.reg 11#5 = if 16 ≤ remaining before then before.reg 11#5 else before.reg 2#5
  regs : ∀ r ∈ setupKept, ready.reg r = before.reg r
  packed : packWords (ready.mem.read64 (ready.reg 11#5)) (ready.mem.read64 (ready.reg 11#5 + 8#64)) =
    littleEndian (messageAt before.mem (before.reg 11#5) (min (remaining before) 16))
  frame : ∀ p, 16 ≤ (p - before.reg 2#5).toNat → ready.mem.cells p = before.mem.cells p

set_option maxHeartbeats 6000000 in
theorem cycle_setup (s : CPU) (nonzero : 0 < remaining s)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    CycleInput s (execute (cycleSetup (remaining s)) s) := by
  let advanced := execute (blocksGuard.take 1) s
  have notZero : s.reg 12#5 ≠ 0#64 := by intro eq; simp [remaining, eq] at nonzero
  have first : advanced = s.advance 2 := by
    change execute (blocksGuard.take 1) s = _
    rw [zero_guard, if_neg notZero]
  let selected := execute (blocksGuard.drop 1) advanced
  obtain ⟨control, memory, preserved⟩ := full_guard advanced
  have reg (r : Reg) (other : r ≠ 6#5) : selected.reg r = s.reg r := by rw [preserved r other, first]; rfl
  have selectMem : selected.mem = s.mem := by rw [memory, first]; rfl
  have selectCount : remaining selected = remaining s := congrArg BitVec.toNat (reg 12#5 (by decide))
  have selectPC : selected.pc = s.pc + (if 16 ≤ remaining s then 40#64 else 8#64) := by
    rw [control, first]
    change s.pc + 2#64 + (if 16 ≤ remaining s then 38#64 else 6#64) = _
    split <;> rw [BitVec.add_assoc] <;> rfl
  have splitGuard : blocksGuard.take 1 ++ blocksGuard.drop 1 = blocksGuard := List.take_append_drop _ _
  have guardOut : execute blocksGuard s = selected := by rw [← splitGuard, execute_append]
  by_cases full : 16 ≤ remaining s
  · have goalEq : execute (cycleSetup (remaining s)) s = selected := by
      simp only [cycleSetup, if_neg (Nat.not_lt_of_ge full), List.append_nil, guardOut]
    rw [goalEq]
    refine ⟨by simpa only [if_pos full] using selectPC,
      by simpa only [if_pos full] using reg 12#5 (by decide),
      by simpa only [if_pos full] using reg 11#5 (by decide), ?_, ?_, ?_⟩
    · intro r member
      apply reg r
      intro eq
      subst r
      simpa [setupKept] using member
    · rw [selectMem, reg 11#5 (by decide), Nat.min_eq_right full, packed_full]
    · intro p _
      rw [selectMem]
  · have short : remaining s < 16 := by omega
    let ready := execute (prepareTailCode (remaining selected)) selected
    have prep : TailData selected ready (remaining selected) := prepare_tail selected
      (by rwa [selectCount]) (by rwa [selectCount])
      (fun i hi => by rw [reg 11#5 (by decide), reg 2#5 (by decide)]; exact apart i (by rwa [← selectCount]))
    have goalEq : execute (cycleSetup (remaining s)) s = ready := by
      simp only [cycleSetup, if_pos short, execute_append, guardOut, ready, selectCount]
    have packed : packWords (ready.mem.read64 (selected.reg 2#5)) (ready.mem.read64 (selected.reg 2#5 + 8#64)) =
        littleEndian (messageAt selected.mem (selected.reg 11#5) (remaining selected)) :=
      packed_tail (by rw [selectCount]; omega) prep.bytes
    rw [goalEq]
    refine ⟨?_, by simpa only [if_neg full] using prep.count,
      by simp only [if_neg full, prep.source, reg 2#5 (by decide)], ?_, ?_, ?_⟩
    · rw [prep.pc, selectPC, if_neg full, BitVec.add_assoc]
      rfl
    · intro r member
      have distinct : r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 28#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 := by
        simp only [setupKept, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨h6, h7, h28, h11, h12⟩ := distinct
      exact (prep.regs r h6 h7 h28 h11 h12).trans (reg r h6)
    · rw [prep.source, packed, selectMem, reg 11#5 (by decide), selectCount, Nat.min_eq_left short.le]
    · intro p outside
      exact (prep.frame p (by rwa [reg 2#5 (by decide)])).trans (congrArg (fun m => m.cells p) selectMem)

private def aluKept : List Reg := [1#5, 2#5, 5#5, 10#5, 11#5, 12#5, 16#5, 17#5]

private theorem kept_of_targets (code : List Op) (s : CPU) (r : Reg)
    (targets : ∀ op ∈ code, op.target ≠ some r) : (execute code s).reg r = s.reg r := by
  induction code generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change (execute rest (op.step s)).reg r = _
    rw [ih (op.step s) (fun i hi => targets i (List.mem_cons_of_mem _ hi))]
    exact op.keeps_register s r (targets op (by simp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6600000 in
private theorem alu_frame (s : CPU) :
    let ops := blockAdd ++ blockMultiply ++ blockFold
    let out := execute ops s
    out.pc = s.pc + 136#64 ∧ out.mem = s.mem ∧ ∀ r ∈ aluKept, out.reg r = s.reg r := by
  refine ⟨?_, ?_, ?_⟩
  · have linear : (blockAdd ++ blockMultiply ++ blockFold).all Op.linear = true := by decide +kernel
    have pc_advance (ops : List Op) (s : CPU) (straight : ops.all Op.linear = true) :
        (execute ops s).pc = s.pc + BitVec.ofNat 64 ((ops.map Op.width).sum) := by
      induction ops generalizing s with
      | nil => simp [execute]
      | cons op ops ih =>
        simp only [List.all_cons, Bool.and_eq_true] at straight
        change (execute ops (op.step s)).pc = _
        rw [ih _ straight.2, op.linear_pc straight.1 s, List.map_cons, List.sum_cons,
          BitVec.ofNat_add, BitVec.add_assoc]
    exact pc_advance _ s linear
  · have memory (ops : List Op) (s : CPU) (readOnly : ∀ op ∈ ops, ∀ c, (op.step c).mem = c.mem) :
        (execute ops s).mem = s.mem := by
      induction ops generalizing s with
      | nil => rfl
      | cons op tail ih =>
        change (execute tail (op.step s)).mem = _
        rw [ih _ (fun i hi => readOnly i (List.mem_cons_of_mem _ hi)), readOnly op (by simp)]
    apply memory
    intro op hit c
    simp only [blockAdd, blockMultiply, blockFold, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hit
    repeat' rcases hit with rfl | hit
    all_goals rfl
  · intro r member
    apply kept_of_targets
    intro op hit no
    have good : (blockAdd ++ blockMultiply ++ blockFold).all
        (fun instruction => !(aluKept.any (fun reg => instruction.target == some reg))) = true := by decide +kernel
    have rule := List.all_eq_true.mp good op hit
    have changed : aluKept.any (fun reg => op.target == some reg) = true :=
      List.any_eq_true.mpr ⟨r, member, by simp only [no, beq_self_eq_true]⟩
    simp [changed] at rule

structure CycleResult (before after : CPU) (pad : Bool) : Prop where
  pc : after.pc = before.pc
  count : remaining after = remaining before - 16
  source : after.reg 11#5 = (if 16 ≤ remaining before then before.reg 11#5 else before.reg 2#5) + 16#64
  sp : after.reg 2#5 = before.reg 2#5
  state : after.reg 10#5 = before.reg 10#5
  link : after.reg 1#5 = before.reg 1#5
  lowKey : after.reg 16#5 = before.reg 16#5
  highKey : after.reg 17#5 = before.reg 17#5
  acc : blockAccumulator after = foldedStep (before.reg 16#5).toNat (before.reg 17#5).toNat
    (blockAccumulator before) (littleEndian (messageAt before.mem (before.reg 11#5) (min (remaining before) 16))) pad
  frame : ∀ p, 16 ≤ (p - before.reg 2#5).toNat → after.mem.cells p = before.mem.cells p
  registers : BlockRegisters after pad

private theorem execute_cycle_fragments (a b c d : List Op) (s : CPU) :
    execute (a ++ b ++ c ++ d) s = execute d (execute c (execute b (execute a s))) := by
  simp only [execute_append]

private theorem repeat_block_effect (s : CPU) :
    execute [repeatBlocks] s = {s with pc := s.pc - 188#64} := by
  rw [BitVec.sub_eq_add_neg]
  rfl

attribute [local irreducible] blocksGuard blockInput blockAdd blockMultiply blockFold cycleSetup execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7300000 in
theorem run_block_cycle (s : CPU) (pad : Bool) (keys : BlockRegisters s pad)
    (nonzero : 0 < remaining s)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    CycleResult s (execute (blockCycle (remaining s)) s) pad := by
  generalize hReady : execute (cycleSetup (remaining s)) s = ready
  have input : CycleInput s ready := hReady ▸ cycle_setup s nonzero apart
  generalize hLoaded : execute blockInput ready = loaded
  have inputFacts := block_input ready
  dsimp only at inputFacts
  rw [hLoaded] at inputFacts
  obtain ⟨loadPC, loadMem, w0, w1, nextSrc, nextCount, loadRegs⟩ := inputFacts
  generalize hComputed : execute (blockAdd ++ blockMultiply ++ blockFold) loaded = computed
  have computedFacts := alu_frame loaded
  dsimp only at computedFacts
  rw [hComputed] at computedFacts
  obtain ⟨aluPC, aluMem, aluRegs⟩ := computedFacts
  let out := execute [repeatBlocks] computed
  have outEffect : out = { computed with pc := computed.pc - 188#64 } :=
    repeat_block_effect computed
  have linked : execute (blockCycle (remaining s)) s = out := by
    unfold blockCycle
    rw [execute_cycle_fragments, hReady, hLoaded, hComputed]
  have invariant (r : Reg) (member : r ∈ setupKept)
      (n6 : r ≠ 6#5) (n7 : r ≠ 7#5) (n11 : r ≠ 11#5) (n12 : r ≠ 12#5) :
      loaded.reg r = s.reg r := (loadRegs r n6 n7 n11 n12).trans (input.regs r member)
  have load0 := invariant 16#5 (by simp [setupKept]) (by decide) (by decide) (by decide) (by decide)
  have load1 := invariant 17#5 (by simp [setupKept]) (by decide) (by decide) (by decide) (by decide)
  have loadScale := invariant 5#5 (by simp [setupKept]) (by decide) (by decide) (by decide) (by decide)
  have loadStack := invariant 2#5 (by simp [setupKept]) (by decide) (by decide) (by decide) (by decide)
  have loadAcc : blockAccumulator loaded = blockAccumulator s := by
    unfold blockAccumulator
    rw [invariant 13#5 (by simp [setupKept]) (by decide) (by decide) (by decide) (by decide),
      invariant 14#5 (by simp [setupKept]) (by decide) (by decide) (by decide) (by decide),
      invariant 15#5 (by simp [setupKept]) (by decide) (by decide) (by decide) (by decide)]
  have padRead : loaded.mem.read64 (loaded.reg 2#5 + 16#64) = BitVec.ofNat 64 pad.toNat := by
    rw [loadMem, loadStack, ← keys.padBit]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply input.frame
    rw [BitVec.add_assoc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have hi := j.isLt
    omega
  have r0 : (loaded.reg 16#5).toNat < 2 ^ 60 := by rw [load0]; exact keys.lowKey
  have r1 : (loaded.reg 17#5).toNat < 2 ^ 60 := by rw [load1]; exact keys.highKey
  have scaled : (loaded.reg 5#5).toNat = (loaded.reg 17#5).toNat + (loaded.reg 17#5).toNat / 4 := by rw [loadScale, load1]; exact keys.scaledKey
  have arith := block_arithmetic loaded pad padRead r0 r1 scaled (by rw [← blockAccumulator, loadAcc]; exact keys.reduced)
  have kept (r : Reg) (member : r ∈ aluKept) : out.reg r = loaded.reg r := by
    rw [outEffect]
    exact aluRegs r member
  have outMem : out.mem = ready.mem := by
    rw [outEffect]
    exact aluMem.trans loadMem
  have outStack : out.reg 2#5 = s.reg 2#5 := (kept 2#5 (by simp [aluKept])).trans loadStack
  have acc : blockAccumulator out = foldedStep (s.reg 16#5).toNat (s.reg 17#5).toNat (blockAccumulator s)
      (littleEndian (messageAt s.mem (s.reg 11#5) (min (remaining s) 16))) pad := by
    rw [outEffect]
    change blockAccumulator computed = _
    change blockAccumulator (execute (blockAdd ++ blockMultiply ++ blockFold) loaded) = _ at arith
    rw [hComputed, load0, load1, ← blockAccumulator, loadAcc, w0, w1, input.packed] at arith
    exact arith
  have hBound : blockAccumulator out < 4 * radix ^ 2 + radix := by
    rw [acc, ← input.packed]
    exact foldedStep_bound _ _ _ _ pad keys.reduced (packWords_lt _ _) keys.lowKey keys.highKey
  rw [linked]
  refine ⟨?_, ?_, ?_, outStack, ?_, ?_, (kept 16#5 (by simp [aluKept])).trans load0,
    (kept 17#5 (by simp [aluKept])).trans load1, acc, ?_, ?_⟩
  · rw [outEffect]
    change computed.pc - 188#64 = _
    rw [aluPC, loadPC, input.pc, BitVec.add_assoc, BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  · change (out.reg 12#5).toNat = _
    rw [kept 12#5 (by simp [aluKept]), nextCount, input.count]
    split
    · rename_i enough
      exact BitVec.toNat_sub_of_le (by simpa [remaining] using enough)
    · rename_i insufficient
      have empty : remaining s - 16 = 0 := by omega
      rw [empty]
      decide
  · rw [kept 11#5 (by simp [aluKept]), nextSrc, input.source]
  · exact (kept 10#5 (by simp [aluKept])).trans
      (invariant 10#5 (by simp [setupKept]) (by decide) (by decide) (by decide) (by decide))
  · exact (kept 1#5 (by simp [aluKept])).trans
      (invariant 1#5 (by simp [setupKept]) (by decide) (by decide) (by decide) (by decide))
  · intro p h
    rw [outMem]
    exact input.frame p h
  · refine ⟨?_, ?_, ?_, ?_, hBound⟩
    · rw [kept 16#5 (by simp [aluKept])]
      exact r0
    · rw [kept 17#5 (by simp [aluKept])]
      exact r1
    · rw [kept 5#5 (by simp [aluKept]), kept 17#5 (by simp [aluKept])]
      exact scaled
    · rw [outMem, kept 2#5 (by simp [aluKept])]
      rw [loadMem] at padRead
      exact padRead

end Crypto.Poly1305.RISCV64

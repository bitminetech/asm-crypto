import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (byteLength)

abbrev BlocksReplay (base : Word) := Replay blocksInstructions base
abbrev BlocksCode (base : Word) := CodeGrants blocksInstructions base

theorem enter_checked : checkFragment blocksInstructions 0 blocksEnter = true := by decide +kernel
theorem zero_checked : checkFragment blocksInstructions 0x1a (blocksGuard.take 1) = true := by decide +kernel
theorem full_checked : checkFragment blocksInstructions 0x1c (blocksGuard.drop 1) = true := by decide +kernel
theorem clear_checked : checkFragment blocksInstructions 0x22 clearTail = true := by decide +kernel
theorem copy_checked : checkFragment blocksInstructions 0x28 copyTailByte = true := by decide +kernel
theorem select_checked : checkFragment blocksInstructions 0x3e selectTail = true := by decide +kernel
theorem input_checked : checkFragment blocksInstructions 0x42 blockInput = true := by decide +kernel
theorem arithmetic_checked :
    checkFragment blocksInstructions 0x4e (blockAdd ++ blockMultiply ++ blockFold) = true := by decide +kernel
theorem repeat_checked : checkFragment blocksInstructions 0xd6 [repeatBlocks] = true := by decide +kernel
theorem finish_checked : checkFragment blocksInstructions 0xd8 blocksFinish = true := by decide +kernel

private theorem preserve_grants {s t : CPU} {ops : List Op} (same : t = execute ops s)
    (stack : t.reg 2#5 = s.reg 2#5) (source : t.reg 11#5 = s.reg 11#5) (count : remaining t = remaining s)
    (grants : CycleGrants s) : CycleGrants t := by
  have grantsAt (p : Addr) (n : Nat) :
      t.mem.canWrite p n = s.mem.canWrite p n ∧ (s.mem.canRead p n = true → t.mem.canRead p n = true) :=
    same ▸ execute_grants ops s p n
  refine ⟨stack.symm ▸ grants.stack, source.symm ▸ grants.source, ?_, ?_, ?_⟩
  · intro i w hi
    rw [stack]
    exact (grantsAt _ _).2 (grants.stackRead i w hi)
  · intro i w hi
    rw [stack, (grantsAt _ _).1]
    exact grants.stackWrite i w hi
  · intro i w hi
    rw [source]
    exact (grantsAt _ _).2 (grants.sourceRead i w (by rwa [count] at hi))

private theorem copy_path {base : Word} (s : CPU) (n : Nat) (pc : s.pc = base + 0x28#64)
    (code : loaded blocksInstructions base s) (entry : BlocksCode base s)
    (index : s.reg 6#5 = 0#64) (nonzero : 0 < remaining s) (short : remaining s < 16)
    (fits : n ≤ remaining s) (grants : CycleGrants s)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    ∃ events, BlocksReplay base s (tailCopyCode n) events (execute (tailCopyCode n) s) := by
  induction n with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    let mid := execute (tailCopyCode n) s
    obtain ⟨earlier, path⟩ := ih (by omega)
    have facts : TailPrefix s mid n := copy_tail_prefix s n index nonzero short (by omega) apart
    have active : n < remaining s := by omega
    have here : mid.pc = base + 0x28#64 := by rw [facts.pc, if_pos active, pc]
    have count : remaining mid = remaining s := congrArg BitVec.toNat (facts.regs 12#5 (by decide) (by decide) (by decide))
    have position : (mid.reg 6#5).toNat < remaining mid := by
      rw [facts.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), count]
      exact active
    have nextGrants := preserve_grants (t := mid) rfl (facts.regs 2#5 (by decide) (by decide) (by decide))
      (facts.regs 11#5 (by decide) (by decide) (by decide)) count grants
    have kept := path.keeps_code code entry
    obtain ⟨later, one⟩ := fragment_replay copy_checked here kept.1 kept.2
      (copy_granted _ position (by rwa [count]) nextGrants)
    exact ⟨earlier ++ later, by simpa only [tailCopyCode, execute_append] using path.append one⟩

attribute [local irreducible] blocksGuard clearTail copyTailByte selectTail blockInput blockAdd blockMultiply blockFold execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6800000 in
private theorem tail_path {base : Word} (s : CPU) (pc : s.pc = base + 0x22#64)
    (code : loaded blocksInstructions base s) (entry : BlocksCode base s)
    (nonzero : 0 < remaining s) (short : remaining s < 16) (grants : CycleGrants s)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    ∃ events, BlocksReplay base s (prepareTailCode (remaining s)) events
      (execute (prepareTailCode (remaining s)) s) := by
  let cleared := execute clearTail s
  obtain ⟨atCopy, _, index, unchanged⟩ := clear_tail s
  have sp := unchanged 2#5 (by decide)
  have source := unchanged 11#5 (by decide)
  have count : remaining cleared = remaining s := congrArg BitVec.toNat (unchanged 12#5 (by decide))
  have copyPC : cleared.pc = base + 0x28#64 := by rw [atCopy, pc, BitVec.add_assoc]; rfl
  obtain ⟨first, clear⟩ := fragment_replay clear_checked pc code entry (clear_granted s grants)
  have kept := clear.keeps_code code entry
  have next := preserve_grants (t := cleared) rfl sp source count grants
  let copied := execute (tailCopyCode (remaining s)) cleared
  have separation : ∀ i < remaining cleared, 16 ≤ (cleared.reg 11#5 + BitVec.ofNat 64 i - cleared.reg 2#5).toNat := by
    intro i hi
    rw [source, sp]
    exact apart i (by rwa [← count])
  obtain ⟨second, copy⟩ := copy_path cleared (remaining s) copyPC kept.1 kept.2 index
    (by rwa [count]) (by rwa [count]) (by rw [count]) next separation
  have result : TailPrefix cleared copied (remaining s) :=
    copy_tail_prefix cleared _ index (by rwa [count]) (by rwa [count]) (by rw [count]) separation
  have selectPC : copied.pc = base + 0x3e#64 := by
    rw [result.pc, count, if_neg (Nat.lt_irrefl _), copyPC, BitVec.add_assoc]
    rfl
  have copies := copy.keeps_code kept.1 kept.2
  obtain ⟨third, select⟩ := fragment_replay select_checked selectPC copies.1 copies.2
    (data_grants_of_events _ _ (by rw [select_data]; simp))
  exact ⟨first ++ (second ++ third), by
    simpa only [prepareTailCode, List.append_assoc, execute_append] using clear.append (copy.append select)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6800000 in
private theorem setup_path {base : Word} (s : CPU) (pc : s.pc = base + 0x1a#64)
    (code : loaded blocksInstructions base s) (entry : BlocksCode base s)
    (nonzero : 0 < remaining s) (grants : CycleGrants s)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    ∃ events, BlocksReplay base s (cycleSetup (remaining s)) events (execute (cycleSetup (remaining s)) s) := by
  let front := execute (blocksGuard.take 1) s
  have setFront : front = s.advance 2 := by
    change execute (blocksGuard.take 1) s = _
    rw [zero_guard, if_neg (by intro eq; simp [remaining, eq] at nonzero)]
  have frontPC : front.pc = base + 0x1c#64 := by
    rw [setFront, Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc]
    rfl
  obtain ⟨first, zero⟩ := fragment_replay zero_checked pc code entry
    (data_grants_of_events _ _ (by rw [zero_data]; simp))
  have next := zero.keeps_code code entry
  let tested := execute (blocksGuard.drop 1) front
  obtain ⟨testPC, _, registers⟩ := full_guard front
  have stable (r : Crypto.RISCV64.Reg) (neq : r ≠ 6#5) : tested.reg r = s.reg r := by
    rw [registers r neq, setFront]
    rfl
  have count : remaining tested = remaining s := congrArg BitVec.toNat (stable 12#5 (by decide))
  have frontCount : remaining front = remaining s := by rw [setFront]; rfl
  obtain ⟨second, full⟩ := fragment_replay full_checked frontPC next.1 next.2
    (data_grants_of_events _ _ (by rw [full_data]; simp))
  have split : blocksGuard.take 1 ++ blocksGuard.drop 1 = blocksGuard := List.take_append_drop _ _
  have both := zero.append full
  have testReplay : BlocksReplay base s blocksGuard (first ++ second) tested :=
    split ▸ both
  have actual : tested = execute blocksGuard s := by rw [← split, execute_append]
  by_cases short : remaining s < 16
  · have kept := testReplay.keeps_code code entry
    have testedPC : tested.pc = base + 0x22#64 := by
      rw [testPC, frontCount, if_neg (by omega), frontPC, BitVec.add_assoc]
      rfl
    have sp := stable 2#5 (by decide)
    have source := stable 11#5 (by decide)
    have held := preserve_grants actual sp source count grants
    obtain ⟨last, tail⟩ := tail_path tested testedPC kept.1 kept.2 (by rwa [count])
      (by rwa [count]) held (fun i hi => by rw [source, sp]; exact apart i (by rwa [← count]))
    have tailCode : prepareTailCode (remaining tested) = prepareTailCode (remaining s) := by rw [count]
    rw [cycleSetup, if_pos short, execute_append, ← actual]
    exact ⟨_, testReplay.append (tailCode ▸ tail)⟩
  · rw [cycleSetup, if_neg short, List.append_nil, ← actual]
    exact ⟨_, testReplay⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8900000 in
theorem cycle_replay {base : Word} (s : CPU) (pc : s.pc = base + 0x1a#64)
    (code : loaded blocksInstructions base s) (entry : BlocksCode base s)
    (nonzero : 0 < remaining s) (grants : CycleGrants s)
    (apart : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    ∃ events, BlocksReplay base s (blockCycle (remaining s)) events (execute (blockCycle (remaining s)) s) := by
  let ready := execute (cycleSetup (remaining s)) s
  have input : CycleInput s ready := cycle_setup s nonzero apart
  have sp : ready.reg 2#5 = s.reg 2#5 := input.regs _ (by simp [setupKept])
  have here : ready.pc = base + 0x42#64 := by rw [input.pc, pc, BitVec.add_assoc]; rfl
  have sourceAlign : (ready.reg 11#5).toNat % 8 = 0 := by
    rw [input.source]
    split <;> first | exact grants.source | exact grants.stack
  have sourceRead (i : Nat) (hi : i + 8 ≤ 16) :
      ready.mem.canRead (ready.reg 11#5 + BitVec.ofNat 64 i) 8 = true := by
    apply (execute_grants (cycleSetup (remaining s)) s _ _).2
    rw [input.source]
    split
    · apply grants.sourceRead
      omega
    · exact grants.stackRead i 8 (by omega)
  obtain ⟨first, setup⟩ := setup_path s pc code entry nonzero grants apart
  have next := setup.keeps_code code entry
  obtain ⟨second, load⟩ := fragment_replay input_checked here next.1 next.2
    (input_granted _ sourceAlign sourceRead)
  let loaded := execute blockInput ready
  obtain ⟨loadPC, loadMem, _, _, _, _, loadRegs⟩ := block_input ready
  have arithmeticPC : loaded.pc = base + 0x4e#64 := by
    rw [loadPC, here, BitVec.add_assoc]
    rfl
  have loadSp : loaded.reg 2#5 = s.reg 2#5 :=
    (loadRegs 2#5 (by decide) (by decide) (by decide) (by decide)).trans sp
  have padRead : loaded.mem.canRead (loaded.reg 2#5 + 16#64) 8 = true := by
    rw [loadMem, loadSp]
    exact (execute_grants (cycleSetup (remaining s)) s _ _).2 (grants.stackRead 16 8 (by decide))
  have loadedCode := load.keeps_code next.1 next.2
  obtain ⟨third, math⟩ := fragment_replay arithmetic_checked arithmeticPC loadedCode.1 loadedCode.2
    (arithmetic_granted _ (by rw [loadSp]; exact grants.stack) padRead)
  let computed := execute (blockAdd ++ blockMultiply ++ blockFold) loaded
  have straight : (blockAdd ++ blockMultiply ++ blockFold).all Op.linear = true := by decide +kernel
  have linePC (ops : List Op) (c : CPU) (line : ops.all Op.linear = true) :
      (execute ops c).pc = c.pc + BitVec.ofNat 64 ((ops.map Op.width).sum) := by
    induction ops generalizing c with
    | nil => simp [execute]
    | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at line
      have cut : execute (op :: rest) c = execute rest (op.step c) := by
        simp only [execute, List.foldl_cons]
      rw [cut, ih _ line.2, op.linear_pc line.1 c, List.map_cons, List.sum_cons,
        BitVec.ofNat_add, BitVec.add_assoc]
  have repeatPC : computed.pc = base + 0xd6#64 := by
    have size : ((blockAdd ++ blockMultiply ++ blockFold).map Op.width).sum = 136 := by decide +kernel
    rw [linePC _ _ straight, arithmeticPC, size, BitVec.add_assoc]
    rfl
  have machineCode := math.keeps_code loadedCode.1 loadedCode.2
  obtain ⟨last, nextBlock⟩ := fragment_replay repeat_checked repeatPC machineCode.1 machineCode.2
    (data_grants_of_events _ _ (by rw [repeat_data]; simp))
  exact ⟨first ++ (second ++ (third ++ last)), by
    unfold blockCycle
    rw [List.append_assoc (cycleSetup _) blockInput,
      List.append_assoc (cycleSetup _) _ [repeatBlocks],
      List.append_assoc blockInput (blockAdd ++ blockMultiply ++ blockFold),
      execute_append (cycleSetup _) _, execute_append blockInput _,
      execute_append (blockAdd ++ blockMultiply ++ blockFold) _]
    exact setup.append (load.append (math.append nextBlock))⟩

set_option maxHeartbeats 7200000 in
theorem loop_replay {base : Word} (n : Nat) (s : CPU) (pad : Bool) (count : remaining s = n)
    (pc : s.pc = base + 0x1a#64) (code : loaded blocksInstructions base s) (entry : BlocksCode base s)
    (grants : CycleGrants s) (keys : BlockRegisters s pad)
    (apart : ∀ i < n, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    ∃ events, BlocksReplay base s (blockLoop n) events (execute (blockLoop n) s) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases empty : n = 0
    · rw [blockLoop, if_pos empty]
      exact ⟨[], by simpa only [execute, List.foldl_nil] using (Replay.nil (bytes := blocksInstructions) (base := base) s)⟩
    · have active : 0 < remaining s := by rw [count]; exact Nat.pos_of_ne_zero empty
      have separated : ∀ i < remaining s, 16 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat := by
        rw [count]
        exact apart
      obtain ⟨first, head⟩ := cycle_replay s pc code entry active grants separated
      let mid := execute (blockCycle (remaining s)) s
      have effects : CycleResult s mid pad := run_block_cycle s pad keys active separated
      have newGrants := CycleGrants.after (t := mid) rfl effects grants
      have nextCount : remaining mid = n - 16 := by rw [effects.count, count]
      have nextApart (i : Nat) (hi : i < n - 16) :
          16 ≤ (mid.reg 11#5 + BitVec.ofNat 64 i - mid.reg 2#5).toNat := by
        have full : 16 ≤ remaining s := by omega
        rw [effects.sp, effects.source, if_pos full, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact apart _ (by omega)
      have checked := head.keeps_code code entry
      obtain ⟨last, tail⟩ := ih (n - 16) (by omega) mid nextCount (effects.pc.trans pc)
        checked.1 checked.2 newGrants effects.registers nextApart
      rw [blockLoop, if_neg empty, execute_append]
      have head' : BlocksReplay base s (blockCycle n) first
          (execute (blockCycle n) s) := by rwa [count] at head
      have midEq : execute (blockCycle n) s = mid := by simp only [mid, count]
      rw [midEq]
      exact ⟨_, (show BlocksReplay base s (blockCycle n) first mid from midEq ▸ head').append tail⟩

structure BlocksGrants (s : CPU) : Prop where
  stack : (stackFloor s).toNat % 8 = 0
  state : (s.reg 10#5).toNat % 8 = 0
  source : (s.reg 11#5).toNat % 8 = 0
  control : (s.reg 12#5).toNat % 8 = 0
  controlLow : s.mem.canRead (s.reg 12#5) 8 = true
  controlHigh : s.mem.canRead (s.reg 12#5 + 8#64) 8 = true
  stackRead : ∀ i w, i + w ≤ 24 → s.mem.canRead (stackFloor s + BitVec.ofNat 64 i) w = true
  stackWrite : ∀ i w, i + w ≤ 24 → s.mem.canWrite (stackFloor s + BitVec.ofNat 64 i) w = true
  sourceRead : ∀ i w, i + w ≤ blocksInputCount s → s.mem.canRead (s.reg 11#5 + BitVec.ofNat 64 i) w = true
  stateRead : ∀ i < 6, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 (8 * i)) 8 = true
  stateWrite : ∀ i < 3, s.mem.canWrite (s.reg 10#5 + BitVec.ofNat 64 (8 * i)) 8 = true

attribute [local irreducible] blocksEnter blocksFinish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9300000 in
theorem blocks_replay {base : Word} (s : CPU) (pad : Bool) (pc : s.pc = base)
    (code : loaded blocksInstructions base s) (image : BlocksCode base s) (entry : BlocksEntry s pad)
    (grants : BlocksGrants s) :
    ∃ events, BlocksReplay base s (blocksPath (blocksInputCount s)) events (execute (blocksPath (blocksInputCount s)) s) := by
  let start := execute blocksEnter s
  obtain ⟨a0, a1, a2, r0, r1, r5, state, source, count, stack, _, startPC, memory⟩ := enter_blocks s entry.apart
  have startCount : remaining start = blocksInputCount s := congrArg BitVec.toNat count
  have entered : start.pc = base + 0x1a#64 := startPC.trans (congrArg (· + 26#64) pc)
  have live : CycleGrants start := by
    refine ⟨stack.symm ▸ grants.stack, source.symm ▸ grants.source, ?_, ?_, ?_⟩
    · intro i w hi
      rw [stack]
      exact (execute_grants blocksEnter s _ _).2 (grants.stackRead i w hi)
    · intro i w hi
      rw [stack, (execute_grants blocksEnter s _ _).1]
      exact grants.stackWrite i w (by omega)
    · intro i w hi
      rw [source]
      exact (execute_grants blocksEnter s _ _).2 (grants.sourceRead i w (by rwa [startCount] at hi))
  have keys : BlockRegisters start pad := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [r0]; exact entry.lowKey
    · rw [r1]; exact entry.highKey
    · rw [r5, r1]; exact entry.scale
    · rw [memory, stack, Crypto.Keccak256.readWord_write_same, entry.padBit]
    · unfold blockAccumulator
      rw [a0, a1, a2]
      simpa [limb, stateAccumulator] using entry.reduced
  have apart (i : Nat) (hi : i < blocksInputCount s) :
      16 ≤ (start.reg 11#5 + BitVec.ofNat 64 i - start.reg 2#5).toNat := by
    rw [source, stack]
    exact Nat.le_trans (by decide) (entry.sourceScratch i hi)
  obtain ⟨first, begin⟩ := fragment_replay enter_checked (by simpa using pc) code image
    (enter_granted _ grants.state grants.stack grants.control grants.controlLow grants.controlHigh (grants.stackWrite 16 8 (by decide)) grants.stateRead)
  have kept := begin.keeps_code code image
  obtain ⟨middle, loop⟩ := loop_replay (blocksInputCount s) start pad startCount entered kept.1 kept.2 live keys apart
  let mid := execute (blockLoop (blocksInputCount s)) start
  have done : LoopResult start mid pad := block_loop start _ pad startCount keys apart
  have midPC := done.pc.trans entered
  have midCode := loop.keeps_code kept.1 kept.2
  obtain ⟨lastTest, zero⟩ := fragment_replay zero_checked midPC midCode.1 midCode.2
    (data_grants_of_events _ _ (by rw [zero_data]; simp))
  let outStart := execute (blocksGuard.take 1) mid
  have leave : outStart = {mid with pc := mid.pc + 190#64} := by
    change execute (blocksGuard.take 1) mid = _
    have empty : mid.reg 12#5 = 0#64 := BitVec.eq_of_toNat_eq done.count
    rw [zero_guard, if_pos empty]
  have returnPC : outStart.pc = base + 0xd8#64 := by
    rw [leave]
    change mid.pc + 190#64 = _
    rw [midPC, BitVec.add_assoc]
    rfl
  have pointer : outStart.reg 10#5 = s.reg 10#5 := by
    rw [leave]
    exact done.state.trans state
  have writable (i : Nat) (hi : i < 3) :
      outStart.mem.canWrite (outStart.reg 10#5 + BitVec.ofNat 64 (8 * i)) 8 = true := by
    rw [pointer, leave]
    change mid.mem.canWrite _ _ = _
    rw [(execute_grants (blockLoop (blocksInputCount s)) start _ _).1, (execute_grants blocksEnter s _ _).1]
    exact grants.stateWrite _ hi
  have outputCode := zero.keeps_code midCode.1 midCode.2
  obtain ⟨last, result⟩ := fragment_replay finish_checked returnPC outputCode.1 outputCode.2
    (finish_granted _ (by rw [pointer]; exact grants.state) writable)
  exact ⟨first ++ (middle ++ (lastTest ++ last)), by
    unfold blocksPath blocksLeave
    rw [List.append_assoc, execute_append, execute_append, execute_append]
    exact begin.append (loop.append (zero.append result))⟩

end Crypto.Poly1305.RISCV64

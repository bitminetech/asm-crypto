import Proofs.Poly1305.X86BlocksFrameAccess
import Proofs.Poly1305.X86BlocksSerial

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event DataByte byteView byteView_read64)
open Crypto.Keccak256 (byteLength)

abbrev BlocksReplay (base : Word) (rights : Authority) := Replay blocksInstructions base rights
abbrev BlocksCode (base : Word) := CodeAuthority blocksInstructions base

theorem enter_checked : checkFragment blocksInstructions 0 blocksEnter = true := by decide +kernel
theorem zero_checked : checkFragment blocksInstructions 0x31 zeroGuard = true := by decide +kernel
theorem full_checked : checkFragment blocksInstructions 0x3a fullGuard = true := by decide +kernel
theorem clear_checked : checkFragment blocksInstructions 0x40 clearTail = true := by decide +kernel
theorem copy_checked : checkFragment blocksInstructions 0x53 copyTailByte = true := by decide +kernel
theorem select_checked : checkFragment blocksInstructions 0x62 selectTail = true := by decide +kernel
theorem arithmetic_checked : checkFragment blocksInstructions 0x6a arithmeticPath = true := by decide +kernel
theorem repeat_checked : checkFragment blocksInstructions 0xf0 [repeatBlocks] = true := by decide +kernel
theorem finish_checked : checkFragment blocksInstructions 0xf5 blocksFinish = true := by decide +kernel

def Readable (rights : Authority) (p : Word) : Prop := canonical p = true ∧ rights.readable p
def Writable (rights : Authority) (p : Word) : Prop := canonical p = true ∧ rights.writable p

private theorem permits_readWord {rights : Authority} {addr : Word}
    (read : ∀ j < 8, Readable rights (addr + BitVec.ofNat 64 j)) :
    DataPermitted rights (readWord addr) := by
  rintro p ⟨j, hj, rfl⟩
  exact read j hj

private theorem permits_writeWord {rights : Authority} {addr : Word}
    (write : ∀ j < 8, Writable rights (addr + BitVec.ofNat 64 j)) :
    DataPermitted rights (writeWord addr) := by
  rintro p ⟨j, hj, rfl⟩
  exact write j hj

private theorem permits_readByte {rights : Authority} {addr : Word} (read : Readable rights addr) :
    DataPermitted rights (readByte addr) := by
  rintro p ⟨j, hj, rfl⟩
  change j < 1 at hj
  have eq : j = 0 := by omega
  simpa [eq] using read

private theorem permits_writeByte {rights : Authority} {addr : Word} (write : Writable rights addr) :
    DataPermitted rights (writeByte addr) := by
  rintro p ⟨j, hj, rfl⟩
  change j < 1 at hj
  have eq : j = 0 := by omega
  simpa [eq] using write

structure CycleAuthority (rights : Authority) (s : Cpu) : Prop where
  stackRead : ∀ i < 24, Readable rights (s.regs.get .rsp + BitVec.ofNat 64 i)
  stackWrite : ∀ i < 16, Writable rights (s.regs.get .rsp + BitVec.ofNat 64 i)
  sourceRead : ∀ i < remaining s, Readable rights (s.regs.get .rsi + BitVec.ofNat 64 i)

private theorem clear_grants {a : Authority} {s : Cpu} (live : s.ms = none) (h : CycleAuthority a s) :
    DataGrants a clearTail s := by
  apply data_grants_of_events (clear_data s live)
  intro access present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact permits_writeWord (fun i hi => h.stackWrite i (by omega))
  · apply permits_writeWord
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.stackWrite (8 + i) (by omega)

private theorem copy_grants {a : Authority} {s : Cpu} (live : s.ms = none) (h : CycleAuthority a s)
    (active : (s.regs.get .rdx).toNat < remaining s) (short : remaining s < 16) :
    DataGrants a copyTailByte s := by
  apply data_grants_of_events (copy_data s live)
  have offset : BitVec.ofNat 64 (s.regs.get .rdx).toNat = s.regs.get .rdx := by simp
  intro access present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact permits_readByte (offset ▸ h.sourceRead _ active)
  · exact permits_writeByte (offset ▸ h.stackWrite _ (active.trans short))

private theorem arithmetic_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (input : ∀ i < 16, Readable a (s.regs.get .rsi + BitVec.ofNat 64 i))
    (pad : ∀ i < 8, Readable a (s.regs.get .rsp + 16#64 + BitVec.ofNat 64 i)) :
    DataGrants a arithmeticPath s := by
  apply data_grants_of_events (arithmetic_data s live)
  intro access present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact permits_readWord (fun i hi => input i (by omega))
  · apply permits_readWord
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact input (8 + i) (by omega)
  · exact permits_readWord pad

private theorem target_at {base : Word} {a : Authority} (entry : BlocksCode base a) (i : Nat)
    (within : i < blocksSize) : canonical (base + BitVec.ofNat 64 i) = true :=
  (entry.code i (by simpa [show byteLength blocksInstructions = blocksSize by decide +kernel] using within)).1

private theorem cycle_targets {base : Word} {a : Authority} {s : Cpu} (entry : BlocksCode base a)
    (pc : s.rip = base + 0x31#64) : CycleTargets s := by
  constructor
  · rw [pc]
    exact target_at entry 0x31 (by decide)
  · rw [pc, BitVec.add_assoc]
    exact target_at entry 0xf5 (by decide)
  · rw [pc, BitVec.add_assoc]
    exact target_at entry 0x6a (by decide)
  · rw [pc, BitVec.add_assoc]
    exact target_at entry 0x53 (by decide)

attribute [local irreducible] zeroGuard fullGuard clearTail copyTailByte selectTail arithmeticPath repeatBlocks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
private theorem copy_path {base : Word} {a : Authority} (s : Cpu) (n : Nat)
    (pc : s.rip = base + 0x53#64) (code : loaded blocksInstructions base s) (entry : BlocksCode base a)
    (live : s.ms = none) (index : s.regs.get .rdx = 0#64) (active : 0 < remaining s)
    (short : remaining s < 16) (fits : n ≤ remaining s) (rights : CycleAuthority a s)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    ∃ trace, BlocksReplay base a s (tailCopyCode n) trace (execute (tailCopyCode n) s) := by
  have dest : canonical s.rip = true := by
    rw [pc]
    exact target_at entry 0x53 (by decide)
  induction n with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    let mid := execute (tailCopyCode n) s
    have state : TailPrefix s mid n := copy_tail_prefix s n live index dest active short (by omega) apart
    have nextRound : n < remaining s := by omega
    have here : mid.rip = base + 0x53#64 := by rw [state.pc, if_pos nextRound, pc]
    have stack := state.regs .rsp (by decide) (by decide)
    have source := state.regs .rsi (by decide) (by decide)
    have count : remaining mid = remaining s := congrArg BitVec.toNat (state.regs .rcx (by decide) (by decide))
    have ready : (mid.regs.get .rdx).toNat < remaining mid := by
      rw [state.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), count]
      exact nextRound
    have held : CycleAuthority a mid := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi; rw [stack]; exact rights.stackRead i hi
      · intro i hi; rw [stack]; exact rights.stackWrite i hi
      · intro i hi; rw [source]; exact rights.sourceRead i (by rwa [count] at hi)
    obtain ⟨front, earlier⟩ := ih (by omega)
    have copied := copy_tail_prefix s (n + 1) live index dest active short fits apart
    have nextLive : (execute copyTailByte mid).ms = none := by
      simpa only [tailCopyCode, execute_append] using copied.live
    obtain ⟨back, later⟩ := fragment_replay copy_checked here (earlier.keeps_code entry code)
      entry (copy_grants state.live held ready (by rwa [count])) nextLive
    exact ⟨front ++ back, by simpa only [tailCopyCode, execute_append] using earlier.append later⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
private theorem tail_path {base : Word} {a : Authority} (s : Cpu)
    (pc : s.rip = base + 0x40#64) (code : loaded blocksInstructions base s) (entry : BlocksCode base a)
    (live : s.ms = none) (active : 0 < remaining s) (short : remaining s < 16) (rights : CycleAuthority a s)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    ∃ trace, BlocksReplay base a s (prepareTailCode (remaining s)) trace (execute (prepareTailCode (remaining s)) s) := by
  let cleared := execute clearTail s
  obtain ⟨_, clearPC, registers, clearLive⟩ := clear_tail s live
  have here : cleared.rip = base + 0x53#64 := by rw [clearPC, pc, BitVec.add_assoc]; rfl
  have stack : cleared.regs.get .rsp = s.regs.get .rsp := by rw [registers, Regs.get_set_ne _ _ _ _ (by decide)]
  have source : cleared.regs.get .rsi = s.regs.get .rsi := by rw [registers, Regs.get_set_ne _ _ _ _ (by decide)]
  have count : remaining cleared = remaining s := by rw [remaining, registers, Regs.get_set_ne _ _ _ _ (by decide)]; rfl
  have index : cleared.regs.get .rdx = 0#64 := by rw [registers, Regs.get_set_same]
  have held : CycleAuthority a cleared := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi; rw [stack]; exact rights.stackRead i hi
    · intro i hi; rw [stack]; exact rights.stackWrite i hi
    · intro i hi; rw [source]; exact rights.sourceRead i (by rwa [count] at hi)
  have separate (i : Nat) (hi : i < remaining cleared) :
      16 ≤ (cleared.regs.get .rsi + BitVec.ofNat 64 i - cleared.regs.get .rsp).toNat := by
    rw [source, stack]
    exact apart i (by rwa [count] at hi)
  obtain ⟨first, clear⟩ := fragment_replay clear_checked pc code entry (clear_grants live rights) clearLive
  have loadedCopy := clear.keeps_code entry code
  obtain ⟨second, copy⟩ := copy_path cleared (remaining s) here loadedCopy entry clearLive index
    (by rwa [count]) (by rwa [count]) (by rw [count]) held separate
  let copied := execute (tailCopyCode (remaining s)) cleared
  have done : TailPrefix cleared copied (remaining s) :=
    copy_tail_prefix cleared _ clearLive index (by rw [here]; exact target_at entry 0x53 (by decide))
      (by rwa [count]) (by rwa [count]) (by rw [count]) separate
  have selectPC : copied.rip = base + 0x62#64 := by
    rw [done.pc, count, if_neg (Nat.lt_irrefl _), here, BitVec.add_assoc]
    rfl
  obtain ⟨third, select⟩ := fragment_replay select_checked selectPC (copy.keeps_code entry loadedCopy) entry
    (data_grants_of_events (select_data copied) (by simp)) (select_tail copied done.live).2.2.1
  exact ⟨first ++ second ++ third, by simpa only [prepareTailCode, execute_append] using (clear.append copy).append select⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7700000 in
private theorem setup_path {base : Word} {a : Authority} (s : Cpu)
    (pc : s.rip = base + 0x31#64) (code : loaded blocksInstructions base s) (entry : BlocksCode base a)
    (live : s.ms = none) (active : 0 < remaining s) (rights : CycleAuthority a s)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    ∃ trace, BlocksReplay base a s (cycleSetup (remaining s)) trace (execute (cycleSetup (remaining s)) s) := by
  let front := execute zeroGuard s
  have targets := cycle_targets entry pc
  have nonzero : s.regs.get .rcx ≠ 0#64 := by intro eq; simp [remaining, eq] at active
  obtain ⟨branch, zregs, _, zlive⟩ := zero_guard s live targets.done
  have here : front.rip = base + 0x3a#64 := by rw [branch, if_neg nonzero, pc, BitVec.add_assoc]; rfl
  obtain ⟨first, zero⟩ := fragment_replay zero_checked pc code entry (data_grants_of_events (zero_data s) (by simp)) zlive
  have kept := zero.keeps_code entry code
  have firstCount : remaining front = remaining s := congrArg (fun r => (r.get .rcx).toNat) zregs
  have branchTarget : canonical (front.rip + 48#64) = true := by
    rw [here, BitVec.add_assoc]
    exact target_at entry 0x6a (by decide)
  let tested := execute fullGuard front
  obtain ⟨resultPC, regs, _, running⟩ := full_guard front zlive branchTarget
  have allRegs : tested.regs = s.regs := regs.trans zregs
  have count : remaining tested = remaining s := congrArg (fun r => (r.get .rcx).toNat) allRegs
  obtain ⟨second, full⟩ := fragment_replay full_checked here kept entry
    (data_grants_of_events (full_data front) (by simp)) running
  have branches := zero.append full
  by_cases short : remaining s < 16
  · have tailPC : tested.rip = base + 0x40#64 := by
      rw [resultPC, firstCount, if_neg (by omega), here, BitVec.add_assoc]
      rfl
    have held : CycleAuthority a tested := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi; rw [allRegs]; exact rights.stackRead i hi
      · intro i hi; rw [allRegs]; exact rights.stackWrite i hi
      · intro i hi; rw [allRegs]; exact rights.sourceRead i (by rwa [count] at hi)
    obtain ⟨last, tail⟩ := tail_path tested tailPC (full.keeps_code entry kept) entry running
      (by rwa [count]) (by rwa [count]) held
      (fun i hi => by rw [allRegs]; exact apart i (by rwa [count] at hi))
    rw [cycleSetup, if_pos short, execute_append, execute_append]
    have exactCount : prepareTailCode (remaining tested) = prepareTailCode (remaining s) := by rw [count]
    exact ⟨_, branches.append (exactCount ▸ tail)⟩
  · exact ⟨_, by simpa only [cycleSetup, if_neg short, List.append_nil, execute_append] using branches⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7800000 in
theorem cycle_replay {base : Word} {a : Authority} (s : Cpu) (pad : Bool) (keys : BlockRegisters s pad)
    (pc : s.rip = base + 0x31#64) (code : loaded blocksInstructions base s) (entry : BlocksCode base a)
    (live : s.ms = none) (active : 0 < remaining s) (rights : CycleAuthority a s)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    ∃ trace, BlocksReplay base a s (blockCycle (remaining s)) trace (execute (blockCycle (remaining s)) s) := by
  let ready := execute (cycleSetup (remaining s)) s
  have targets := cycle_targets entry pc
  have args : CycleInput s ready := cycle_setup s live targets active apart
  obtain ⟨first, setup⟩ := setup_path s pc code entry live active rights apart
  have mathPC : ready.rip = base + 0x6a#64 := by rw [args.pc, pc, BitVec.add_assoc]; rfl
  have access : DataGrants a arithmeticPath ready := by
    apply arithmetic_grants args.live
    · intro i hi
      rw [args.source]
      split
      · exact rights.sourceRead i (by omega)
      · exact rights.stackRead i (by omega)
    · intro i hi
      rw [args.regs .rsp (by simp [setupKept]), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.stackRead (16 + i) (by omega)
  let computed := execute arithmeticPath ready
  have effects := arithmetic_effects ready args.live
  have repeatPC : computed.rip = base + 0xf0#64 := by rw [effects.1, mathPC, BitVec.add_assoc]; rfl
  have readyCode := setup.keeps_code entry code
  obtain ⟨second, math⟩ := fragment_replay arithmetic_checked mathPC readyCode entry access effects.2.2.1
  have out := run_block_cycle s pad keys live targets active apart
  have jumpRuns : (execute [repeatBlocks] computed).ms = none := by
    simpa only [blockCycle, execute_append] using out.live
  obtain ⟨last, jump⟩ := fragment_replay repeat_checked repeatPC (math.keeps_code entry readyCode) entry
    (data_grants_of_events (repeat_data computed) (by simp)) jumpRuns
  exact ⟨first ++ second ++ last, by
    simpa only [blockCycle, execute_append] using (setup.append math).append jump⟩

private theorem CycleAuthority.after {a : Authority} {s t : Cpu} {pad : Bool} (effect : CycleResult s t pad)
    (prior : CycleAuthority a s) : CycleAuthority a t := by
  refine ⟨fun i hi => by rw [effect.sp]; exact prior.stackRead i hi,
    fun i hi => by rw [effect.sp]; exact prior.stackWrite i hi, ?_⟩
  intro i hi
  rw [effect.count] at hi
  have full : 16 ≤ remaining s := by omega
  rw [effect.source, if_pos full, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact prior.sourceRead _ (by omega)

attribute [local irreducible] blockCycle

set_option maxHeartbeats 7500000 in
theorem loop_replay {base : Word} {a : Authority} (n : Nat) (s : Cpu) (pad : Bool)
    (count : remaining s = n) (pc : s.rip = base + 0x31#64) (code : loaded blocksInstructions base s)
    (entry : BlocksCode base a) (live : s.ms = none) (rights : CycleAuthority a s) (keys : BlockRegisters s pad)
    (apart : ∀ i < n, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    ∃ trace, BlocksReplay base a s (blockLoop n) trace (execute (blockLoop n) s) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases empty : n = 0
    · rw [blockLoop, if_pos empty]
      exact ⟨[], .nil _⟩
    · have nonzero : 0 < remaining s := by rw [count]; exact Nat.pos_of_ne_zero empty
      have separated : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat := by
        rw [count]
        exact apart
      obtain ⟨first, one⟩ := cycle_replay s pad keys pc code entry live nonzero rights separated
      let mid := execute (blockCycle (remaining s)) s
      have effect : CycleResult s mid pad :=
        run_block_cycle s pad keys live (cycle_targets entry pc) nonzero separated
      have nextCount : remaining mid = n - 16 := by rw [effect.count, count]
      have nextApart (i : Nat) (hi : i < n - 16) :
          16 ≤ (mid.regs.get .rsi + BitVec.ofNat 64 i - mid.regs.get .rsp).toNat := by
        have full : 16 ≤ remaining s := by omega
        rw [effect.sp, effect.source, if_pos full, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact apart _ (by omega)
      obtain ⟨rest, later⟩ := ih (n - 16) (by omega) mid nextCount (effect.pc.trans pc)
        (one.keeps_code entry code) effect.live (CycleAuthority.after effect rights) effect.registers nextApart
      rw [blockLoop, if_neg empty, execute_append]
      have firstCode : blockCycle (remaining s) = blockCycle n := by rw [count]
      have actual : execute (blockCycle n) s = mid := by simp only [mid, count]
      rw [actual]
      have head : BlocksReplay base a s (blockCycle n) first mid := firstCode ▸ one
      exact ⟨first ++ rest, head.append later⟩

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots)

structure BlocksAuthority (a : Authority) (s : Cpu) : Prop where
  stackRead : ∀ i < 80, Readable a (stackFloor s + BitVec.ofNat 64 i)
  stackWrite : ∀ i < 72, Writable a (stackFloor s + BitVec.ofNat 64 i)
  controlRead : ∀ i < 16, Readable a (s.regs.get .rdx + BitVec.ofNat 64 i)
  sourceRead : ∀ i < inputCount s, Readable a (s.regs.get .rsi + BitVec.ofNat 64 i)
  stateRead : ∀ i < 48, Readable a (s.regs.get .rdi + BitVec.ofNat 64 i)
  stateWrite : ∀ i < 24, Writable a (s.regs.get .rdi + BitVec.ofNat 64 i)

private theorem push_layout (s : Cpu) :
    pushData saveSlots (s.regs.get .rsp) =
      ([64, 56, 48, 40, 32, 24] : List Nat).map (fun i => writeWord (stackFloor s + BitVec.ofNat 64 i)) := by
  simp [pushData, saveSlots, stackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem pop_layout (p : Word) :
    popData returnSlots (p + 24#64) =
      ([24, 32, 40, 48, 56, 64, 72] : List Nat).map (fun i => readWord (p + BitVec.ofNat 64 i)) := by
  simp [popData, returnSlots, BitVec.add_assoc]

private theorem read_layout (p : Word) :
    entryReads p = ([0, 8, 16, 24, 32, 40] : List Nat).map (fun i => readWord (p + BitVec.ofNat 64 i)) := by
  simp [entryReads]

private theorem enter_grants {a : Authority} {s : Cpu} (live : s.ms = none) (rights : BlocksAuthority a s) :
    DataGrants a blocksEnter s := by
  apply data_grants_of_events (enter_observations s live)
  intro access present
  rw [push_layout, read_layout] at present
  rcases List.mem_append.mp present with saves | rest
  · obtain ⟨i, found, rfl⟩ := List.mem_map.mp saves
    have within : i ≤ 64 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    apply permits_writeWord
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rights.stackWrite (i + j) (by omega)
  · rcases List.mem_cons.mp rest with rfl | rest
    · apply permits_readWord
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.controlRead (8 + j) (by omega)
    rcases List.mem_cons.mp rest with rfl | rest
    · apply permits_writeWord
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.stackWrite (16 + j) (by omega)
    rcases List.mem_cons.mp rest with rfl | hits
    · apply permits_readWord
      intro j hj
      exact rights.controlRead j (by omega)
    · obtain ⟨i, found, rfl⟩ := List.mem_map.mp hits
      have within : i ≤ 40 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at found
        rcases found with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      apply permits_readWord
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.stateRead (i + j) (by omega)

private theorem finish_grants {a : Authority} {s t : Cpu} (live : t.ms = none)
    (stack : t.regs.get .rsp = stackFloor s) (state : t.regs.get .rdi = s.regs.get .rdi)
    (rights : BlocksAuthority a s) : DataGrants a blocksFinish t := by
  apply data_grants_of_events (finish_observations t live)
  intro access present
  rw [stack, state, pop_layout] at present
  rcases List.mem_append.mp present with writes | reads
  · have within : access ∈ ([0, 8, 16] : List Nat).map
      (fun i => writeWord (s.regs.get .rdi + BitVec.ofNat 64 i)) := by simpa using writes
    obtain ⟨i, found, rfl⟩ := List.mem_map.mp within
    have bound : i ≤ 16 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl | rfl <;> decide
    apply permits_writeWord
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rights.stateWrite (i + j) (by omega)
  · obtain ⟨i, found, rfl⟩ := List.mem_map.mp reads
    have bound : i ≤ 72 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    apply permits_readWord
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rights.stackRead (i + j) (by omega)

attribute [local irreducible] blocksEnter blocksFinish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem blocks_replay {base : Word} {a : Authority} (s : Cpu) (pad : Bool) (pc : s.rip = base)
    (code : loaded blocksInstructions base s) (image : BlocksCode base a) (entry : BlocksEntry s pad)
    (rights : BlocksAuthority a s) :
    ∃ trace, BlocksReplay base a s (blocksPath (inputCount s)) trace (execute (blocksPath (inputCount s)) s) := by
  let start := execute blocksEnter s
  have initial := enter_blocks s entry.live (fun i hi => entry.stateScratch i (by omega)) entry.controlScratch
  have count : remaining start = inputCount s := initial.count
  have here : start.rip = base + 0x31#64 := by rw [initial.pc, pc]
  have held : CycleAuthority a start := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi; rw [initial.stack]; exact rights.stackRead i (by omega)
    · intro i hi; rw [initial.stack]; exact rights.stackWrite i (by omega)
    · intro i hi; rw [initial.source]; exact rights.sourceRead i (by rwa [count] at hi)
  have startAccumulator : blockAccumulator start = stateAccumulator (byteView s.mem) (s.regs.get .rdi) := by
    unfold blockAccumulator stateAccumulator
    rw [initial.lowAcc, initial.midAcc, initial.topAcc]
    simp [limb, byteView_read64]
  have keys : BlockRegisters start pad := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [initial.lowKey]; exact entry.lowKey
    · rw [initial.highKey]; exact entry.highKey
    · rw [initial.scaled, initial.highKey]; exact entry.scale
    · rw [← byteView_read64, initial.stack, initial.pad, entry.padBit]
    · rw [startAccumulator]; exact entry.reduced
  have apart (i : Nat) (hi : i < inputCount s) :
      16 ≤ (start.regs.get .rsi + BitVec.ofNat 64 i - start.regs.get .rsp).toNat := by
    rw [initial.source, initial.stack]
    exact Nat.le_trans (by decide) (entry.sourceScratch i hi)
  obtain ⟨front, prologue⟩ := fragment_replay enter_checked (by simpa using pc) code image
    (enter_grants entry.live rights) initial.live
  have enteredCode := prologue.keeps_code image code
  obtain ⟨middle, looping⟩ := loop_replay (inputCount s) start pad count here enteredCode image initial.live held keys apart
  let mid := execute (blockLoop (inputCount s)) start
  have loop : LoopResult start mid pad := block_loop start _ pad count keys initial.live (cycle_targets image here) apart
  have midPC : mid.rip = base + 0x31#64 := loop.pc.trans here
  have finalTarget : canonical (mid.rip + 196#64) = true := (cycle_targets image midPC).done
  obtain ⟨branch, stable, _, live⟩ := zero_guard mid loop.live finalTarget
  let next := execute zeroGuard mid
  have empty : mid.regs.get .rcx = 0#64 := BitVec.eq_of_toNat_eq loop.count
  have tailPC : next.rip = base + 0xf5#64 := by rw [branch, if_pos empty, midPC, BitVec.add_assoc]; rfl
  have loopCode := looping.keeps_code image enteredCode
  obtain ⟨checked, lastTest⟩ := fragment_replay zero_checked midPC loopCode image
    (data_grants_of_events (zero_data mid) (by simp)) live
  have status : (execute blocksFinish next).ms = none := by
    have done := (run_blocks s pad entry).live
    simpa only [blocksPath, execute_append, next, mid, start] using done
  obtain ⟨last, final⟩ := fragment_replay finish_checked tailPC (lastTest.keeps_code image loopCode) image
    (finish_grants live (by rw [stable, loop.sp, initial.stack]) (by rw [stable, loop.state, initial.state]) rights)
    status
  exact ⟨front ++ middle ++ checked ++ last, by
    simpa only [blocksPath, execute_append] using ((prologue.append looping).append lastTest).append final⟩

end Crypto.Poly1305.X86_64
